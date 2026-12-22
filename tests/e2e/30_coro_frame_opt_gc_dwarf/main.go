package main

import (
	"fmt"
	"runtime"
)

type StageCfg struct {
	Scale int64
	Bias  int64
	Pad0  int64
	Pad1  int64
	Pad2  int64
	Pad3  int64
}

type SmallNode struct {
	ID   int64
	Val  int64
	Next *SmallNode
}

type BigPayload struct {
	Tag  int64
	Data [4096]int64
}

func makeSmallChain(id int64, v int64) *SmallNode {
	tail := &SmallNode{ID: id * 10, Val: v + 7}
	return &SmallNode{ID: id, Val: v, Next: tail}
}

func makeBig(tag int64) *BigPayload {
	b := &BigPayload{Tag: tag}
	b.Data[0] = tag * 3
	b.Data[4095] = tag*5 + 1
	return b
}

func main() {
	// 1. Multi-suspend loop + aggregate SROA + dead-field DCE + multi-phase `var` slot reuse
	const nWorkers = 16
	in1 := make(chan int64, nWorkers*4)
	ack1 := make(chan int64, nWorkers*4)
	out1 := make(chan int64, nWorkers*4)

	for w := 0; w < nWorkers; w++ {
		go func(wid int64) {
			var cfg StageCfg
			cfg.Scale = 3
			cfg.Bias = wid + 1
			cfg.Pad0 = 111
			cfg.Pad1 = 222
			cfg.Pad2 = 333
			cfg.Pad3 = 444

			var p1a int64
			var p1b int64
			var p2a int64
			var p2b int64

			v1 := <-in1
			p1a = v1 * cfg.Scale
			p1b = p1a + cfg.Bias
			ack1 <- 1
			mid := p1a + p1b

			v2 := <-in1
			p2a = mid + v2*cfg.Scale
			p2b = p2a + cfg.Bias
			ack1 <- 2
			out1 <- p2a + p2b
		}(int64(w))
	}
	for i := int64(1); i <= nWorkers; i++ {
		in1 <- i
	}
	var ackSum1 int64
	for i := 0; i < nWorkers; i++ {
		ackSum1 += <-ack1
	}
	for i := int64(1); i <= nWorkers; i++ {
		in1 <- i * 10
	}
	for i := 0; i < nWorkers; i++ {
		ackSum1 += <-ack1
	}
	var outSum1 int64
	for i := 0; i < nWorkers; i++ {
		outSum1 += <-out1
	}
	if ackSum1 != int64(nWorkers*3) || outSum1 <= 0 {
		panic("multi-suspend SROA/disjoint-var test failed")
	}

	// 2. LIVE GC pointer survival + disjoint GC pointer slot reuse under `runtime.GC()` while parked!
	const nPtrCoros = 32
	pCh1 := make(chan *SmallNode, nPtrCoros)
	pCh2 := make(chan *SmallNode, nPtrCoros)
	pReady1 := make(chan int64, nPtrCoros)
	pGate1 := make(chan int64)
	pReady2 := make(chan int64, nPtrCoros)
	pGate2 := make(chan int64)
	pOut := make(chan int64, nPtrCoros)

	for i := 0; i < nPtrCoros; i++ {
		go func() {
			// Phase 1: `n1` is LIVE across `<-pGate1` while `runtime.GC()` runs!
			n1 := <-pCh1
			pReady1 <- 1
			<-pGate1
			s1 := n1.ID + n1.Val + n1.Next.ID + n1.Next.Val

			// Phase 2: `n1` is DEAD; `n2` reuses `n1`'s GC pointer slot and is LIVE across `<-pGate2`!
			n2 := <-pCh2
			pReady2 <- 1
			<-pGate2
			s2 := n2.ID + n2.Val + n2.Next.ID + n2.Next.Val
			pOut <- s1 + s2
		}()
	}

	var wantPtrSum int64
	for i := int64(1); i <= nPtrCoros; i++ {
		v1 := i * 11
		v2 := i * 23
		pCh1 <- makeSmallChain(i, v1)
		pCh2 <- makeSmallChain(i+100, v2)
		wantPtrSum += (i + v1 + i*10 + v1 + 7) + ((i + 100) + v2 + (i+100)*10 + v2 + 7)
	}
	for i := 0; i < nPtrCoros; i++ {
		<-pReady1
	}
	// Churn heap & trigger multiple GCs while all 32 coroutines hold live `n1` in parked frames!
	for g := 0; g < 3; g++ {
		for k := 0; k < 500; k++ {
			_ = makeSmallChain(int64(k), int64(k*2))
		}
		runtime.GC()
	}
	close(pGate1)
	for i := 0; i < nPtrCoros; i++ {
		<-pReady2
	}
	for g := 0; g < 3; g++ {
		for k := 0; k < 500; k++ {
			_ = makeSmallChain(int64(k), int64(k*3))
		}
		runtime.GC()
	}
	close(pGate2)
	var gotPtrSum int64
	for i := 0; i < nPtrCoros; i++ {
		gotPtrSum += <-pOut
	}
	if gotPtrSum != wantPtrSum {
		panic(fmt.Sprintf("live/disjoint GC ptr coro mismatch: got=%d want=%d", gotPtrSum, wantPtrSum))
	}

	// 3. DEAD GC pointer slot zeroing while parked: `bp` IS spilled into the coroutine frame
	//    across `bMid <- 1`, then becomes DEAD before `<-bRelease`. Verify all 64 x 32KB (~2MB)
	//    dead `*BigPayload`s are reclaimed by `runtime.GC()` WHILE all 64 coroutines stay parked!
	runtime.GC()
	var baseMS runtime.MemStats
	runtime.ReadMemStats(&baseMS)

	const nBig = 64
	bIn := make(chan *BigPayload)
	bMid := make(chan int64, nBig)
	bReady := make(chan int64, nBig)
	bRelease := make(chan int64)
	bOut := make(chan int64, nBig)

	for i := 0; i < nBig; i++ {
		go func(seed int64) {
			acc := seed * 7
			bp := <-bIn
			// `acc` AND `bp` are BOTH live across `bMid <- 1` (disjoint slots: `bp` at +32, `acc` at +40+):
			// so `bp`'s slot is NEVER overwritten by `acc`!
			bMid <- 1
			acc += bp.Tag + bp.Data[0] + bp.Data[4095]
			// `bp` is DEAD from here onward! Park-path dead-ptr zeroing clears offset 32
			// before parking at `<-bRelease`, allowing `runtime.GC()` to free all 64 x 32KB objects!
			bReady <- 1
			<-bRelease
			bOut <- acc
		}(int64(i + 1))
	}

	var wantBigSum int64
	var peakAlloc uint64
	for i := int64(1); i <= nBig; i++ {
		bIn <- makeBig(i)
		wantBigSum += i*7 + i + i*3 + (i*5 + 1)
		var curMS runtime.MemStats
		runtime.ReadMemStats(&curMS)
		if curMS.HeapAlloc > peakAlloc {
			peakAlloc = curMS.HeapAlloc
		}
	}
	for i := 0; i < nBig; i++ {
		<-bMid
	}
	for i := 0; i < nBig; i++ {
		<-bReady
	}
	// All 64 goroutines are now parked at `<-bRelease` with `bp` dead!
	runtime.GC()
	runtime.GC()
	var parkedAfterMS runtime.MemStats
	runtime.ReadMemStats(&parkedAfterMS)

	close(bRelease)
	var gotBigSum int64
	for i := 0; i < nBig; i++ {
		gotBigSum += <-bOut
	}
	if gotBigSum != wantBigSum {
		panic(fmt.Sprintf("dead-ptr zeroing scalar mismatch: got=%d want=%d", gotBigSum, wantBigSum))
	}
	if parkedAfterMS.HeapAlloc > baseMS.HeapAlloc+512000 {
		panic(fmt.Sprintf("dead parked coro ptrs were NOT reclaimed! base=%d peak=%d parkedAfter=%d",
			baseMS.HeapAlloc, peakAlloc, parkedAfterMS.HeapAlloc))
	}

	fmt.Printf("PASS 30_coro_frame_opt_gc_dwarf: out1=%d ptr=%d big=%d base=%d peak=%d parkedAfter=%d\n",
		outSum1, gotPtrSum, gotBigSum, baseMS.HeapAlloc, peakAlloc, parkedAfterMS.HeapAlloc)
}
