package main

import (
	"fmt"
	"runtime"
	"sync"
)

type Node struct {
	ID   int64
	Val  int64
	Next *Node
}

type WorkBox struct {
	Tag   int64
	Bonus int64
	Tail  *Node
}

type SliceHolder struct {
	Buf  []int64
	Ptrs []*Node
	Str  string
}

//go:noinline
func makeNode(id int64, v int64) *Node {
	return &Node{
		ID:   id,
		Val:  v,
		Next: &Node{ID: id * 10, Val: v + 3},
	}
}

// Single-body dual-caller coroutine: invoked BOTH via `go dualWorker(...)` AND synchronously
// via `dualWorker(...)`, with 4 suspend points, a heap pointer param surviving across GC,
// and a post-suspend `[4]int64` temporary kept stack-only by sparse multi-word cover-kill.
//
//go:noinline
func dualWorker(ch chan int64, out chan int64, box *WorkBox, scale int64) {
	a := <-ch
	b := <-ch
	c := <-ch
	d := <-ch
	var tmp [4]int64
	tmp[0] = a * scale
	tmp[1] = b * scale
	tmp[2] = c * scale
	tmp[3] = d * scale
	sum := tmp[0] + tmp[1] + tmp[2] + tmp[3] + box.Tag + box.Bonus
	if box.Tail != nil {
		sum += box.Tail.ID + box.Tail.Val
		if box.Tail.Next != nil {
			sum += box.Tail.Next.Val
		}
	}
	out <- sum
}

// Single-body coroutine used to test `SYNC_OWNED` panic unwinding (`coro_sync_abort_cur_thread`):
// invoked via `go` on open channels AND synchronously on a closed channel under `defer recover()`.
//
//go:noinline
func sendTwiceWorker(in chan int64, out chan int64, delta int64) {
	x := <-in
	y := <-in
	out <- (x + y + delta)
	out <- (x*2 + y*3 + delta)
}

//go:noinline
func callSendTwiceRecover(in chan int64, out chan int64, delta int64) (recovered bool) {
	defer func() {
		if r := recover(); r != nil {
			recovered = true
		}
	}()
	sendTwiceWorker(in, out, delta)
	return false
}

// Fast-path early return vs cold loop with GC safepoints (`SunkDomPush`) & conditional defer (`opt_dstack_sink`).
//
//go:noinline
func sunkFastSlow(n int64, flag bool) int64 {
	if !flag || n <= 0 {
		return n*7 + 13
	}
	var acc int64
	for i := int64(0); i < n; i++ {
		nd := makeNode(i+1, i*2+1)
		acc += nd.ID + nd.Val + nd.Next.Val
	}
	return acc
}

//go:noinline
func sunkDeferFastSlow(n int64, doDefer bool) (res int64) {
	if !doDefer {
		return n*5 + 1
	}
	for i := int64(1); i <= n; i++ {
		v := i
		defer func() {
			res += v
		}()
	}
	return n * 10
}

// Adversarial clobber helper for `s = s[:mutateSlice(&s)]`!
//
//go:noinline
func snapIntSlice(sp *[]int64) []int64 {
	return *sp
}

//go:noinline
func snapNodeSlice(sp *[]*Node) []*Node {
	return *sp
}

//go:noinline
func mutateIntSlice(sp *[]int64, replacement []int64, hi int) int {
	*sp = replacement
	return hi
}

//go:noinline
func mutateNodeSlice(sp *[]*Node, replacement []*Node, hi int) int {
	*sp = replacement
	return hi
}

//go:noinline
func prefixResliceLoopInt(s []int64) int64 {
	var sum int64
	for len(s) > 0 {
		sum += s[len(s)-1]
		s = s[:len(s)-1]
	}
	return sum
}

//go:noinline
func prefixResliceHolder(h *SliceHolder) int64 {
	var sum int64
	for len(h.Buf) > 0 {
		sum += h.Buf[len(h.Buf)-1]
		h.Buf = h.Buf[:len(h.Buf)-1]
	}
	for len(h.Ptrs) > 0 {
		nd := h.Ptrs[len(h.Ptrs)-1]
		sum += nd.ID + nd.Val + nd.Next.Val
		h.Ptrs = h.Ptrs[:len(h.Ptrs)-1]
	}
	for len(h.Str) > 0 {
		sum += int64(h.Str[len(h.Str)-1])
		h.Str = h.Str[:len(h.Str)-1]
	}
	return sum
}

//go:noinline
func threeIndexPrefixReslice(s []int64) (int64, int, int) {
	var sum int64
	for len(s) > 2 {
		sum += s[len(s)-1]
		s = s[:len(s)-1 : cap(s)-1]
	}
	return sum, len(s), cap(s)
}

//go:noinline
func nonPrefixAndDistinctReslice(a []*Node, b []*Node) int64 {
	var sum int64
	cur := a
	for len(cur) > 0 {
		sum += cur[0].ID + cur[0].Val
		cur = cur[1:]
	}
	// One-past-the-end cap-zero reslice: MUST keep base ptr inside backing object under GC!
	zeroCap := a[cap(a):cap(a):cap(a)]
	if len(zeroCap) != 0 || cap(zeroCap) != 0 {
		panic("zeroCap reslice invariant violated")
	}
	// Distinct backing array assignment (`cur = b[1:]`): MUST preserve write barrier / store!
	cur = b[1:]
	runtime.GC()
	for len(cur) > 0 {
		sum += cur[0].ID + cur[0].Next.Val
		cur = cur[1:]
	}
	return sum
}

func main() {
	// 1. Single-body dual-caller: TrySync fast path + async `go` + blocking MT sync under GC
	ch1 := make(chan int64, 16)
	out1 := make(chan int64, 16)
	box1 := &WorkBox{Tag: 100, Bonus: 23, Tail: makeNode(7, 11)}
	// 1a. TrySync fast path (0 suspends) via synchronous call
	ch1 <- 1
	ch1 <- 2
	ch1 <- 3
	ch1 <- 4
	dualWorker(ch1, out1, box1, 3)
	rFast := <-out1

	// 1b. Async `go` calls sharing the EXACT SAME single body
	const nAsync = 8
	for i := 0; i < nAsync; i++ {
		bx := &WorkBox{Tag: int64(i + 1), Bonus: 5, Tail: makeNode(int64(i+2), int64(i*3+1))}
		go dualWorker(ch1, out1, bx, 2)
	}
	for i := int64(1); i <= nAsync*4; i++ {
		ch1 <- i
		if i%8 == 0 {
			runtime.GC()
		}
	}
	var rAsync int64
	for i := 0; i < nAsync; i++ {
		rAsync += <-out1
	}

	// 1c. Blocking synchronous call (MT wakeup + concurrent `runtime.GC()` while parked!)
	chBlock := make(chan int64)
	outBlock := make(chan int64, 2)
	boxBlock := &WorkBox{Tag: 77, Bonus: 19, Tail: makeNode(9, 13)}
	go func() {
		chBlock <- 10
		runtime.GC()
		chBlock <- 20
		runtime.GC()
		chBlock <- 30
		chBlock <- 40
	}()
	dualWorker(chBlock, outBlock, boxBlock, 4)
	rBlock := <-outBlock

	// 2. `SYNC_OWNED` panic + `defer`/`recover` unwind + post-panic STW GC liveness
	inOpen := make(chan int64, 4)
	outOpen := make(chan int64, 4)
	go sendTwiceWorker(inOpen, outOpen, 5)
	inOpen <- 6
	inOpen <- 7
	rOpen := <-outOpen + <-outOpen

	inClosed := make(chan int64, 4)
	outClosed := make(chan int64, 2)
	close(outClosed)
	inClosed <- 11
	inClosed <- 13
	recClosed := callSendTwiceRecover(inClosed, outClosed, 9)
	if !recClosed {
		panic("expected recover from closed-channel send inside single_body sync coro")
	}
	// Verify post-panic GC and subsequent async+sync coroutines work with 0 hang!
	runtime.GC()
	inPost := make(chan int64, 4)
	outPost := make(chan int64, 4)
	inPost <- 3
	inPost <- 4
	sendTwiceWorker(inPost, outPost, 1)
	rPost := <-outPost + <-outPost

	// 3. Multi-way `select` + concurrent GC pressure
	selA := make(chan int64, 4)
	selB := make(chan int64, 4)
	selOut := make(chan int64, 8)
	var wg sync.WaitGroup
	wg.Add(4)
	for w := 0; w < 4; w++ {
		go func(id int64) {
			defer wg.Done()
			var acc int64
			for k := 0; k < 4; k++ {
				select {
				case v := <-selA:
					acc += v + id
				case v := <-selB:
					acc += v*2 + id
				}
			}
			selOut <- acc
		}(int64(w + 1))
	}
	for k := int64(1); k <= 8; k++ {
		selA <- k * 3
		selB <- k * 5
		if k%4 == 0 {
			runtime.GC()
		}
	}
	wg.Wait()
	var rSel int64
	for w := 0; w < 4; w++ {
		rSel += <-selOut
	}

	// 4. `SunkDomPush` & `opt_dstack_sink` fast-path vs slow-path
	rSunk := sunkFastSlow(0, false) + sunkFastSlow(5, true) + sunkDeferFastSlow(4, false) + sunkDeferFastSlow(4, true)

	// 5. Prefix, 3-index, non-prefix, zero-cap, distinct-slice, AND clobbered-prefix reslice stress!
	vals := make([]int64, 16)
	for i := range vals {
		vals[i] = int64((i + 1) * 3)
	}
	rPref := prefixResliceLoopInt(vals)

	nodesA := make([]*Node, 8)
	nodesB := make([]*Node, 8)
	for i := 0; i < 8; i++ {
		nodesA[i] = makeNode(int64(i+1), int64((i+1)*10))
		nodesB[i] = makeNode(int64(i+101), int64((i+1)*20))
	}
	holder := &SliceHolder{
		Buf:  []int64{10, 20, 30, 40, 50},
		Ptrs: []*Node{nodesA[0], nodesA[1], nodesA[2], nodesA[3]},
		Str:  "gantry-reslice",
	}
	rHold := prefixResliceHolder(holder)

	s3 := make([]int64, 8, 12)
	for i := range s3 {
		s3[i] = int64(i + 1)
	}
	r3Sum, r3Len, r3Cap := threeIndexPrefixReslice(s3)

	rNonPref := nonPrefixAndDistinctReslice(nodesA, nodesB)

	// Adversarial clobbered prefix reslice: `s = snap(&s)[:mutate(&s, repl, 3)]`
	// Go spec §Order of evaluation guarantees left-to-right calls (`snap` BEFORE `mutate`),
	// so `s` MUST keep the ORIGINAL backing array (`1, 2, 3`), NOT `repl` (`99, 98, 97`)!
	clobInt := []int64{1, 2, 3, 4, 5}
	replInt := []int64{99, 98, 97, 96, 95}
	clobInt = snapIntSlice(&clobInt)[:mutateIntSlice(&clobInt, replInt, 3)]
	rClobInt := clobInt[0]*100 + clobInt[1]*10 + clobInt[2]

	clobNodes := []*Node{nodesA[0], nodesA[1], nodesA[2], nodesA[3]}
	clobNodes = snapNodeSlice(&clobNodes)[:mutateNodeSlice(&clobNodes, nodesB, 2)]
	runtime.GC()
	rClobNode := clobNodes[0].ID*100 + clobNodes[1].ID

	fmt.Printf(
		"fast=%d async=%d block=%d open=%d rec=%v post=%d sel=%d sunk=%d pref=%d hold=%d s3=%d/%d/%d nonpref=%d clob=%d/%d\n",
		rFast, rAsync, rBlock, rOpen, recClosed, rPost, rSel, rSunk, rPref, rHold,
		r3Sum, r3Len, r3Cap, rNonPref, rClobInt, rClobNode,
	)
}
