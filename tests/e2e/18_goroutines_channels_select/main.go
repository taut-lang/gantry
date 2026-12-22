package main

import (
	"fmt"
	"sync"
	"sync/atomic"
	"time"
)

type Job struct {
	ID  int
	Val int
}

func worker(id int, jobs <-chan Job, results chan<- int, wg *sync.WaitGroup, mu *sync.Mutex, shared *int, atomCnt *atomic.Int64) {
	defer wg.Done()
	for j := range jobs {
		v := j.Val*2 + 1
		mu.Lock()
		*shared += j.Val
		mu.Unlock()
		atomCnt.Add(int64(j.ID))
		results <- v
	}
}

func main() {
	// 1. Unbuffered synchronous rendezvous channel (`make(chan int)`)
	unbuf := make(chan int)
	go func() {
		unbuf <- 42
		unbuf <- 58
		close(unbuf)
	}()
	a, ok1 := <-unbuf
	b, ok2 := <-unbuf
	c, ok3 := <-unbuf
	if !ok1 || !ok2 || ok3 || a != 42 || b != 58 || c != 0 {
		panic("unbuffered channel rendezvous failed")
	}

	// 2. Buffered fan-out / fan-in worker pool + `sync.Mutex` + `sync.WaitGroup` + `sync.Once` + `atomic.Int64`
	const numWorkers = 4
	const numJobs = 40
	jobs := make(chan Job, 8)
	results := make(chan int, numJobs)
	if cap(jobs) != 8 || cap(results) != numJobs {
		panic("channel cap mismatch")
	}

	var wg sync.WaitGroup
	var mu sync.Mutex
	var once sync.Once
	var onceHits int
	var sharedSum int
	var atomIDs atomic.Int64

	for w := 0; w < numWorkers; w++ {
		wg.Add(1)
		go func(wid int) {
			once.Do(func() {
				onceHits++
			})
			worker(wid, jobs, results, &wg, &mu, &sharedSum, &atomIDs)
		}(w)
	}

	for i := 1; i <= numJobs; i++ {
		jobs <- Job{ID: i, Val: i * 10}
	}
	close(jobs)

	wg.Wait()
	close(results)

	if onceHits != 1 {
		panic("sync.Once executed wrong count")
	}
	// Expected: sum(i=1..40) = 820; sharedSum = 8200; results = sum(2*10*i + 1) = 16440
	if sharedSum != 8200 || atomIDs.Load() != 820 {
		panic("mutex or atomic sum mismatch")
	}
	resSum := 0
	for r := range results {
		resSum += r
	}
	if resSum != 16440 {
		panic("fan-in results sum mismatch")
	}

	// 3. Multi-case `select` with `default:` + blocking recv from two channels + send case
	ch1 := make(chan int, 2)
	ch2 := make(chan int, 2)
	defHit := 0
	select {
	case <-ch1:
		panic("unexpected recv from empty ch1")
	default:
		defHit = 1
	}
	if defHit != 1 {
		panic("select default not taken")
	}

	// Select send case
	sentOk := 0
	select {
	case ch1 <- 100:
		sentOk = 1
	default:
		panic("expected ch1 send to succeed")
	}
	if sentOk != 1 || len(ch1) != 1 {
		panic("select send failed")
	}

	// Blocking multi-channel select receiving from concurrent senders
	t0 := time.Now()
	go func() {
		time.Sleep(2 * time.Millisecond)
		ch2 <- 200
		ch1 <- 300
	}()
	selSum := 0
	for k := 0; k < 3; k++ {
		select {
		case v := <-ch1:
			selSum += v
		case v := <-ch2:
			selSum += v
		}
	}
	elapsed := time.Since(t0)
	if selSum != 600 || elapsed.Nanoseconds() < 0 {
		panic("multi-case select sum mismatch")
	}

	// 4. Direct `atomic.AddInt64` / `CompareAndSwapInt64`
	var raw int64 = 10
	if atomic.AddInt64(&raw, 5) != 15 {
		panic("atomic.AddInt64 failed")
	}
	if !atomic.CompareAndSwapInt64(&raw, 15, 99) || atomic.LoadInt64(&raw) != 99 {
		panic("atomic.CompareAndSwapInt64 failed")
	}

	// 5. Phase 4.1d stackless coroutine frame packing:
	//    (a) non-suspend `if`/`for` BBs + disjoint-state slot reuse across sequential suspends + `select`
	//    (b) branching pre-def intra-segment interference safety (both branches exercised concurrently)
	pIn := make(chan int64, 4)
	pAck := make(chan int64, 4)
	pOut := make(chan int64, 4)
	pSel := make(chan int64, 4)
	go func() {
		// Non-suspend multi-BB `if`/`for` computation before first suspend (0B frame spill)
		var base int64 = 0
		for i := int64(1); i <= 5; i++ {
			if i%2 == 0 {
				base += i * 2
			} else {
				base += i
			}
		}
		// Phase A: `a1` and `a2` live ONLY across `pAck <- 1`
		a1 := <-pIn
		a2 := base + a1*3
		pAck <- 1
		pOut <- a1 + a2
		// Phase B: `b1` and `b2` live ONLY across `pAck <- 2` (reuses Phase A's frame bytes!)
		b1 := <-pIn
		b2 := b1*5 + 7
		pAck <- 2
		// Multi-way `select` combining Phase B with `pSel`
		select {
		case s := <-pSel:
			pOut <- b1 + b2 + s
		case s := <-pIn:
			pOut <- b1 + b2 + s
		}
	}()
	pIn <- 10
	if <-pAck != 1 {
		panic("phase41d disjoint phase A ack mismatch")
	}
	// base = 1 + 4 + 3 + 8 + 5 = 21; a1=10, a2=51 => a1+a2 = 61
	rA := <-pOut
	pIn <- 20
	if <-pAck != 2 {
		panic("phase41d disjoint phase B ack mismatch")
	}
	pSel <- 100
	// b1=20, b2=107, s=100 => 227
	rB := <-pOut
	if rA != 61 || rB != 227 {
		panic("phase41d disjoint-state frame reuse mismatch")
	}

	// 5b. Branching pre-def intra-segment interference: both `brA` and `brB` computed before `if`,
	//     each live across a different branch's suspend point (`brAck <- 1` vs `brAck <- 2`).
	brIn := make(chan int64, 2)
	brAck := make(chan int64, 2)
	brOut := make(chan int64, 2)
	for run := 0; run < 2; run++ {
		go func() {
			x := <-brIn
			brA := x + 10
			brB := x * 20
			if x > 0 {
				brAck <- 1
				brOut <- brA
			} else {
				brAck <- 2
				brOut <- brB
			}
		}()
	}
	brIn <- 7
	brIn <- -3
	ackSum := <-brAck + <-brAck
	outSum := <-brOut + <-brOut
	// branch 1: 7+10=17 (ack 1), branch 2: -3*20=-60 (ack 2) => ackSum=3, outSum=-43
	if ackSum != 3 || outSum != -43 {
		panic("phase41d branching pre-def interference mismatch")
	}
	packCheck := rA + rB + outSum

	// 5c. MT coroutine `select` post-registration re-check stress (`CoroSelectMtState`):
	//     exercises tight `pAck <- 1` / `pSel <- v` races between main thread and `coro_mt_worker`!
	mtIn := make(chan int64, 4)
	mtAck := make(chan int64, 4)
	mtSel := make(chan int64, 4)
	mtAlt1 := make(chan int64, 1)
	mtAlt2 := make(chan int64, 1)
	mtAlt3 := make(chan int64, 1)
	mtOut := make(chan int64, 4)
	go func() {
		for {
			base, ok := <-mtIn
			if !ok {
				return
			}
			mtAck <- 1
			select {
			case v := <-mtSel:
				mtOut <- base + v
			case v := <-mtAlt1:
				mtOut <- base + v
			case v := <-mtAlt2:
				mtOut <- base + v
			case v := <-mtAlt3:
				mtOut <- base + v
			}
		}
	}()
	var mtSum int64 = 0
	for k := int64(1); k <= 200; k++ {
		mtIn <- k
		<-mtAck
		mtSel <- 10
		mtSum += <-mtOut
	}
	close(mtIn)
	// sum(k=1..200) + 200*10 = 20100 + 2000 = 22100
	if mtSum != 22100 {
		panic("mt coro select stress mismatch")
	}

	fmt.Printf("PASS 18_goroutines_channels_select: unbuf=%d shared=%d atom=%d res=%d sel=%d cas=%d once=%d pack=%d\n",
		a+b, sharedSum, atomIDs.Load(), resSum, selSum, raw, onceHits, packCheck)
}
