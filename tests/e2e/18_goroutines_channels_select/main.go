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

	fmt.Printf("PASS 18_goroutines_channels_select: unbuf=%d shared=%d atom=%d res=%d sel=%d cas=%d once=%d\n",
		a+b, sharedSum, atomIDs.Load(), resSum, selSum, raw, onceHits)
}
