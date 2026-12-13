package main

import "sync"

// Benchmark 6: Multi-goroutine buffered channel fan-out / fan-in throughput
// (4 worker goroutines x 5,000 messages = 20,000 channel operations + WaitGroup).

const (
	ringWorkers   = 4
	ringPerWorker = 5000
)

func runChanBench() int64 {
	jobs := make(chan int64, 256)
	results := make(chan int64, 256)

	var wg sync.WaitGroup
	for w := 0; w < ringWorkers; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			var local int64
			for v := range jobs {
				local += v*3 + 1
			}
			results <- local
		}()
	}

	go func() {
		for i := int64(1); i <= ringWorkers*ringPerWorker; i++ {
			jobs <- i
		}
		close(jobs)
	}()

	var total int64
	for w := 0; w < ringWorkers; w++ {
		total += <-results
	}
	wg.Wait()
	return total
}

func main() {
	println(runChanBench())
}
