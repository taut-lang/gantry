package main

import (
	"sync"
	"sync/atomic"
)

func main() {
	const workers = 4
	const iters = 50000
	var mu sync.Mutex
	var shared int64
	var atom atomic.Int64
	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		id := int64(w + 1)
		go func() {
			defer wg.Done()
			for i := int64(0); i < iters; i++ {
				mu.Lock()
				shared += id + (i & 7)
				mu.Unlock()
				atom.Add(1)
			}
		}()
	}
	wg.Wait()
	println(shared + atom.Load())
}
