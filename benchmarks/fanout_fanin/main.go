package main

func worker(jobs <-chan int64, results chan<- int64) {
	for x := range jobs {
		v := x*6364136223846793005 + 1442695040888963407
		results <- (v >> 16) ^ (v & 0xffff)
	}
}

func main() {
	const numWorkers = 8
	const numJobs = 80000
	jobs := make(chan int64, 256)
	results := make(chan int64, 256)
	for w := 0; w < numWorkers; w++ {
		go worker(jobs, results)
	}
	go func() {
		for i := int64(1); i <= numJobs; i++ {
			jobs <- i
		}
		close(jobs)
	}()
	var total int64
	for i := 0; i < numJobs; i++ {
		total += <-results
	}
	println(total)
}
