package main

func main() {
	const N = 50000
	ping := make(chan int64)
	pong := make(chan int64)
	go func() {
		for i := int64(0); i < N; i++ {
			v := <-ping
			pong <- v + 1
		}
	}()
	var acc int64
	for i := int64(0); i < N; i++ {
		ping <- i
		acc += <-pong
	}
	println(acc)
}
