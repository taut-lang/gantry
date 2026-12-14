package main

func main() {
	const N = 200000
	const B = 64
	ping := make(chan int64, B)
	pong := make(chan int64, B)
	go func() {
		for i := int64(0); i < N; i++ {
			v := <-ping
			pong <- (v*3 + 1) ^ 0x55
		}
	}()
	var acc int64
	for base := int64(0); base < N; base += B {
		for j := int64(0); j < B; j++ {
			ping <- base + j
		}
		for j := int64(0); j < B; j++ {
			acc += <-pong
		}
	}
	println(acc)
}
