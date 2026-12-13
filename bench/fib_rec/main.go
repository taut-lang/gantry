package main

// Benchmark 2: Pure recursive Fibonacci fib(38) (~126M recursive calls).
// Identical Go source compiled by both Gantry (Kova -O2) and stock Go.

func fib(n int) int {
	if n <= 1 {
		return n
	}
	return fib(n-1) + fib(n-2)
}

func main() {
	println(fib(38))
}
