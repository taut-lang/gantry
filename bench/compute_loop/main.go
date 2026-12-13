package main

// Benchmark 1: Tight integer compute loop (50,000,000 iterations, LCG + bitwise mix).
// Identical Go source compiled by both Gantry (Kova -O2) and stock Go.

func runCompute(n int) int {
	x := 0x123456789abcdef
	acc := 0
	for i := 0; i < n; i++ {
		x = (x*6364136223846793005 + 1442695040888963407) & 0x7fffffffffffffff
		if (x & 1) == 0 {
			acc += (x >> 17) & 0xffff
		} else {
			acc ^= (x >> 23) & 0xffff
		}
	}
	return acc
}

func main() {
	println(runCompute(50000000))
}
