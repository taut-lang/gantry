package main

// Benchmark 3: Slice growth & linear scan (20 rounds x 100,000 appends = 2,000,000 appends).
// Exercises Gantry's formally verified SliceGrow vs stock Go runtime.growslice.

func runSliceBench(rounds int, n int) int {
	total := 0
	for r := 0; r < rounds; r++ {
		s := make([]int, 0, 4)
		for i := 0; i < n; i++ {
			s = append(s, i*3+r)
		}
		sum := 0
		for i := 0; i < len(s); i++ {
			sum += s[i]
		}
		total ^= sum
	}
	return total
}

func main() {
	println(runSliceBench(20, 100000))
}
