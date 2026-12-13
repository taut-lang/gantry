package main

// Benchmark 4: SwissTable map[int]int insert + lookup + delete (50,000 keys).
// Exercises Gantry's formally verified SWAR MapMatch SwissTable vs stock Go 1.27 SwissTable.

func runMapBench(n int) int {
	m := make(map[int]int)
	for i := 0; i < n; i++ {
		k := (i*2654435761 + 7) & 0x7fffffff
		m[k] = i*5 + 1
	}
	acc := 0
	for i := 0; i < n; i++ {
		k := (i*2654435761 + 7) & 0x7fffffff
		v := m[k]
		acc += v
	}
	for i := 0; i < n; i += 5 {
		k := (i*2654435761 + 7) & 0x7fffffff
		delete(m, k)
	}
	return acc + len(m)
}

func main() {
	println(runMapBench(50000))
}
