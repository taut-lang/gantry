package mathx

func Mix64(x uint64) uint64 {
	x ^= x >> 30
	x *= 0xbf58476d1ce4e5b9
	x ^= x >> 27
	x *= 0x94d049bb133111eb
	return x ^ (x >> 31)
}

func SumSeries(n int) uint64 {
	var s uint64
	for i := 1; i <= n; i++ {
		s += Mix64(uint64(i))
	}
	return s
}
