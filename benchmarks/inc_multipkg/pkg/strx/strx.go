package strx

func HashBytes(b []byte) uint64 {
	var h uint64 = 14695981039346656037
	for i := 0; i < len(b); i++ {
		h ^= uint64(b[i])
		h *= 1099511628211
	}
	return h
}

func RepeatHex(n int) string {
	out := make([]byte, n)
	const hex = "0123456789abcdef"
	for i := 0; i < n; i++ {
		out[i] = hex[(i*7+3)&15]
	}
	return string(out)
}
