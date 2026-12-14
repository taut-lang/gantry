package main

func withDefer(x uint64) (out uint64) {
	out = x
	defer func() {
		out = (out ^ 0x55aa55aa) + 7
	}()
	return x*3 + 11
}

func withRecover(x uint64) (out uint64) {
	defer func() {
		if r := recover(); r != nil {
			out = x*17 + 29
		}
	}()
	if (x & 1) == 0 {
		panic("boom")
	}
	return x*13 + 5
}

func main() {
	var acc uint64 = 1
	for i := uint64(0); i < 500000; i++ {
		acc = acc*31 + withDefer(i)
	}
	for i := uint64(0); i < 20000; i++ {
		acc = acc*31 + withRecover(i)
	}
	println(acc)
}
