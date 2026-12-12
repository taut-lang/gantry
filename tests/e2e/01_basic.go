package main

import "fmt"

const (
	FlagRead = 1 << iota
	FlagWrite
	FlagExec
)

func fib(n int) int {
	if n <= 1 {
		return n
	}
	return fib(n-1) + fib(n-2)
}

func divmod(a, b int) (int, int) {
	return a / b, a % b
}

func classify(x int) int {
	switch x {
	case 1, 2:
		return 10
	case 3:
		return 30
	default:
		return 99
	}
}

func main() {
	// Arithmetic, recursion, multi-return, bitwise, iota, switch, min/max/clear
	q, r := divmod(47, 5)
	a, b := 3, 7
	a, b = b, a // parallel swap

	sumRange := 0
	for i := range 6 {
		sumRange += i
	}

	// Go 1.22+ per-iteration loop variable scoping with capturing closures!
	funcs := make([]func() int, 0, 4)
	for i := 0; i < 4; i++ {
		funcs = append(funcs, func() int {
			return i * 10
		})
	}
	closSum := funcs[0]() + funcs[1]() + funcs[2]() + funcs[3]()

	// min / max / clear on slice
	mn := min(15, 4, 22, 9)
	mx := max(15, 4, 22, 9)
	buf := []int{1, 2, 3}
	clear(buf)

	if fib(10) != 55 {
		panic("fib failed")
	}
	if q != 9 || r != 2 {
		panic("divmod failed")
	}
	if a != 7 || b != 3 {
		panic("swap failed")
	}
	if (FlagRead | FlagWrite | FlagExec) != 7 {
		panic("iota failed")
	}
	if classify(2) != 10 || classify(3) != 30 || classify(5) != 99 {
		panic("switch failed")
	}
	if sumRange != 15 {
		panic("range n failed")
	}
	if closSum != 60 {
		panic("go1.22 per-iter loop var scoping failed")
	}
	if mn != 4 || mx != 22 || buf[0] != 0 || buf[2] != 0 {
		panic("min/max/clear failed")
	}
	fmt.Println("01_BASIC_PASS", fib(10), q, r, closSum, mn, mx)
}
