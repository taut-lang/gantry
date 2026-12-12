package main

import "fmt"

var trace int

func recordStep(v int) {
	trace = trace*10 + v
}

func testOpenDefer() (res int) {
	x := 1
	defer recordStep(x) // evaluated as 1 at defer time -> runs LAST
	x = 2
	defer recordStep(x) // evaluated as 2 -> runs SECOND
	defer func() {
		recordStep(3) // runs FIRST
		res += 100    // modifies named return value!
	}()
	return 42
}

func testLoopDefer() {
	for i := 1; i <= 3; i++ {
		defer recordStep(i)
	}
}

func risky(trigger bool) (recovered int) {
	defer func() {
		if r := recover(); r != nil {
			recovered = 777
		}
	}()
	if trigger {
		panic("boom")
	}
	return 111
}

func main() {
	trace = 0
	r1 := testOpenDefer()
	if r1 != 142 || trace != 321 {
		panic("open defer LIFO / named return failed")
	}

	trace = 0
	testLoopDefer()
	if trace != 321 {
		panic("loop defer LIFO failed")
	}

	rNorm := risky(false)
	rRec := risky(true)
	if rNorm != 111 || rRec != 777 {
		panic("panic/recover failed")
	}
	fmt.Println("05_DEFER_PANIC_RECOVER_PASS", r1, trace, rNorm, rRec)
}
