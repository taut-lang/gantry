package main

/*
#cgo CFLAGS: -I${SRCDIR}
#cgo !windows CFLAGS: -fno-asynchronous-unwind-tables -fno-unwind-tables -O2
#include "no_eh_bridge.h"
*/
import "C"
import (
	"fmt"
	"runtime"
)

var logBuf []string

func logStep(s string) {
	logBuf = append(logBuf, s)
}

func indirectRecoverHelper() any {
	return recover()
}

// 1. Direct defer recover() succeeds; nested helper recover() MUST return nil.
func testDirectVsNestedRecover() (caught string, nestedWasNil bool) {
	nestedWasNil = true
	defer func() {
		if r := recover(); r != nil {
			caught = r.(string)
		}
	}()
	defer func() {
		if indirectRecoverHelper() != nil {
			nestedWasNil = false
		}
	}()
	panic("direct-only")
}

// 2. panic(nil) produces *runtime.PanicNilError (Go 1.21+/1.24+).
func testPanicNil() (ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if _, isPNE := r.(*runtime.PanicNilError); isPNE {
				ok = true
			}
		}
	}()
	panic(nil)
}

// 3. Re-panic inside a defer caught by an earlier defer in the SAME function (lpad_ep).
func testRepanicInsideDefer() (caught string) {
	defer func() {
		logStep("d1")
		if r := recover(); r != nil {
			caught = r.(string)
		}
	}()
	defer func() {
		logStep("d2")
		panic("from-d2")
	}()
	defer func() {
		logStep("d3")
	}()
	panic("from-body")
}

// 4. runtime.Goexit runs LIFO defers without triggering recover(), cleans GC frames,
//    and leaves worker pool healthy for subsequent goroutines.
func testGoexit() bool {
	done := make(chan string, 1)
	go func() {
		keep := make([]int, 16)
		keep[0] = 42
		seq := ""
		defer func() {
			if recover() != nil {
				seq += "BAD_RECOVER"
			}
			seq += fmt.Sprintf("outer(%d)", keep[0])
			done <- seq
		}()
		defer func() {
			seq += "inner->"
		}()
		runtime.Goexit()
		seq += "UNREACHABLE"
	}()
	got := <-done
	if got != "inner->outer(42)" {
		return false
	}
	runtime.GC()
	// Confirm worker pool remains healthy after Goexit.
	done2 := make(chan int, 1)
	go func() {
		done2 <- 99
	}()
	return <-done2 == 99
}

// 5. Stackless coroutine suspension + defer interaction.
func testCoroWithDefer() bool {
	ch := make(chan int, 2)
	done := make(chan int, 1)
	go func() {
		acc := 0
		defer func() {
			done <- acc + 100
		}()
		acc += <-ch
		acc += <-ch
	}()
	ch <- 10
	runtime.GC()
	ch <- 32
	return <-done == 142
}

//export go_eh_cb
func go_eh_cb(mode C.int, arg C.int) C.int {
	if mode == 1 {
		panic("across-no-eh-c")
	}
	return arg*2 + 5
}

//export go_nested_cb
func go_nested_cb(depth C.int, triggerPanic C.int) C.int {
	if depth <= 0 {
		if triggerPanic != 0 {
			panic("nested-no-eh-c")
		}
		return 77
	}
	return C.no_eh_nested_call(depth-1, triggerPanic) + 1
}

func callNoEhRecover(mode int, arg int) (val int, caught string) {
	keep := make([]byte, 32)
	keep[0] = 'K'
	defer func() {
		runtime.GC()
		if r := recover(); r != nil {
			if keep[0] == 'K' {
				caught = r.(string)
			}
		}
	}()
	val = int(C.no_eh_call_go_cb(C.int(mode), C.int(arg)))
	return val, ""
}

func callNestedNoEhRecover(depth int, triggerPanic int) (val int, caught string) {
	defer func() {
		if r := recover(); r != nil {
			caught = r.(string)
		}
	}()
	val = int(C.no_eh_nested_call(C.int(depth), C.int(triggerPanic)))
	return val, ""
}

func main() {
	c1, nestedNil := testDirectVsNestedRecover()
	if c1 != "direct-only" || !nestedNil {
		panic("direct vs nested recover failed")
	}

	if !testPanicNil() {
		panic("panic(nil) *runtime.PanicNilError failed")
	}

	logBuf = nil
	c3 := testRepanicInsideDefer()
	if c3 != "from-d2" || len(logBuf) != 3 || logBuf[0] != "d3" || logBuf[1] != "d2" || logBuf[2] != "d1" {
		panic("re-panic inside defer LIFO failed")
	}

	if !testGoexit() {
		panic("runtime.Goexit failed")
	}

	if !testCoroWithDefer() {
		panic("coroutine + defer failed")
	}

	// Normal non-panicking call through -fno-asynchronous-unwind-tables C frame
	vNorm, cNorm := callNoEhRecover(0, 10)
	if vNorm != 25 || cNorm != "" {
		panic("normal C callback failed")
	}

	// Panicking Go callback crossing -fno-asynchronous-unwind-tables C frame!
	_, cCross := callNoEhRecover(1, 10)
	if cCross != "across-no-eh-c" {
		panic("panic across no-eh C frame failed")
	}

	// Follow-up normal call + GC proves C-fence & FOREIGN_DEPTH stayed balanced!
	runtime.GC()
	vAfter, cAfter := callNoEhRecover(0, 20)
	if vAfter != 45 || cAfter != "" {
		panic("post-recovery normal C callback failed")
	}

	// Nested Go -> no-EH C -> Go -> no-EH C -> Go callback panic & recovery!
	vNestOk, cNestOk := callNestedNoEhRecover(2, 0)
	if vNestOk != 79 || cNestOk != "" {
		panic("nested normal C callback failed")
	}
	_, cNestPan := callNestedNoEhRecover(2, 1)
	if cNestPan != "nested-no-eh-c" {
		panic("nested panic across no-eh C frames failed")
	}

	fmt.Println("29_DWARF_EH_CFENCE_PASS", c1, c3, vNorm, cCross, vAfter, vNestOk, cNestPan)
}
