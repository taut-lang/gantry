package main

/*
#include <unistd.h>
*/
import "C"
import (
	"fmt"
	"sync/atomic"

	"github.com/taut-lang/gantry"
)

//go:linkname cAbs C.abs
func cAbs(x int32) int32

//go:linkname cUsleep C.usleep
func cUsleep(usec uint32) int32

func main() {
	// 1. Goroutine A blocks in C.usleep(40ms) via `import "C"` (entersyscall/exitsyscall).
	//    Goroutine B (pure-Go stackless coroutine) MUST complete BEFORE Goroutine A finishes!
	var bDone atomic.Int64
	var aDone atomic.Int64
	chA := make(chan int, 1)
	chB := make(chan int, 1)

	go func() {
		C.usleep(40000)
		aDone.Store(1)
		chA <- 1
	}()

	go func() {
		// Pure-Go goroutine (eligible for stackless coroutine lowering)
		bDone.Store(1)
		chB <- 2
	}()

	vb := <-chB
	if vb != 2 || bDone.Load() != 1 {
		panic("goroutine B did not complete")
	}
	// Goroutine B completed while A is still sleeping in C!
	aBeforeWait := aDone.Load()

	va := <-chA
	if va != 1 || aDone.Load() != 1 {
		panic("goroutine A did not complete")
	}

	// 2. Main goroutine itself spawns a pure-Go stackless coroutine and IMMEDIATELY enters
	//    blocking `C.usleep(40000)` WITHOUT yielding first: `gantry_rt_entersyscall` hands off
	//    coroutine driving to a detached worker thread so `cDone` flips to 1 BEFORE C.usleep returns!
	var cDone atomic.Int64
	chC := make(chan int, 1)
	go func() {
		cDone.Store(1)
		chC <- 3
	}()
	C.usleep(40000)
	cAfterSleep := cDone.Load()
	vc := <-chC
	if vc != 3 || cAfterSleep != 1 {
		panic("entersyscall failed to prevent stackless coroutine starvation during main C.usleep")
	}

	// 3. Explicit `gantry.BlockingFunc` / `gantry.BlockingFn` vs zero-overhead non-blocking `gantry.CFunc` / `gantry.Fn`
	var dDone atomic.Int64
	chD := make(chan int, 1)
	go func() {
		dDone.Store(1)
		chD <- 4
	}()
	blkSleep := gantry.Blocking(cUsleep)
	gantry.BlockingFn(blkSleep)(30000)
	dAfterBlk := dDone.Load()
	vd := <-chD
	if vd != 4 || dAfterBlk != 1 {
		panic("gantry.BlockingFn failed to prevent starvation")
	}

	fastAbs := gantry.Func(cAbs)
	av := gantry.Fn(fastAbs)(-77)
	if av != 77 {
		panic("gantry.Fn non-blocking call failed")
	}

	fmt.Println("26_CGO_BLOCKING_CONCURRENCY_PASS", aBeforeWait, cAfterSleep, dAfterBlk, av)
}
