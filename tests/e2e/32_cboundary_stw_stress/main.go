package main

/*
#cgo CFLAGS: -I${SRCDIR} -O2
#cgo !windows LDFLAGS: -lpthread
#include "cb_stress.h"
*/
import "C"
import (
	"fmt"
	"os"
	"runtime"
	"sync"
	"sync/atomic"
	"time"
	"unsafe"

	"github.com/taut-lang/gantry"
)

//go:linkname rawInvokeNonleaf C.cb_stress_invoke_nonleaf_direct
func rawInvokeNonleaf(fn gantry.CFunc[func(x int64) int64], x int64) int64

//export go_alloc_cb
func go_alloc_cb(depth C.int64_t, seed C.int64_t) C.int64_t {
	buf := make([]int64, 16)
	for i := 0; i < 16; i++ {
		buf[i] = int64(seed) + int64(i)
	}
	if depth <= 0 {
		return C.int64_t(buf[0] + buf[15])
	}
	sub := C.cb_stress_nested(depth-1, seed+1)
	if buf[0] != int64(seed) || buf[15] != int64(seed)+15 {
		panic("GC corrupted live slice during nested Go->C->Go callback")
	}
	return sub + C.int64_t(buf[1]-buf[0])
}

//export go_foreign_alloc_cb
func go_foreign_alloc_cb(tid C.int64_t, iter C.int64_t) C.int64_t {
	s := make([]int64, 8)
	s[0] = int64(tid)*1000 + int64(iter)
	s[7] = s[0] + 7
	return C.int64_t(s[7] - s[0])
}

func pureArithCb(a, b int32) int32 {
	if a < b {
		return -1
	}
	if a > b {
		return 1
	}
	return 0
}

func coldPanicCmpCb(a, b unsafe.Pointer) int32 {
	va := *(*int32)(a)
	vb := *(*int32)(b)
	if va < vb {
		return -1
	}
	if va > vb {
		return 1
	}
	return 0
}

func allocNonleafCb(x int64) int64 {
	s := make([]int64, 4)
	s[0] = x + 1
	return s[0]
}

func callCmpRecover(a, b unsafe.Pointer) (res int32, panicked bool) {
	defer func() {
		if r := recover(); r != nil {
			panicked = true
		}
	}()
	cb := gantry.Func(coldPanicCmpCb)
	res = int32(C.cb_stress_call_cmp((*[0]byte)(unsafe.Pointer(cb)), a, b))
	return res, false
}

func main() {
	// Optional negative control mode: calling a non-leaf Go callback via non-blocking
	// `//go:linkname` MUST abort fail-fast under `GANTRY_CHECK_CBOUNDARY=1`!
	if os.Getenv("GANTRY_TEST_MISANNOT") == "1" {
		v := rawInvokeNonleaf(gantry.Func(allocNonleafCb), 41)
		fmt.Println("UNEXPECTED_NO_ABORT", v)
		return
	}

	// 1. Multi-thread nested Go->C->Go->C->Go callbacks + concurrent STW GC hammer!
	var stopGC atomic.Int64
	var gcDone sync.WaitGroup
	gcDone.Add(1)
	go func() {
		defer gcDone.Done()
		for i := 0; i < 80 && stopGC.Load() == 0; i++ {
			runtime.GC()
			time.Sleep(100 * time.Microsecond)
		}
	}()

	var wg sync.WaitGroup
	var nestedSum atomic.Int64
	for w := 0; w < 4; w++ {
		wg.Add(1)
		workerId := int64(w)
		go func() {
			defer wg.Done()
			var local int64
			for i := 0; i < 40; i++ {
				local += int64(C.cb_stress_nested(3, workerId*100+int64(i)))
			}
			nestedSum.Add(local)
		}()
	}

	// 2. Foreign pure-C pthreads lazily attaching and allocating Go heap objects during STW GC!
	foreignTotal := int64(C.cb_stress_run_foreign_pthreads(2, 60))
	wg.Wait()
	stopGC.Store(1)
	gcDone.Wait()
	runtime.GC()

	// 3. Tier-1 StrictPureLeaf & Tier-2 ColdPanicSunkPureLeaf (both normal path AND nil-panic recovery!)
	arithRes := int32(C.cb_stress_call_arith((*[0]byte)(unsafe.Pointer(gantry.Func(pureArithCb))), 3, 9))
	va := int32(10)
	vb := int32(20)
	cmpOk, panOk := callCmpRecover(unsafe.Pointer(&va), unsafe.Pointer(&vb))
	_, panNil := callCmpRecover(nil, unsafe.Pointer(&vb))
	if arithRes != -1 || cmpOk != -1 || panOk || !panNil {
		panic("pure-leaf / cold-panic-sunk callback check failed")
	}

	// 4. SpinWait negative control (must NEVER deadlock even under GOMAXPROCS=1!)
	var spinFlag atomic.Int64
	var spinDone atomic.Int64
	chSpin := make(chan int, 1)
	go func() {
		for spinFlag.Load() == 0 {
		}
		spinDone.Store(1)
		chSpin <- 99
	}()
	time.Sleep(2 * time.Millisecond)
	spinFlag.Store(1)
	sv := <-chSpin
	if sv != 99 || spinDone.Load() != 1 {
		panic("spin-loop negative control failed")
	}

	fmt.Println("32_CBOUNDARY_STW_STRESS_PASS", nestedSum.Load(), foreignTotal, arithRes, cmpOk, panNil, sv)
}
