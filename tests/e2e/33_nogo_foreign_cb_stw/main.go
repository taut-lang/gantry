package main

/*
#cgo CFLAGS: -I${SRCDIR} -O2
#cgo !windows LDFLAGS: -lpthread
#include "nogo_cb.h"
*/
import "C"
import (
	"fmt"
	"runtime"
)

//export go_nogo_gc_cb
func go_nogo_gc_cb(tid C.int64_t, iter C.int64_t) C.int64_t {
	// Allocate Go heap objects and trigger STW GC from a foreign C pthread
	// in a Go program with ZERO `go` statements (`RT_OFF_MT_EVER == 0`)!
	buf := make([]int64, 16)
	for i := 0; i < 16; i++ {
		buf[i] = int64(tid)*100 + int64(iter) + int64(i)
	}
	if iter%5 == 0 {
		runtime.GC()
	}
	if buf[0] != int64(tid)*100+int64(iter) || buf[15] != buf[0]+15 {
		panic("GC corrupted slice during no-go foreign pthread callback")
	}
	return C.int64_t(buf[15] - buf[0])
}

func main() {
	// NOTE: Intentionally ZERO `go` statements in this program!
	// Tests P0-A1 (entersyscall tracks SyscallExact when CONC_INIT==1 && MT_EVER==0)
	// and P0-A2 (conc_init records RT_OFF_MAIN_TID before any foreign pthread attaches).
	total := int64(C.nogo_run_foreign_gc_cb(2, 25))
	runtime.GC()
	if total != 2*25*15 {
		panic(fmt.Sprintf("unexpected total: got %d want %d", total, 2*25*15))
	}
	fmt.Println("33_NOGO_FOREIGN_CB_STW_PASS", total)
}
