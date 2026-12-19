package main

/*
#cgo CFLAGS: -I${SRCDIR}
#cgo !windows LDFLAGS: -lm
#include <stdlib.h>
#include "helper.h"

static int preamble_mul(int a, int b) {
	return a * b;
}
*/
import "C"
import (
	"fmt"
	"unsafe"
)

//export go_add_cb
func go_add_cb(a C.int, b C.int) C.int {
	return a + b + 1
}

func main() {
	// 1. Static C function defined in preamble
	pm := C.preamble_mul(6, 7)
	if pm != 42 {
		panic("preamble_mul mismatch")
	}

	// 2. Companion helper.c function using HELPER_MAGIC from helper.h
	ha := C.helper_add(3, 4)
	if ha != C.int(7+C.HELPER_MAGIC) {
		panic("helper_add mismatch")
	}

	// 3. C double argument & return via Kova declarative f64 ABI
	sc := C.helper_scale(2.5, 4.0)
	if sc < 9.99 || sc > 10.01 {
		panic("helper_scale mismatch")
	}

	// 4. Companion C function calling back into Go `//export go_add_cb`
	cb := C.helper_invoke_go(10, 20)
	if cb != 62 {
		panic("helper_invoke_go callback mismatch")
	}

	// 5. C.CString -> C.helper_greet -> C.GoString / C.GoStringN -> C.free
	cs := C.CString("gantry")
	defer C.free(unsafe.Pointer(cs))
	gs := C.helper_greet(cs)
	defer C.free(unsafe.Pointer(gs))
	full := C.GoString(gs)
	prefix := C.GoStringN(gs, 2)
	if full != "hi,gantry!" || prefix != "hi" {
		panic("CString/GoString/GoStringN mismatch")
	}

	// 6. C.struct_Pair + C.sizeof_struct_Pair + C.HELPER_MAGIC
	pr := C.struct_Pair{a: 11, b: 31}
	psum := C.helper_sum_pair(&pr)
	if psum != 42 || C.sizeof_struct_Pair != 8 {
		panic("struct_Pair/sizeof mismatch")
	}

	fmt.Println("25_CGO_INTEROP_PASS", pm, ha, int(sc), cb, full, prefix, psum, C.HELPER_MAGIC, C.sizeof_struct_Pair)
}
