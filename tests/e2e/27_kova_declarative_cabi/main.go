package main

/*
#cgo CFLAGS: -I${SRCDIR}
#include <stdio.h>
#include "cabi_helper.h"
*/
import "C"
import (
	"fmt"
	"unsafe"

	"github.com/taut-lang/gantry"
)

//go:linkname cSnprintf C.snprintf
func cSnprintf(buf unsafe.Pointer, size uintptr, format unsafe.Pointer, args ...any) int32

// Bidirectional C -> Go struct-by-value callbacks (lowered by Kova declarative C-ABI!)
//go:linkname goCbPair C.go_cb_pair
func goCbPair(p C.struct_Pair) C.struct_Pair {
	return C.struct_Pair{a: p.a * 2, b: p.b * 3}
}

//go:linkname goCbVec4 C.go_cb_vec4
func goCbVec4(v C.struct_Vec4) C.struct_Vec4 {
	return C.struct_Vec4{x: v.x * 2, y: v.y * 2, z: v.z * 2, w: v.w * 2}
}

//go:linkname goCbBig4 C.go_cb_big4
func goCbBig4(b C.struct_Big4) C.struct_Big4 {
	return C.struct_Big4{a: b.a + 1, b: b.b + 2, c: b.c + 3, d: b.d + 4}
}

type Vec4Fn = gantry.CFunc[func(v C.struct_Vec4) C.struct_Vec4]
type Big4Fn = gantry.CFunc[func(b C.struct_Big4) C.struct_Big4]

func main() {
	// 1. Small 8B struct pass + return by value
	p := C.c_add_pair(C.struct_Pair{a: 10, b: 20}, C.struct_Pair{a: 3, b: 5})
	if p.a != 13 || p.b != 25 {
		panic("c_add_pair mismatch")
	}

	// 2. 16B mixed int64 + float64 struct pass + return by value
	m := C.c_bump_mix(C.struct_MixID{a: 13, b: 4.5})
	if m.a != 20 || m.b < 7.99 || m.b > 8.01 {
		panic("c_bump_mix mismatch")
	}

	// 3. 16B HFA 4xfloat32 struct pass + return by value
	v := C.c_add_vec4(
		C.struct_Vec4{x: 1.5, y: 2.5, z: 3.5, w: 4.5},
		C.struct_Vec4{x: 0.5, y: 1.5, z: 2.5, w: 3.5},
	)
	if int(v.x) != 2 || int(v.y) != 4 || int(v.z) != 6 || int(v.w) != 8 {
		panic("c_add_vec4 HFA mismatch")
	}

	// 4. 32B >16B sret struct pass + return by value
	b := C.c_transform_big4(C.struct_Big4{a: 1, b: 2, c: 3, d: 4})
	if b.a != 101 || b.b != 202 || b.c != 303 || b.d != 404 {
		panic("c_transform_big4 sret mismatch")
	}

	// 5. Bidirectional C -> Go -> C callbacks for Pair, HFA Vec4, and >16B sret Big4!
	rp := C.c_roundtrip_go_pair(C.struct_Pair{a: 5, b: 7})
	if rp.a != 11 || rp.b != 23 {
		panic("c_roundtrip_go_pair mismatch")
	}
	rv := C.c_roundtrip_go_vec4(C.struct_Vec4{x: 1.0, y: 2.0, z: 3.0, w: 4.0})
	if int(rv.x) != 3 || int(rv.y) != 4 || int(rv.z) != 6 || int(rv.w) != 10 {
		panic("c_roundtrip_go_vec4 HFA callback mismatch")
	}
	rb := C.c_roundtrip_go_big4(C.struct_Big4{a: 10, b: 20, c: 30, d: 40})
	if rb.a != 21 || rb.b != 22 || rb.c != 33 || rb.d != 64 {
		panic("c_roundtrip_go_big4 sret callback mismatch")
	}

	// 6. Indirect C-ABI function pointer calls (`call_indirect.cabi`) on HFA Vec4 and >16B Big4!
	var vfn Vec4Fn = gantry.Func(goCbVec4)
	iv := gantry.Fn(vfn)(C.struct_Vec4{x: 3.0, y: 4.0, z: 5.0, w: 6.0})
	if int(iv.x) != 6 || int(iv.y) != 8 || int(iv.z) != 10 || int(iv.w) != 12 {
		panic("call_indirect.cabi Vec4 mismatch")
	}
	var bfn Big4Fn = gantry.Func(goCbBig4)
	ib := gantry.Fn(bfn)(C.struct_Big4{a: 5, b: 6, c: 7, d: 8})
	if ib.a != 6 || ib.b != 8 || ib.c != 10 || ib.d != 12 {
		panic("call_indirect.cabi Big4 mismatch")
	}

	// 7. ISO C11 6.5.2.2p6 variadic default argument promotion (`int8`, `uint8`, `float32`, `float64`)!
	outBuf := make([]byte, 64)
	n := cSnprintf(
		unsafe.Pointer(&outBuf[0]),
		uintptr(len(outBuf)),
		unsafe.Pointer(unsafe.StringData("%d,%u,%.1f,%.1f")),
		int8(-5),
		uint8(250),
		float32(3.5),
		float64(7.25),
	)
	got := string(outBuf[:int(n)])
	if got != "-5,250,3.5,7.2" && got != "-5,250,3.5,7.3" {
		panic("C11 vararg promotion mismatch: " + got)
	}

	fmt.Println("27_KOVA_DECLARATIVE_CABI_PASS", p.a, p.b, m.a, int(m.b), int(v.w), b.d, rp.a, int(rv.w), rb.d, int(iv.w), ib.d, got)
}
