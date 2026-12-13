package main

import (
	"fmt"
	"structs"
	"unsafe"

	"github.com/taut-lang/gantry"
)

// 1-word native C-ABI function pointers (`*[0]F`, PtrBytes=0, 100% gopls/go vet clean!)
type CmpFn = gantry.CFunc[func(a, b unsafe.Pointer) int32]
type BinOpC = gantry.CFunc[func(a, b int32) int32]

//go:linkname cQsort C.qsort
func cQsort(base unsafe.Pointer, nmemb uintptr, size uintptr, cmp CmpFn)

//go:linkname cSnprintf C.snprintf
func cSnprintf(buf unsafe.Pointer, size uintptr, format unsafe.Pointer, args ...any) int32

//go:linkname cAbs C.abs
func cAbs(x int32) int32

// Exported Go function with native C-ABI entry (`//go:linkname ... C.sym` WITH body!)
//go:linkname goMulAdd C.gantry_e2e_mul_add
func goMulAdd(a, b int32) int32 {
	return a*b + 1
}

func myCmp(a, b unsafe.Pointer) int32 {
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

type HostCallbackTable struct {
	_   structs.HostLayout
	Tag int64
	Cmp CmpFn
	Op  BinOpC
}

func main() {
	// 1. Verify native `nil` support and 1-word physical layout of CFunc vs 2-word Go closure!
	var nilCB CmpFn = nil
	if nilCB != nil {
		panic("nil CFunc must equal nil")
	}
	nativeCB := gantry.Func(myCmp)
	if nativeCB == nil {
		panic("non-nil CFunc must not equal nil")
	}
	var goClos func(a, b unsafe.Pointer) int32
	if unsafe.Sizeof(nativeCB) != 8 || unsafe.Sizeof(goClos) != 16 {
		panic("CFunc must be 1-word (8B) and Go closure 2-word (16B)")
	}
	var tbl HostCallbackTable
	if unsafe.Sizeof(tbl) != 24 || unsafe.Offsetof(tbl.Cmp) != 8 || unsafe.Offsetof(tbl.Op) != 16 {
		panic("HostCallbackTable CFunc field layout mismatch")
	}

	// 2. Pass Go comparator function via `gantry.Func(myCmp)` (auto-synthesized C-ABI trampoline) to libc `qsort`!
	arr := []int32{42, 7, 99, 13, 1, 25}
	cQsort(unsafe.Pointer(&arr[0]), uintptr(len(arr)), unsafe.Sizeof(arr[0]), nativeCB)
	if arr[0] != 1 || arr[1] != 7 || arr[2] != 13 || arr[3] != 25 || arr[4] != 42 || arr[5] != 99 {
		panic("libc qsort with CFunc callback failed")
	}

	// 3. Direct indirect call `gantry.Fn(cb)(p1, p2)` from Go on Go-backed CFunc!
	cmpDirect := gantry.Fn(nativeCB)(unsafe.Pointer(&arr[0]), unsafe.Pointer(&arr[5]))
	if cmpDirect >= 0 {
		panic("direct CFunc call failed")
	}

	// 4. Direct indirect call on C-extern CFunc (`gantry.Func(cAbs)`, zero Go trampoline!)
	absPtr := gantry.Func(cAbs)
	if gantry.Fn(absPtr)(-123) != 123 {
		panic("C-extern CFunc call failed")
	}

	// 5. CFunc field inside `structs.HostLayout` struct + C-exported Go function (`//go:linkname ... C.*` with body)!
	tbl = HostCallbackTable{Tag: 9, Cmp: gantry.Func(myCmp), Op: gantry.Func(goMulAdd)}
	if tbl.Cmp == nil || tbl.Op == nil {
		panic("CFunc nil check failed")
	}
	if gantry.Fn(tbl.Op)(6, 7) != 43 {
		panic("HostLayout CFunc struct field call failed")
	}

	// 6. Real C variadic call (`C.snprintf`) with ISO C default arg promotion (zero Go `[]any` alloc!)
	outBuf := make([]byte, 64)
	n := cSnprintf(unsafe.Pointer(&outBuf[0]), uintptr(len(outBuf)), unsafe.Pointer(unsafe.StringData("n=%d:%d")), int32(42), int32(99))
	if n != 7 || string(outBuf[:int(n)]) != "n=42:99" {
		panic("C.snprintf variadic call failed")
	}

	fmt.Println("06_C_INTEROP_QSORT_PASS", arr[0], arr[5], cmpDirect, gantry.Fn(absPtr)(-123), gantry.Fn(tbl.Op)(6, 7), string(outBuf[:int(n)]))
}
