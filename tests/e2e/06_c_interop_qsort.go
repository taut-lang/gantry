package main

import (
	"fmt"
	"structs"
	"unsafe"

	"github.com/taut-lang/plumb"
)

// 1-word native C-ABI function pointer via Go 1.24 generic type alias!
type CmpFn = plumb.NativeFunc[func(a, b unsafe.Pointer) int32]
type BinOpC = plumb.NativeFunc[func(a, b int32) int32]

//go:linkname cQsort C.qsort
func cQsort(base unsafe.Pointer, nmemb uintptr, size uintptr, cmp CmpFn)

//go:linkname cSnprintf C.snprintf
func cSnprintf(buf unsafe.Pointer, size uintptr, format unsafe.Pointer, args ...any) int32

//go:linkname cAbs C.abs
func cAbs(x int32) int32

// Exported Go function with native C-ABI entry (`//go:linkname ... C.sym` WITH body!)
//go:linkname goMulAdd C.plumb_e2e_mul_add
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
	// 1. Verify 1-word physical layout of NativeFunc vs 2-word Go closure!
	var nativeCB CmpFn = myCmp
	var goClos func(a, b unsafe.Pointer) int32
	if unsafe.Sizeof(nativeCB) != 8 || unsafe.Sizeof(goClos) != 16 {
		panic("NativeFunc must be 1-word (8B) and Go closure 2-word (16B)")
	}
	var tbl HostCallbackTable
	if unsafe.Sizeof(tbl) != 24 || unsafe.Offsetof(tbl.Cmp) != 8 || unsafe.Offsetof(tbl.Op) != 16 {
		panic("HostCallbackTable NativeFunc field layout mismatch")
	}

	// 2. Pass Go comparator function via `plumb.NativeFunc` (auto-synthesized C-ABI trampoline) to libc `qsort`!
	arr := []int32{42, 7, 99, 13, 1, 25}
	cQsort(unsafe.Pointer(&arr[0]), uintptr(len(arr)), unsafe.Sizeof(arr[0]), nativeCB)
	if arr[0] != 1 || arr[1] != 7 || arr[2] != 13 || arr[3] != 25 || arr[4] != 42 || arr[5] != 99 {
		panic("libc qsort with NativeFunc callback failed")
	}

	// 3. Direct indirect call `cb(p1, p2)` from Go on Go-backed NativeFunc!
	cmpDirect := nativeCB(unsafe.Pointer(&arr[0]), unsafe.Pointer(&arr[5]))
	if cmpDirect >= 0 {
		panic("direct NativeFunc call failed")
	}

	// 4. Direct indirect call on C-extern NativeFunc (zero trampoline!)
	var absPtr plumb.NativeFunc[func(x int32) int32] = cAbs
	if absPtr(-123) != 123 {
		panic("C-extern NativeFunc call failed")
	}

	// 5. NativeFunc field inside `structs.HostLayout` struct + C-exported Go function (`//go:linkname ... C.*` with body)!
	tbl = HostCallbackTable{Tag: 9, Cmp: myCmp, Op: goMulAdd}
	if tbl.Cmp == nil || tbl.Op == nil {
		panic("NativeFunc nil check failed")
	}
	if tbl.Op(6, 7) != 43 {
		panic("HostLayout NativeFunc struct field call failed")
	}

	// 6. Real C variadic call (`C.snprintf`) with ISO C default arg promotion (zero Go `[]any` alloc!)
	outBuf := make([]byte, 64)
	n := cSnprintf(unsafe.Pointer(&outBuf[0]), uintptr(len(outBuf)), unsafe.Pointer(unsafe.StringData("n=%d:%d")), int32(42), int32(99))
	if n != 7 || string(outBuf[:int(n)]) != "n=42:99" {
		panic("C.snprintf variadic call failed")
	}

	fmt.Println("06_C_INTEROP_QSORT_PASS", arr[0], arr[5], cmpDirect, absPtr(-123), tbl.Op(6, 7), string(outBuf[:int(n)]))
}
