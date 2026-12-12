package main

// Benchmark 5a (Plumb): Native C.qsort with zero-cgo `plumb.NativeFunc` callback
// sorting 100,000 deterministic int32 values (~1.6M C -> Go callbacks).

import (
	"unsafe"

	"github.com/taut-lang/plumb"
)

type CmpFn = plumb.NativeFunc[func(a, b unsafe.Pointer) int32]

//go:linkname cQsort C.qsort
func cQsort(base unsafe.Pointer, nmemb uintptr, size uintptr, cmp CmpFn)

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

func main() {
	n := 100000
	arr := make([]int32, n)
	x := 123456789
	for i := 0; i < n; i++ {
		x = (x*1103515245 + 12345) & 0x7fffffff
		arr[i] = int32(x)
	}
	var cb CmpFn = myCmp
	cQsort(unsafe.Pointer(&arr[0]), uintptr(n), unsafe.Sizeof(arr[0]), cb)
	chk := 0
	for i := 0; i < n; i++ {
		chk = (chk*31 + int(arr[i])) & 0x7fffffff
	}
	println(chk)
}
