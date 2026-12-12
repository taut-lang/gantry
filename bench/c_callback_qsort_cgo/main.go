package main

// Benchmark 5b (Stock Go reference): libc C.qsort via standard `import "C"` cgo callback
// sorting the EXACT same 100,000 deterministic int32 values for checksum-identical comparison.

/*
#include <stdlib.h>
#include <stdint.h>

extern int goQsortCmp(void *a, void *b);

static int cgo_cmp_wrap(const void *a, const void *b) {
	return goQsortCmp((void *)a, (void *)b);
}

static void run_c_qsort(void *base, size_t n, size_t sz) {
	qsort(base, n, sz, cgo_cmp_wrap);
}
*/
import "C"
import "unsafe"

//export goQsortCmp
func goQsortCmp(a, b unsafe.Pointer) C.int {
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
	C.run_c_qsort(unsafe.Pointer(&arr[0]), C.size_t(n), C.size_t(unsafe.Sizeof(arr[0])))
	chk := 0
	for i := 0; i < n; i++ {
		chk = (chk*31 + int(arr[i])) & 0x7fffffff
	}
	println(chk)
}
