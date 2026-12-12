package main

import (
	"unsafe"

	"github.com/taut-lang/plumb"
)

type CmpFn = plumb.NativeFunc[func(a, b unsafe.Pointer) int32]

func main() {
	bias := int32(5)
	// MUST FAIL COMPILE with E_NATIVEFUNC_CLOSURE: capturing closure cannot convert to 1-word NativeFunc!
	var bad CmpFn = func(a, b unsafe.Pointer) int32 {
		return *(*int32)(a) - *(*int32)(b) + bias
	}
	_ = bad
}
