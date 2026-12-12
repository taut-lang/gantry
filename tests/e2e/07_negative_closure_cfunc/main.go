package main

import (
	"unsafe"

	"github.com/taut-lang/plumb"
)

type CmpFn = plumb.CFunc[func(a, b unsafe.Pointer) int32]

func main() {
	bias := int32(5)
	// MUST FAIL COMPILE with E_CFUNC_CLOSURE: capturing closure cannot convert to 1-word CFunc!
	var bad CmpFn = plumb.Func(func(a, b unsafe.Pointer) int32 {
		return *(*int32)(a) - *(*int32)(b) + bias
	})
	_ = bad
}
