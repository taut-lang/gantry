package main

import (
	"unsafe"

	"github.com/taut-lang/gantry"
)

type CmpFn = gantry.CFunc[func(a, b unsafe.Pointer) int32]

func main() {
	bias := int32(5)
	// MUST FAIL COMPILE with E_CFUNC_CLOSURE: capturing closure cannot convert to 1-word CFunc!
	var bad CmpFn = gantry.Func(func(a, b unsafe.Pointer) int32 {
		return *(*int32)(a) - *(*int32)(b) + bias
	})
	_ = bad
}
