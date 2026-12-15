package main

import (
	"m12e2e/internal/binary"
	v "unsafe"
)

// Helper exercising per-file builtin `unsafe` alias `v` alongside main.go's alias `u` (Fix #10).
func helperUnsafePtrSize(x *int64) uintptr {
	p := v.Pointer(x)
	if p == nil {
		return 0
	}
	return v.Sizeof(*x)
}

// R3 #13: Local parameter named `unsafe` must NOT shadow aliased `v "unsafe"`.
func helperShadowedUnsafe(unsafe int64) uintptr {
	return v.Sizeof(unsafe)
}

// File B imports `m12e2e/internal/binary` under the SAME short package name `binary`
// as File A's stdlib `encoding/binary`, exercising Go Spec per-file import scoping!
func decodeAndEvalMiniWasm(code []byte) uint32 {
	r := binary.NewReader(code)
	var stack []uint32
	for r.Remaining() > 0 {
		op := r.ReadU32LEB()
		switch op {
		case 0x41: // i32.const
			v := r.ReadU32LEB()
			stack = append(stack, v)
		case 0x6a: // i32.add
			n := len(stack)
			stack[n-2] += stack[n-1]
			stack = stack[:n-1]
		}
	}
	if len(stack) == 0 {
		return 0
	}
	return stack[len(stack)-1]
}
