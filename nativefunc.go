// Package plumb defines zero-overhead native function pointer type aliases
// recognized natively by the Plumb Go 1.24-1.28 compiler.
//
// In standard Go toolchains, NativeFunc[F] and StdcallFunc[F] are transparent
// Go 1.24 generic type aliases to F so packages remain valid standard Go.
// In Plumb, they enforce a 1-word native code pointer layout (distinct from
// 2-word Go closures), validate that F is a func type, statically reject
// capturing closures (E_NATIVEFUNC_CLOSURE), synthesize C-ABI callback
// trampolines for top-level Go functions, and take direct symbol addresses
// for //go:linkname ... C.* / stdcall.* externs.
package plumb

// NativeFunc marks a Go function type as a 1-word native C-ABI (cdecl/AAPCS64/SysV/Win64)
// function pointer suitable for passing directly to C APIs (e.g. libc qsort).
type NativeFunc[F any] = F

// StdcallFunc marks a Go function type as a 1-word native Windows stdcall
// function pointer (valid on Windows targets; rejected on non-Windows targets).
type StdcallFunc[F any] = F
