package main

// Negative E2E test: `//go:linkname V C.sym` extern C globals MUST NOT carry a Go initializer.
// Expected compile failure: `E_EXTERN_VAR_INIT`.

//go:linkname cErrno C.errno
var cErrno int32 = 42

func main() {
	println(cErrno)
}
