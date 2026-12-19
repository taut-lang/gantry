package gantry

// CFunc marks a 1-word native C-ABI (cdecl/AAPCS64/SysV/Win64) function pointer
// with exact Go signature F. Uses `*[0]F` so it is 100% legal standard Go (1.20-1.28),
// passes gopls/go vet/types2 with zero errors, supports native `nil` comparisons and
// passing `nil` for C NULL callbacks, and has exact 1-word PointerSize layout
// (marked PtrBytes=0 / no-scan inside Gantry).
type CFunc[F any] *[0]F

// StdcallFunc marks a 1-word native Windows stdcall function pointer with signature F.
type StdcallFunc[F any] *[0]F

// Func converts a non-capturing Go function or //go:linkname C.* extern into a 1-word CFunc[F].
// F is inferred automatically (`cb := gantry.Func(myCmp)`). Capturing closures are rejected
// statically by Gantry (`E_CFUNC_CLOSURE`).
func Func[F any](fn F) CFunc[F] { return nil }

// Stdcall converts a non-capturing Go function or //go:linkname stdcall.* extern into StdcallFunc[F].
func Stdcall[F any](fn F) StdcallFunc[F] { return nil }

// Fn returns a strongly-typed callable view so callers can write `gantry.Fn(cb)(a, b)`.
// 100% type-checked in standard gopls/go vet; Gantry lowers `gantry.Fn(cb)(...)` directly
// to a zero-overhead C-ABI indirect call (`OP_CALL_INDIRECT`).
func Fn[F any](p CFunc[F]) F { var z F; return z }

// StdcallFn returns a strongly-typed callable view for Windows stdcall indirect calls (`gantry.StdcallFn(cb)(...)`).
func StdcallFn[F any](p StdcallFunc[F]) F { var z F; return z }

// BlockingFunc marks a 1-word native C-ABI function pointer whose calls may block the
// current OS thread (e.g. C sleep, blocking I/O, or slow FFI calls). Uses `*[0]F` so it
// is 100% legal standard Go (1.20-1.28) with zero non-standard comment directives.
// Gantry wraps `gantry.BlockingFn(cb)(...)` calls with `entersyscall`/`exitsyscall`
// scheduler handoff hooks so other goroutines never starve while the C call executes.
type BlockingFunc[F any] *[0]F

// Blocking converts a non-capturing Go function or //go:linkname C.* extern into a
// 1-word BlockingFunc[F]. Capturing closures are rejected statically (`E_CFUNC_CLOSURE`).
func Blocking[F any](fn F) BlockingFunc[F] { return nil }

// BlockingFn returns a strongly-typed callable view for blocking-safe C-ABI indirect calls
// (`gantry.BlockingFn(cb)(...)`). Unlike zero-overhead non-blocking `gantry.Fn(cb)(...)`,
// `BlockingFn` detaches/notifies the goroutine scheduler before entering C and re-acquires on return.
func BlockingFn[F any](p BlockingFunc[F]) F { var z F; return z }
