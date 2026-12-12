# Plumb (`github.com/taut-lang/plumb`)

**Plumb** is a formally verified, standalone **Go 1.24–1.28** compiler written in **Taut + Kova** — with **zero local `go` compiler dependency**, **zero LLVM / C compiler / external linker dependency**, and a **100% Pure-Taut Go Runtime (0 `.c` files)**.

> **Design Doc**: See [`docs/DESIGN.md`](docs/DESIGN.md) for the complete architecture, `CFunc`/`StdcallFunc` & `C.`/`stdcall.` calling convention spec, 20-item formal verification matrix, and Stage-0 -> Stage-1 (`syntax` + `types2`) bootstrap roadmap.

---

## Key Highlights

- **Standalone Go 1.24–1.28 Native Compilation**: Compiles Go 1.24–1.28 programs directly to **37 KB** native Mach-O ARM64 executables in ~35–95 ms via **Go-MIR -> Kova KIR v0.1 -> Kova ThinLTO** (zero `go`, `clang`, `llvm`, `ld`, or `codesign`).
- **Pure-Taut Go Runtime (0 `.c` files, 0 multi-package overlays)**: Go strings, `SliceGrow`, SwissTable SWAR maps, interface `itab` dispatch, OpenDefer + loop defer + SJLJ `panic`/`recover`, and C-interop boundary guards compile from `runtime/` to a standalone 66 KB pure-KIR runtime (`plumb_rt.kir`, 90 functions, 0 `_taut_*` symbols).
- **First-Class `C.` / `stdcall.` & `plumb.{CFunc,StdcallFunc}[F]`** (zero `//llgo:*` extensions, 100% `gopls`/`go vet` clean!):
  - Standard Go package at repo root (`cfunc.go`):
    ```go
    package plumb
    type CFunc[F any] *[0]F
    type StdcallFunc[F any] *[0]F
    func Func[F any](fn F) CFunc[F]
    func Stdcall[F any](fn F) StdcallFunc[F]
    func Fn[F any](p CFunc[F]) F
    func StdcallFn[F any](p StdcallFunc[F]) F
    ```
  - **1-word native pointer layout** (`unsafe.Sizeof(cb) == 8` on 64-bit, `PtrBytes = 0` no-scan inside Plumb, vs 2-word `16B` Go closures), native `nil` support (`var cb CmpFn = nil`, `cb == nil`, C NULL callbacks), usable directly inside `structs.HostLayout` structs and passed straight to C libraries like libc `qsort`.
  - Automatic **C-ABI callback trampoline synthesis** via `plumb.Func(myCmp)`, zero-overhead `OP_CALL_INDIRECT` calls via `plumb.Fn(cb)(a, b)`, static rejection of capturing closures (`E_CFUNC_CLOSURE`), direct C-ABI exports (`//go:linkname local C.sym` with body), **C variadic `...` default argument promotion** (`C.snprintf`, zero Go `[]any` allocation), and Windows `stdcall.` target gating (`E_STDCALL_NON_WINDOWS`).
- **3-Tier Formal Verification (Covering the 20-Item Marmot Verification Taxonomy)**:
  - **Tier 1 (Taut L0Fast + L1-Z3 + `--strict-overflow`)**: `2,076` L0-fast + `327` L1-Z3 proofs across `cmd/plumb`, `layout/` (`--strict-overflow`: 217 L0 + 98 L1), and `runtime/` (`--strict-overflow`: 165 L0 + 24 L1); `57 @verify.checkfree`, `85 where`, `79 ensures`, `4 @mem.no_cow`.
  - **Tier 2 (`@verify.model_check` + Per-Compile Cert Verifier)**: `8/8` concurrent protocol checks PASS (`ChanRingState`, `ChanWakeState`, `RunqState`, `GcStwState` — 4 exhaustive safety proofs + 4 negative-control fault counterexamples) + fail-closed `mir/cert.taut` auditing BCE, Escape, and OpenDefer LIFO certificates on every compile.
  - **Tier 3 (Lean 4.36, 0 `sorry`)**: `16/16` native `--export-lean4` proof obligations audited via `taut verify-proofs --solver lean4` + `13/13` Lean 4 metatheory theorems in [`proofs/lean4/PlumbMetatheory.lean`](proofs/lean4/PlumbMetatheory.lean) (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Stage-0 -> Stage-1 Bootstrap Checkpoint**: All **15/15** non-test upstream Go `syntax/*.go` files parse cleanly; **4/15** (`tokens.go`, `pos.go`, `nodes.go`, `type.go` — 109 functions, 111 KB KIR, 137 verified escape certs) already pass full single-file `parse -> check -> MIR -> cert-verify -> KIR emit`.

---

## Native C Interop Example (`tests/e2e/06_c_interop_qsort/main.go`)

```go
package main

import (
	"structs"
	"unsafe"

	"github.com/taut-lang/plumb"
)

//go:linkname cQsort C.qsort
func cQsort(base unsafe.Pointer, nmemb uintptr, size uintptr, cmp CmpFn)

//go:linkname cSnprintf C.snprintf
func cSnprintf(buf unsafe.Pointer, size uintptr, format unsafe.Pointer, args ...any) int32

//go:linkname goMulAdd C.plumb_e2e_mul_add
func goMulAdd(a, b int32) int32 { return a*10 + b }

type CmpFn = plumb.CFunc[func(a, b unsafe.Pointer) int32]

type DispatchTable struct {
	_   structs.HostLayout
	Tag int32
	Cmp CmpFn // 1-word native code pointer (PtrBytes=0) at offset 8
}

func myCmp(a, b unsafe.Pointer) int32 {
	va := *(*int32)(a)
	vb := *(*int32)(b)
	if va < vb { return -1 }
	if va > vb { return 1 }
	return 0
}
// Usage: cb := plumb.Func(myCmp); cQsort(..., cb); res := plumb.Fn(cb)(p1, p2)
```

Compile and execute directly with Plumb (zero `go`, zero `clang`, zero LLVM):

```bash
./plumb run tests/e2e/06_c_interop_qsort
# (or file path: ./plumb run tests/e2e/06_c_interop_qsort/main.go)
# Output: 06_C_INTEROP_QSORT_PASS 1 99 -1 123 43 n=42:99  (57ms total, 37 KB Mach-O arm64)
```

---

## Quickstart

### Build Plumb & Pure-Taut Runtime (with Taut + Kova)

```bash
mkdir -p build

# 1. Build standalone Pure-Taut Go Runtime KIR (0 .c files)
taut build runtime/rt_exports.taut --backend kova --lib static --no-runtime --opt O2 \
  --emit-kir build/plumb_rt.kir -o build/plumb_rt.a
kova check build/plumb_rt.kir

# 2. Build standalone Plumb compiler binary (Kova -O2: 808 KB native binary)
taut build cmd/plumb/main.taut --backend kova --opt O2 -o plumb

# 3. Compile & run Go 1.24+ programs directly (directory or file path; no `go` binary!)
./plumb run tests/e2e/01_basic
./plumb run tests/e2e/06_c_interop_qsort/main.go
./plumb check --target windows-amd64 tests/e2e/08_negative_stdcall_nonwin
./plumb toolchain path 1.24.3
```

### Run Full Verification Suite

```bash
# Formatting check
taut fmt --check toolchain layout runtime front mir backend cmd proofs tests tools

# Tier 1: Static L0Fast + L1-Z3 + --strict-overflow proofs
taut check toolchain
taut check layout --strict-overflow
taut check runtime --strict-overflow
taut check front
taut check mir
taut check backend/kova
taut check cmd/plumb
taut check tools/verify_lean4/main.taut
taut check tools/bench/main.taut

# Tier 2: Exhaustive concurrency model checking (4 protocols + 4 fault controls)
taut modelcheck runtime/protocols.taut

# Pure-Taut unit tests (Kova + LLVM AOT Perceus live=0 leak checks)
taut test tests/unit_test.taut runtime/runtime_test.taut --backend kova
taut test tests/unit_test.taut runtime/runtime_test.taut --backend aot

# Tier 3: Pure-Taut Lean 4 export audit (16/16) + PlumbMetatheory (13/13, 0 sorry; zero Python!)
taut run tools/verify_lean4/main.taut --backend kova

# Baseline Benchmarks: Plumb (Kova -O2) vs Stock Go
taut run tools/bench/main.taut --backend kova
```

---

## Baseline Benchmarks: Plumb (Kova `-O2`) vs Stock Go (`go1.27.4 darwin/arm64`)

Measured on Apple Silicon (`darwin/arm64`) via `taut run tools/bench/main.taut --backend kova` (cold single-package compile with stdlib pre-cached on both sides; runtime = median of 5 runs with mandatory exact checksum parity):

| Benchmark | Workload | Plumb Build | Go 1.27 Build | Plumb Size | Go Raw / Stripped (`-s -w`) | Plumb Run (med5) | Go 1.27 Run (med5) | Speed (`Go/Plumb`) | Checksum |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `compute_loop` | 50M LCG + bitwise mix iterations | **52.3 ms** | 134.2 ms | **36.4 KB** | 1,789 KB / 1,167 KB | **72.66 ms** | 70.33 ms | **0.97x** | `819249089211` |
| `fib_rec` | Recursive `fib(38)` (~126M calls) | **48.2 ms** | 128.1 ms | **36.4 KB** | 1,789 KB / 1,167 KB | **117.62 ms** | 93.45 ms | **0.79x** | `39088169` |
| `slice_grow` | 20 × 100K `append` (2M total) + scan | **55.1 ms** | 131.2 ms | **36.4 KB** | 1,789 KB / 1,167 KB | **18.33 ms** | 8.87 ms | **0.48x** | `2701312` |
| `map_ops` | 50K SwissTable insert + lookup + delete | **59.3 ms** | 128.9 ms | **36.4 KB** | 1,789 KB / 1,167 KB | **6.82 ms** | 4.85 ms | **0.71x** | `6249965000` |
| `c_callback_qsort` | 100K `int32` libc `C.qsort` (~1.6M callbacks; `CFunc` vs `cgo`) | **56.2 ms** | 843.2 ms | **36.4 KB** | 1,945 KB / 1,202 KB | **12.44 ms** | 56.66 ms | **4.55x faster** | `1461957780` |

**Key Takeaways & M2 Optimization Targets:**
- **Compile speed & binary footprint**: Plumb builds **2.2x–2.7x faster** than Go 1.27 on pure Go (**15.0x faster** than `cgo`) and emits **36.4 KB** standalone Mach-O arm64 binaries (**49x–53x smaller** than raw Go, **32x–33x smaller** than stripped `-s -w` Go). Linking `libkova` in-process (eliminating the `kova check` + `kova exe` subprocess spawns) can cut compile time further to ~20–25 ms.
- **Zero-cgo C callbacks (`c_callback_qsort`)**: `plumb.CFunc` / `plumb.Func` runs **4.55x faster** than Go `cgo` callbacks (`12.44 ms` vs `56.66 ms`) with zero C preamble boilerplate.
- **M2 hot-path bottlenecks identified**:
  1. `slice_grow` (`0.48x`): inline the `len < cap` fast-path of `append` in `mir/builder_call.taut` instead of calling `plumb_rt_slice_append_*` per element, and use uninitialized `malloc` + `memmove` for pointer-free slice growth.
  2. `fib_rec` (`0.79x`): promote scalar locals directly to SSA values instead of `Alloca` stack slots and emit leaf/internal register ABI hints.
  3. `map_ops` (`0.71x`): specialize `plumb_rt_map_{get,set}_i64` to bypass the generic `(key_hi, key_lo, is_str)` branch on every integer map operation.

---

## M0 + M1 Scorecard

| Metric | Measured Result |
|---|---|
| Compiler + Runtime Source | **36 `.taut` files · 13,682 LOC** (max file 1,079 LOC, `0 .c` files) |
| Taut Metaprogramming | `19 comptime`, `18 quote`, `5 pack_bits`, `10 @ffi.repr`, `10 @derive`, `34 @ffi.export` |
| Tier 1 Static Proofs | `cmd/plumb`: **2,076 L0-fast + 327 L1-Z3** · `layout` (`--strict-overflow`): **217 L0 + 98 L1** · `runtime` (`--strict-overflow`): **165 L0 + 24 L1** |
| Tier 2 Model Checking & Certs | **8/8** `@verify.model_check` checks PASS · Per-compile `mir/cert.taut` fail-closed auditor active on every build |
| Tier 3 Lean 4 Proofs | **16/16** exported `TautSpec.lean` kernel certs + **13/13** `PlumbMetatheory.lean` theorems (**0 `sorry`**, standard axioms only) |
| Unit Tests | **6/6** PASS on Kova & LLVM AOT (**Perceus `live=0`** on every test) |
| Compiler Binary Size | **808 KB** (Kova `-O2`, 827,800 B) · **984 KB** (LLVM `-O2` parity, 1,007,752 B) · Runtime KIR: **66 KB** (67,601 B) |
| Go 1.24+ Native E2E Suite | **10/10** PASS (`01`–`06` native execution 37 KB Mach-O arm64, `07`/`08`/`10` fail-closed diagnostics, `08` Windows target OK, `09` + 4 upstream `syntax/*.go` files OK) |
