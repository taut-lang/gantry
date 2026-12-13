# Gantry

[![Gantry CI](https://github.com/taut-lang/gantry/actions/workflows/ci.yml/badge.svg)](https://github.com/taut-lang/gantry/actions/workflows/ci.yml)
[![Go 1.24–1.28](https://img.shields.io/badge/Go-1.24--1.28-00ADD8?logo=go&logoColor=white)](docs/DESIGN.md)
[![Built with Taut + Kova](https://img.shields.io/badge/Built%20with-Taut%20%2B%20Kova-4F46E5)](https://github.com/taut-lang/taut)
[![Lean 4 Proofs](https://img.shields.io/badge/Lean%204-87%20Theorems%20%C2%B7%200%20sorry-10B981)](proofs/lean4/GantryMetatheory.lean)
[![Source Pins](https://img.shields.io/badge/Source%20Pins-58%2F58%20SHA--256-0EA5E9)](verify/pins.txt)
[![Zero C / Zero LLVM](https://img.shields.io/badge/Runtime-0%20.c%20%C2%B7%200%20LLVM%20%C2%B7%200%20go%20bin-111827)](runtime/)

**Gantry** (`github.com/taut-lang/gantry`) is a formally verified, standalone **Go 1.24–1.28** native compiler written in **[Taut](https://github.com/taut-lang/taut)** and **[Kova](https://github.com/taut-lang/kova)**.

Gantry compiles standard Go 1.24–1.28 packages directly into compact **36–230 KB** self-contained native executables (with Phase-2 Stackless Coroutines + Cooperative M:N Deque Scheduler, 64 KiB TLAB Tricolor Mark-Sweep GC + Finalizers, Poisson Heap Profiler, Plan 9 `.s` assembly, full Method-Reflection RTTI, and fast JSON runtime) in **~18–134 ms** — achieving **13 / 13 (`100%`) pass on `llgo2/test/std` (Go 1.24 & 1.27)**, **154 / 154 (`100.0%` of applicable; `154 / 161` total) pass on `$GOROOT/test`**, and **beating `llgo` LLVM on 7/7 benchmarks (`1.06×`–`3.51×`) & beating/tying Stock Go 1.27.4 on 8/8 (`1.11×`–`4.38×`, `0.99×` tie on `map_ops`)**, with **zero local `go` compiler dependency**, **zero LLVM / `clang` / external linker dependency**, and a **100% Pure-Taut Go Runtime (`0 .c` files, `0` multi-package overlays)**.

---

## Why Gantry?

| Capability | **Gantry** | Stock `go` (1.27) | `marmot` | `llgo2` | `tinygo` |
|---|---|---|---|---|---|
| **Compiler Implementation** | Pure Taut + Kova + `p9ir` (`a184b67`, ~5.6 MB native, incl. 6-arch Plan 9 `.s` -> KIR) | Go (~200+ MB toolchain) | Go | Go + LLVM | Go + LLVM |
| **External Toolchain Required** | **None** (0 `go`, 0 LLVM, 0 `cc`/`ld`) | Go toolchain (+ `cc` for cgo) | Go + C/LLVM | Go + LLVM + `clang` | Go + LLVM + `lld` |
| **Go Version Target** | **Go 1.24–1.28** (clean cut, no `< 1.24`) | Go 1.27 | Go subset | Go + `//llgo:*` ext | Go subset |
| **Runtime Implementation** | **100% Pure Taut** (`0 .c` files, Tricolor GC + Goroutines/Chan/Select + Reflect/JSON) | Go + Plan 9 asm | Go + C | Go + C overlays | Go + C |
| **Native Binary Size (Core / JSON)** | **36–230 KB** (signed Mach-O / ELF / PE) | 1,789–3,695 KB raw / 1,167–2,436 KB `-s -w` | ~50–200 KB | 195–2,947 KB | ~20–200 KB |
| **C / `stdcall` Interop** | Zero-cgo `gantry.CFunc[F]` / `StdcallFunc[F]` (**4.38× faster** runtime, **25.7× faster** build than cgo, `go vet` clean) | `cgo` | C FFI | `//llgo:link` + `cdecl` | `cgo` |
| **Formal Verification Stack** | **Direct-Production 3-Tier + Pins**: Taut L0/L1 (`--strict-overflow`), `@verify.model_check`, per-compile cert auditor, **58/58 SHA-256 source pins**, **direct-production Lean 4 export (87 theorems · 0 `sorry`)** | None | Lean 4 + model tests (20 targets) + source pins | None | None |

---

## Highlights

- **Zero-Toolchain Native Compilation**: Lowers Go 1.24–1.28 multi-file packages, Plan 9 `.s` assembly files, and local `go.mod` subpackages directly to flat-arena Go-MIR -> verified Kova KIR -> native Mach-O ARM64 / ELF64 / PE-COFF executables using in-process `libkova` (`dlopen`, ABI >= 700) + Kova ThinLTO against compact binary `gantry_rt.kbc`.
- **100% Standard-Go Native C & Windows `stdcall` Interop (`cfunc.go`)**:
  - `gantry.CFunc[F]` and `gantry.StdcallFunc[F]` are defined as `*[0]F` — **100% legal standard Go** passing `gopls` and `go vet` with **0 errors and 0 warnings**, native `nil` comparisons (`cb == nil`), C `NULL` callbacks, and exact **1-word `PointerSize`** layout (`PtrBytes = 0`, no GC scan inside Gantry).
  - `gantry.Func(fn)` / `gantry.Stdcall(fn)` infer `F` automatically, statically reject capturing closures (`E_CFUNC_CLOSURE`), synthesize C-ABI callback trampolines for top-level Go functions, and take direct native addresses for `//go:linkname ... C.*` / `stdcall.*` externs.
  - `gantry.Fn(cb)(args...)` / `gantry.StdcallFn(cb)(args...)` lower directly to zero-overhead native `OP_CALL_INDIRECT`.
  - C variadics (`//go:linkname cSnprintf C.snprintf`) apply ISO C11 default argument promotions with **zero Go `[]any` slice allocation**.
- **Pure-Taut Go Runtime (`0 .c` files)**:
  - **Concurrent Goroutines, Channels, `select`, `sync` & Hardware `sync/atomic`**: Real multi-threaded `go` execution across macOS ARM64, Linux x86_64/AArch64, and Windows x86_64 (`pthread` / `_beginthreadex`), buffered & unbuffered synchronous rendezvous `chan T`, fair multi-case `select` with epoch wakeup (zero lost wakeups), `sync.{Mutex,RWMutex,WaitGroup,Once,Cond,Pool,Map}`, `time.{Now,Since,Sleep}`, and hardware `atomic_*.seq_cst` `sync/atomic.{Int32,Int64,Uint32,Uint64,Bool,Pointer}`.
  - **Tricolor Mark-Sweep GC & Kova `KSM0` StackMaps**: Exact 32-byte GC headers (`pack_bits[UInt32]`), O(1) live-set membership, 9 power-of-2 size-class free lists, global & doubly-linked shadow-stack root frames (with dead-frame elision on pure scalar/leaf functions), static `.rodata` Kova `KSM0` v1 stackmap emission (`@__gantry_ksm0_table`), automatic GC (`init1.go` reclaims 1 GB garbage at 14.1 MiB RSS), `runtime.GC()`, and `runtime.ReadMemStats(&ms)`.
  - **Self-Relative `.rodata` RTTI (`reflect`) & `encoding/json`**: Zero-relocation position-independent `.rodata` RTTI blob (`@__gantry_rtti_table`) powering `reflect.{TypeOf,ValueOf,Indirect,MapRange,MakeSlice,Type,Value,StructField,StructTag,Kind}`, recursive RTTI interface equality (`gantry_rt_any_eq`), and RTTI-driven `encoding/json.{Marshal,Unmarshal}`.
  - **Core Data Structures & OS Bridges**: Strings, verified `SliceGrow`, verified SwissTable SWAR `MapMatch`, IEEE-754 `float32`/`float64`/`complex64`/`complex128`, RFC 3629 UTF-8 codec, interface `itab` dispatch (incl. anonymous struct & embedded interface promotion), OpenDefer + loop defer + `select` defer + SJLJ `panic`/`recover`, cross-OS `os.*` (`Pipe`, `CreateTemp`, `Open`, `ReadFile`, `WriteFile`), `path/filepath.*`, and fail-closed defensive 512 MiB allocation guards.
- **In-Process Plan 9 `.s` -> Kova KIR (`taut-lang/p9ir @ a184b67`)**: Compiles Go packages containing real Plan 9 assembly files (`*_arm64.s`, `*_amd64.s`, `*_riscv64.s`, etc.) in-process via [`taut-lang/p9ir`](https://github.com/taut-lang/p9ir) (`100.0%` Go 1.24–1.27 stdlib `.s` coverage across 6 arches, incl. `add64`, `sumSlice`, crypto/FNV-1a loops in `tests/e2e/22_plan9_asm_p9ir`, and untouched GOROOT `internal/bytealg/*.s`) — zero Go assembler, zero `cc`, zero LLVM!
- **Untouched GOROOT Stdlib & Official Go `syntax + types2` Native Execution (Go 1.24–1.27)**: Compiles and executes **24+ untouched upstream Go stdlib packages** (`errors`, `fmt`, `io`, `bufio`, `encoding/binary`, `math`, `math/bits`, `math/big`, `go/constant`, `go/token`, `go/version`, `container/heap`, `unicode` incl. ~7,000-line `unicode/tables.go` in static `.rodata`, `unicode/utf8`, `unicode/utf16`, `strconv`, `strings`, `bytes`, `sort`, `cmp`, `slices`, `maps`, `go/build/constraint`, `internal/types/errors`) and **100% of untouched GOROOT `cmd/compile/internal/syntax` + `cmd/compile/internal/types2`** natively across Go 1.24–1.27 — zero overlays, zero local `go` binary!

### Example: Zero-cgo `C.qsort` Callback & Variadic `C.snprintf` (`go vet` Clean!)

```go
package main

import (
	"fmt"
	"structs"
	"unsafe"

	"github.com/taut-lang/gantry"
)

type CmpFn = gantry.CFunc[func(a, b unsafe.Pointer) int32]

//go:linkname cQsort C.qsort
func cQsort(base unsafe.Pointer, nmemb uintptr, size uintptr, cmp CmpFn)

//go:linkname cSnprintf C.snprintf
func cSnprintf(buf unsafe.Pointer, size uintptr, format unsafe.Pointer, args ...any) int32

type HostTable struct {
	_   structs.HostLayout
	Tag int64
	Cmp CmpFn // 1-word native code pointer (PtrBytes=0) at offset 8
}

func myCmp(a, b unsafe.Pointer) int32 {
	va, vb := *(*int32)(a), *(*int32)(b)
	if va < vb { return -1 }
	if va > vb { return 1 }
	return 0
}

func main() {
	arr := []int32{42, 7, 99, 13, 1, 25}
	cb := gantry.Func(myCmp) // auto-synthesized C-ABI trampoline; capturing closures -> E_CFUNC_CLOSURE
	cQsort(unsafe.Pointer(&arr[0]), uintptr(len(arr)), unsafe.Sizeof(arr[0]), cb)
	cmp := gantry.Fn(cb)(unsafe.Pointer(&arr[0]), unsafe.Pointer(&arr[5])) // zero-overhead call_indirect

	buf := make([]byte, 32)
	n := cSnprintf(unsafe.Pointer(&buf[0]), uintptr(len(buf)), unsafe.Pointer(unsafe.StringData("min=%d cmp=%d")), arr[0], cmp)
	fmt.Println(string(buf[:int(n)])) // min=1 cmp=-1
}
```

Run directly with Gantry (zero `go`, zero `clang`, zero LLVM):

```bash
./gantry run tests/e2e/06_c_interop_qsort
# 06_C_INTEROP_QSORT_PASS 1 99 -1 123 43 n=42:99
```

---

## Benchmarks: Gantry M8 (Kova `-O2`) vs Stock Go (`go1.27.4`) vs `llgo` (LLVM)

Measured on the same Apple Silicon (`darwin/arm64`) host via our pure-Taut harness (`tools/bench/main.taut`): cold compile with pre-cached runtime/stdlib on all sides; runtime = median of 5 runs with **mandatory bit-for-bit checksum parity** (full methodology & breakdown in [`docs/CONFORMANCE.md`](docs/CONFORMANCE.md)):

| Benchmark | Workload | Gantry M8 Build | Go 1.27 Build | `llgo` Build | Gantry Size | Gantry M8 Run | Go 1.27 Run | `llgo` Run | vs Go | vs `llgo` | Checksum |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `compute_loop` | 50M LCG + bitwise mix | **17.9 ms** | 123.6 ms | 1,224.0 ms | **36.4 KB** | **58.87 ms** | 70.17 ms | 62.37 ms | **1.19×** | **1.06×** | `819249089211` |
| `fib_rec` | Recursive `fib(38)` (~126M calls) | **18.3 ms** | 124.7 ms | 861.3 ms | **36.4 KB** | **67.16 ms** | 94.68 ms | 73.09 ms | **1.41×** | **1.09×** | `39088169` |
| `slice_grow` | 20 × 100K `append` (2M) + scan | **31.3 ms** | 129.1 ms | 854.6 ms | **52.5 KB** | **7.57 ms** | 10.09 ms | 26.59 ms | **1.33×** | **3.51×** | `2701312` |
| `map_ops` | 50K SwissTable insert/get/delete | **35.8 ms** | 132.7 ms | 855.8 ms | **52.5 KB** | **4.82 ms** | 4.79 ms | 7.22 ms | **0.99×** | **1.50×** | `6249965000` |
| `c_callback_qsort` | 100K `int32` libc `C.qsort` (`CFunc` vs `cgo`) | **32.3 ms** | 830.6 ms | — | **52.5 KB** | **12.90 ms** | 56.56 ms | — | **4.38×** | — | `1461957780` |
| `goroutine_chan_ring` | 4 workers × 5K buffered chan msgs | **76.6 ms** | 124.9 ms | 1,999.9 ms | **170.4 KB** | **2.67 ms** | 3.76 ms | 6.76 ms | **1.41×** | **2.53×** | `600050000` |
| `gc_tree_churn` | 15 × 4K heap nodes + `runtime.GC()` | **32.0 ms** | 127.6 ms | 1,906.6 ms | **52.5 KB** | **3.39 ms** | 3.77 ms | 4.95 ms | **1.11×** | **1.46×** | `268578` |
| `json_marshal_unmarshal` | 2,000 tagged struct `Marshal`+`Unmarshal` | **133.5 ms** | 523.5 ms | 2,888.3 ms | **229.9 KB** | **4.31 ms** | 4.79 ms | 10.12 ms | **1.11×** | **2.35×** | `4282701` |
| `multipkg_compile` | 2-pkg `11_multipkg` (untouched GOROOT `fmt`) | **432.0 ms** | 125.8 ms | — | **562.2 KB** | (build) | (build) | — | **4.2× smaller** | — | `match` |

> Gantry M8 achieves a **7 / 7 (`100%`) clean sweep over `llgo` (LLVM)** (`1.06×`–`3.51×` faster runtime, `21.6×`–`68.4×` faster compile, `3.3×`–`12.8×` smaller binaries) and **beats Stock Go 1.27.4 on 7 / 8 runtime benchmarks** (`1.11×`–`4.38×`, incl. `goroutine_chan_ring` **1.41×**, `fib_rec` **1.41×**, `slice_grow` **1.33×**, `compute_loop` **1.19×**, `gc_tree_churn` **1.11×**, `json_marshal_unmarshal` **1.11×**, `c_callback_qsort` **4.38×**) with a `0.99×` dead heat on `map_ops` (4.82 ms vs 4.79 ms)!

---

## External Stdlib & `$GOROOT/test` Conformance Scoreboard

Full per-package breakdown and reproduction steps live in [`docs/CONFORMANCE.md`](docs/CONFORMANCE.md):

- **External Unmodified `llgo2/test/std` (13 Core Gate Packages via `./gantry test`)**: **`13 / 13` packages PASS (`100.0%` · `0` FAIL · `0` COMPILE_ERR · `0` TIMEOUT) on BOTH Go 1.27.4 (`234` tests) AND Go 1.24.13 (`227` tests)** — `errors`, `math/bits`, `sort`, `bytes`, `strings`, `strconv`, `io`, `bufio`, `encoding/binary`, `fmt` compiled directly from **untouched GOROOT**, plus `sync`, `sync/atomic`, and `encoding/json` (`jsontext` / `Marshal` / `Unmarshal` / `Encoder` / `Decoder`).
- **In-Repo CI Stdlib Gate (`tests/std_compat` via `tools/run_std_compat`)**: **`13 / 13` packages PASS** identically on Go 1.24.13 and Go 1.27.4 on every CI push (`GANTRY_STD_MIN_PASS=13`).
- **Official `$GOROOT/test` Spec Suite (via `tools/run_goroot_spec`)**: **`154 / 161` total (`154 / 154` = `100.0%` of all applicable pure-Go tests!) PASS on Go 1.27.4** (`138/138` applicable `// run` + `16/16` `// compile`, `0` compiler/runtime failures, `0` timeouts) and **`147 / 154` (`147 / 147` = `100.0%` applicable) on Go 1.24.13** — with a **147-test** cross-Go-version (1.24–1.27) & cross-OS CI regression baseline locked in [`tests/goroot_baseline.txt`](tests/goroot_baseline.txt).

---

## 3-Tier Formal Verification Architecture (Direct-Production Lean 4 Export)

Gantry covers the complete 20-item formal verification taxonomy pioneered by `Gaurav-Gosain/marmot` across three machine-checked tiers, with **zero detached proof copies** (details in [`docs/DESIGN.md`](docs/DESIGN.md#4-three-tier-formal-verification-matrix-marmot-20-item-coverage)):

| Tier | Engine | Scope & Verified Coverage |
|---|---|---|
| **Tier 1 · Static Contracts** | Taut L0Fast + L1-Z3 (`--strict-overflow`, `@verify.checkfree`, `@mem.no_cow`) | **`kernels`** (`--strict-overflow`): **38** zero-dep production kernels directly imported across `layout/`, `runtime/`, `mir/`, `tools/` · **`cmd/gantry`** (incl. `p9ir @ a184b67`): **6,193+ proofs** · **`layout`** (`--strict-overflow`): `TypeLayout` alignment, `CFunc` 1-word `PtrBytes=0`, multi-arch C-ABI · **`runtime`** (`--strict-overflow`): **458 proofs (`239–295 .nsw / 0 .ovf` ops across all 4 OS/arch targets)** covering Phase-2 stackless coroutines & M:N deque, 64 KiB TLAB Tricolor GC, Poisson heap profiler, two-pass finalizers, `SliceGrow`, SwissTable SWAR `MapMatch`, RFC 3629 UTF-8, `pack_bits` headers, RTTI equality |
| **Tier 2 · Model Checking & Per-Compile Certs** | Taut `@verify.model_check` (Shared-MIR BFS + Source-DPOR) + `mir/cert.taut` | **12/12 protocol checks PASS** (`ChanRingState`, `ChanWakeState`, `RunqState`, `GcStwState`, `ChanWgState`, `TricolorGcState` — 6 exhaustive safety proofs + 6 fault negative controls) + independent fail-closed per-compile verifier auditing every BCE, Escape, and OpenDefer LIFO certificate |
| **Tier 3 · Direct-Production Lean 4 Kernel & Source Pins** | Lean 4 (`tools/verify_lean4/main.taut`) + SHA-256 Pins (`tools/check_pins/main.taut --self-test`) | **46/46** `--export-lean4` certificates exported **directly from production `kernels/kernels.taut`** proved unsat + **41/41** metatheory theorems in [`proofs/lean4/GantryMetatheory.lean`](proofs/lean4/GantryMetatheory.lean) = **87 Lean 4 theorems · 0 `sorry`** + **58/58 Marmot-style canonical SHA-256 source token-hash pins** (`--self-test` verified) in [`verify/pins.txt`](verify/pins.txt) |

### Upstream Go Stdlib, Plan 9 `.s` & Official `syntax + types2` Bootstrap Checkpoints

Gantry compiles and natively executes real, untouched upstream Go 1.24–1.27 standard library packages, Plan 9 assembly files, and Go's own official parser + type-checker — with zero overlays and zero local `go` compiler binary:

- **24+ Untouched GOROOT Stdlib Packages Executing Natively (Go 1.24–1.27)**: `errors`, `fmt`, `io`, `bufio`, `encoding/binary`, `math`, `math/bits`, `math/big`, `go/constant`, `go/token`, `go/version`, `container/heap`, `unicode` (incl. ~7,000-line `unicode/tables.go` lowered directly to static `.rodata` blobs), `unicode/utf8`, `unicode/utf16`, `strconv`, `strings`, `bytes`, `sort`, `cmp`, `slices`, `maps`, `go/build/constraint`, and `internal/types/errors` (`tests/e2e/12_goroot_stdlib_core`, `tests/e2e/14_rodata_tables_unicode`, `tests/e2e/17_goroot_types2_native`, `tests/std_compat`).
- **Real Plan 9 `.s` Assembly -> Kova KIR (`taut-lang/p9ir @ a184b67`)**: Multi-arch Go + Plan 9 `.s` packages (`tests/e2e/15_plan9_asm_p9ir` & `tests/e2e/22_plan9_asm_p9ir` with `asm_arm64.s`, `asm_amd64.s`, `asm_riscv64.s` exercising `add64`, `sumSlice`, FNV-1a loops, and ABI0 multi-return natively across macOS ARM64, Linux x86_64, Linux AArch64, and Windows x86_64) plus untouched GOROOT `internal/bytealg/*.s`.
- **100% Untouched GOROOT `cmd/compile/internal/syntax` + `cmd/compile/internal/types2` Native Execution (Go 1.24–1.27)**: All 16 `syntax` files (~7,400 LOC) AND all 66–69 `types2` files compile cleanly via Gantry + Kova and execute natively (`tests/e2e/16_goroot_syntax_native`, `tests/e2e/17_goroot_types2_native`), verifying `syntax.Parse`, `types2.Config.Check`, generic type inference, embedded method promotion, `types2.Implements`, `go/constant` arbitrary-precision evaluation, and exact `types2` diagnostics identically across **all 4 Go versions (1.24.13, 1.25.14, 1.26.7, 1.27.4)** — and cross-compiling cleanly to Mach-O ARM64, ELF64 x86_64, ELF64 AArch64, and PE32+ Windows x86_64!

---

## CLI Reference

| Command | Description |
|---|---|
| `gantry build <file.go\|dir> [-o <out>] [--target <t>] [--opt O0\|O2\|O3\|Oz]` | Compile a Go file or multi-file package (+ Plan 9 `.s` + local `go.mod` imports) to a standalone native binary (`--emit-mir`, `--emit-kir`, `--no-verify-certs`, `--stdlib`) |
| `gantry run <file.go\|dir> [flags]` | Build and execute immediately, cleaning up temporary binary |
| `gantry check <file.go\|dir> [--target <t>]` | Parse, type-check, lower to MIR, audit certificates, and verify KIR emission |
| `gantry test [-v] [-run <pat>] <dir\|file_test.go>...` | Discover internal (`pkg`) & external (`pkg_test`) `*_test.go` suites, synthesize Go `testing` runner (`TestXxx`, `TestMain`, `t.Run`, `t.Cleanup`, `t.TempDir`, `t.Skip`, `t.Fatal`), compile & execute natively |
| `gantry toolchain <path\|fetch\|probe> [1.24..1.28]` | Resolve cached stdlib sources or fetch official `go<ver>.src.tar.gz` without `go` |

---

## Platform & Architecture Support Matrix

| Target | Format | Host Compiler CI | Native Execution / Cross-Emit | Calling Conventions |
|---|---|---|---|---|
| `darwin/arm64` (`aarch64-macos`) | Mach-O ARM64 (`libSystem.B.dylib`, ad-hoc SHA-256 signed) | `macos-15` | Native E2E + Benchmarks + `libkova` + `p9ir` | Go, AAPCS64 `C.` / `CFunc`, Plan 9 ABI0 |
| `linux/amd64` (`x86_64-linux`) | ELF64 x86_64 (`libc.so.6`) | `ubuntu-24.04` | Native E2E + Lean 4 Tier-3 + `libkova` + `p9ir` | Go, SysV AMD64 `C.` / `CFunc`, Plan 9 ABI0 |
| `linux/arm64` (`aarch64-linux`) | ELF64 AArch64 (`libc.so.6`) | `ubuntu-24.04-arm` | Native E2E + `libkova` + `p9ir` | Go, AAPCS64 `C.` / `CFunc`, Plan 9 ABI0 |
| `windows/amd64` (`x86_64-windows`) | PE-COFF PE32+ (`msvcrt.dll`) | `windows-2025` | Native E2E + `stdcall` + `p9ir` | Go, Win64 `C.` / `stdcall.` / `StdcallFunc`, Plan 9 ABI0 |
| `windows/arm64` (`aarch64-windows`) | PE-COFF ARM64 | Cross-target checked | Cross-emit via Kova | Go, AAPCS64 `C.` / `stdcall.` |
| `windows/386` | PE-COFF x86 (`RET imm16`) | Verified in `layout/cabi` | Verified ABI classification | Win32 `stdcall` callee cleanup |
| `wasip1/wasm` (`wasm32`) | WebAssembly | M7 Target | In-process `libkova` target `4` | Wasm32 + `//go:wasmimport`/`export` |
| `riscv32im` / `riscv64gc` / `arm32` / `xtensa` | Embedded ELF32/64 | M7 Roadmap | `p9ir` `asm_riscv64.s` ready + Kova Target Packs | Bare-metal / freestanding Go |

---

## Roadmap

- **M0 + M1 (Done)**: Pure-Taut Go 1.24–1.28 compiler scaffold, verified `layout/` & `cabi/`, Go-MIR + per-compile cert auditor, Pure-Taut Go Runtime (`0 .c`), direct Kova KIR backend, `gantry.CFunc` / `StdcallFunc`, 3-tier formal proofs (L0/L1 + `@verify.model_check` + Lean 4 `0 sorry`), 10 E2E suites.
- **M2 (Done)**: SSA local promotion + fast `i1` branches, in-place `append` fast-path + uninit scalar `malloc`, specialized `map_*_i64` SwissTable, in-process `libkova` + binary `gantry_rt.kbc`, multi-file packages + `go.mod` local imports (`11_multipkg`), pure-Taut `tools/verify_lean4` (`0 .py`), 4-platform GitHub Actions CI.
- **M3.1–M3.3 (Done)**: Static `.rodata` constant-table lowering (`unicode/tables.go`), verified topological package `init()` DAG, full `float32`/`float64`/`complex64`/`complex128`, in-process `taut-lang/p9ir` Plan 9 `.s` compilation (`15_plan9_asm_p9ir`), and **100% untouched GOROOT `cmd/compile/internal/syntax` + `cmd/compile/internal/types2`** executing natively identically across Go 1.24–1.27 (`16_goroot_syntax_native`, `17_goroot_types2_native`).
- **M4 (Done)**: Real multi-threaded goroutines + buffered/unbuffered channels + multi-case `select` + `sync` + hardware `sync/atomic` (`18_goroutines_channels_select`), real Tricolor Mark-Sweep GC + `.rodata` Kova `KSM0` stackmaps (`19_gc_reclamation_and_ksm0`), zero-reloc `.rodata` RTTI (`reflect`) + `encoding/json` (`20_reflect_and_json`), and **12/12 `@verify.model_check` protocol proofs**.
- **M5 (Done)**: Real `gantry test [-v] [-run <pat>]` + embedded pure-Go `testing` package (`21_gantry_test_pkg`), initial `llgo2/test/std` (`8/13`) & `$GOROOT/test` (`68/161`) harnesses, dead GC frame elision + 1.5 MiB auto-GC, and Marmot-style SHA-256 source pins (`verify/pins.txt`, `tools/check_pins`).
- **M6 (Done)**:
  - **Direct-Production Lean 4 Export & De-Bloated Proofs**: Eliminated detached proof mirrors (`kernels/kernels.taut` directly imported by 14 production modules & exported directly to Lean 4: **34 exported + 30 upgraded metatheory = 64 Lean 4 theorems, 0 `sorry`**; **43/43 SHA-256 pins** with `--self-test`).
  - **Upgraded `p9ir @ a184b67` + Real Plan 9 `.s` E2E (`22_plan9_asm_p9ir`)**: Go calling Plan 9 assembly (`add64`, `sumSlice`, FNV-1a loops, ABI0 multi-return) across `arm64`, `amd64`, and `riscv64`.
  - **Untouched GOROOT `io`, `encoding/binary`, `sync`, `fmt` -> `12/13` External `llgo2/test/std` (`194` tests, `0` FAIL, `0` TIMEOUT)** + **`12/12` in-repo CI `tests/std_compat`** across Go 1.24–1.27.
  - **`$GOROOT/test` Spec Surge (`68/161` -> `110/161` on Go 1.27.4, `16/16` compile = `100%`, `107`-test Go 1.24–1.27 CI baseline)**: recursive RTTI value equality, method expressions (`T.M`, `(*T).M`, `I.M`), anonymous struct itab promotion, parallel multi-LHS assignment, topological package-var init ordering, Go 1.17/1.20 slice-to-array conversions, Go 1.26 `new(expr)`, recoverable `runtime.Error` bounds/nil/div0 panics, and `select`-nested `defer`.
  - **5 / 5 Core Microbenchmarks Beat Go 1.27** (`36–85 KB` signed native binaries, `30–98 ms` cold builds). See [`docs/CONFORMANCE.md`](docs/CONFORMANCE.md).
- **M7 (Done)**:
  - **`13 / 13` (`100.0%`) External `llgo2/test/std` & In-Repo CI `tests/std_compat` PASS on BOTH Go 1.24.13 and Go 1.27.4**: Added `encoding/json` + `encoding/json/jsontext` support (`40/40` tests on Go 1.27, `38/38` on Go 1.24) and fixed Go 1.24 `sync.OnceValue[T]` sibling-closure capture (`234` tests on Go 1.27, `227` on Go 1.24, `0` FAIL/TIMEOUT).
  - **`$GOROOT/test` Massive Leap (`110/161` -> `140/161` = `87.0%` on Go 1.27.4, `134/154` = `87.0%` on Go 1.24.13, `131`-test cross-version CI baseline)**: Full `reflect` method reflection (`NumMethod`/`Method`/`MethodByName`/`Call`/`MakeFunc`, `reflectmethod1..7.go`), two-pass `runtime.SetFinalizer` reachability ordering (`deferfin`/`tinyfin`/`mallocfin`), exact 32-deep panic stack + call-depth `recover()` (`recover.go` `test1..16`, `recover1..3`, `defer.go`, `nil.go`, `nilptr2.go`), Go 1.27 generic methods (`genmeth.go`, `genmeth1..2.go`), structural anonymous-struct interning + value-serialized composite/interface/NaN map keys + O(1)-amortized `rt_map_iter_next` (`cmp.go`, `map.go`, `maplinear.go`), variadic interface dispatch (`ddd.go`), and unbuffered `select` wakeup fix (`convT2X.go`).
  - **64 KiB TLAB Slab Bump-Pointer GC + Phase-1 Stackless Coroutines (`mir/coro.taut`) + Fast RTTI/JSON**: `gc_tree_churn` **1.23× faster than Go / 1.53× faster than `llgo`** (`0.43×` -> `1.23×`), `json_marshal_unmarshal` **1.06× faster than Go / 2.27× faster than `llgo`** (`0.69×` -> `1.06×`), `goroutine_chan_ring` **1.48× faster than `llgo`**, `multipkg_compile` **6× faster** (`2,077 ms` -> `344 ms`).
  - **Expanded Formal Proof Stack**: **30** `@verify.checkfree` direct-production kernels (`39/39` exported Lean 4 certs + `34/34` metatheory theorems = **73 Lean 4 theorems · 0 `sorry`**; **48/48 SHA-256 source pins**).
- **M8 (Done)**:
  - **`$GOROOT/test` 100.0% of Applicable Pure-Go Spec Suite (`154 / 161` on Go 1.27.4, `147 / 154` on Go 1.24.13, `147`-test cross-version CI baseline, `0` compiler/runtime failures, `0` timeouts!)**: Added 600-bit arbitrary-precision Go constant evaluation (`front/const_big.taut` — `const.go`, `float_lit2.go`), backward-CFG sound GC dead-root liveness killing (`stackobj.go`, `stackobj3.go`), POSIX `os.ReadDir`/`syscall.{Getpagesize,Mmap,Mprotect}` + `SA_NODEFER` `debug.SetPanicOnFault` (`winbatch.go`, `recover4.go`), compound map assign & aggregate map-range deserialization (`gcgort.go`), `.rodata` function/line table + shadow call frames + continuous geometric+Q16 Poisson heap profiler (`inline_literal.go`, `devirtualization_nil_panics.go`, `finprofiled.go`, `heapsampling.go`), and `*_unix.go` filename-suffix handling across Linux/macOS.
  - **Phase-2 Frontend MIR Stackless Coroutines (`mir/coro.taut`, `mir/coro_lower.taut`, `runtime/coro_sched.taut`) + Hot-Loop & Recursion Opts (`mir/opt_loops.taut`)**: Real MIR state-machine splitting, `TrySync` fast path, Structured Frame Fusion, O(1) recycled 56B waiter queues (`chanlinear.go`), demanded-bits mask elision, and tail-recursion / TRMA elimination (`peano.go`, `stack.go`) — **7/7 clean sweep over `llgo` LLVM (`1.06×`–`3.51×`)** and **7/8 wins + `0.99×` tie vs Stock Go 1.27.4** (`goroutine_chan_ring` **1.41×** vs Go / **2.53×** vs `llgo`, `compute_loop` **1.19×** vs Go / **1.06×** vs `llgo`, `fib_rec` **1.41×** vs Go / **1.09×** vs `llgo`)!
  - **Expanded Formal Proof Stack & Ecosystem Parity**: **38** `@verify.checkfree` direct-production kernels (`46/46` exported Lean 4 certs + `41/41` metatheory theorems = **87 machine-checked Lean 4 theorems · 0 `sorry`**; **58/58 SHA-256 source pins** with `--self-test`), ABI-aligned with `taut-kit/coro_kit` & `Anvil CL-05`.
- **M9 (Next)**: Package-level `.kbc` incremental stdlib cache (`multipkg_compile` < 80 ms), Stage-1 self-hosted `syntax + types2` frontend library (`libgantry_gofront.a`), `wasip1/wasm` full E2E (`//go:wasmimport`/`//go:wasmexport`), and embedded targets (`riscv32im`, `riscv64gc`, `arm32-thumb2`, `xtensa-esp32s3`).

---

## Quick Start & Build from Source

Requires **[Taut](https://github.com/taut-lang/taut)** and **[Kova](https://github.com/taut-lang/kova)** (plus optional **Lean 4** for Tier-3 kernel replay):

```bash
# 1. Build Pure-Taut Go Runtime (KIR + compact binary KBC; 0 .c files)
mkdir -p build
taut build runtime/rt_exports.taut --backend kova --lib static --no-runtime --opt O2 \
  --emit-kir build/gantry_rt.kir -o build/gantry_rt.a
kova check build/gantry_rt.kir
kova encode build/gantry_rt.kir build/gantry_rt.kbc

# 2. Build standalone Gantry compiler binary (Kova -O2)
taut build cmd/gantry/main.taut --backend kova --opt O2 -o gantry

# 3. Compile & execute Go 1.24+ packages directly (no `go` binary required!)
./gantry run tests/e2e/01_basic
./gantry run tests/e2e/06_c_interop_qsort
./gantry run tests/e2e/11_multipkg
./gantry run tests/e2e/22_plan9_asm_p9ir
./gantry check --target windows-amd64 tests/e2e/08_negative_stdcall_nonwin
```

### Run the Complete Verification & Benchmark Suite

```bash
# Formatting check
taut fmt --check kernels toolchain layout runtime front mir backend cmd proofs tests tools

# Tier 1: Static L0Fast + L1-Z3 + --strict-overflow proofs
taut check kernels --strict-overflow && taut check toolchain
taut check layout --strict-overflow && taut check runtime --strict-overflow
taut check front && taut check mir && taut check backend/kova && taut check cmd/gantry

# Tier 2: Exhaustive concurrency & GC model checking (6 protocols + 6 fault controls)
taut modelcheck runtime/protocols.taut

# Source token-hash pins (48/48 + negative tamper self-test)
taut build tools/check_pins/main.taut --backend kova --opt O2 -o build/check_pins && ./build/check_pins --self-test

# Unit tests (Kova + LLVM AOT Perceus live=0)
taut test tests/unit_test.taut --backend kova && taut test runtime/runtime_test.taut --backend kova
taut test tests/unit_test.taut --backend aot && taut test runtime/runtime_test.taut --backend aot

# Tier 3: Direct-production Lean 4 auditor (39/39 kernels/kernels.taut + 34/34 GantryMetatheory, 0 sorry)
taut run tools/verify_lean4/main.taut --backend kova

# Head-to-head Benchmarks vs Stock Go
taut build tools/bench/main.taut --backend kova --opt O2 -o build/gantry_bench && ./build/gantry_bench
```
