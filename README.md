# Plumb

[![Plumb CI](https://github.com/taut-lang/plumb/actions/workflows/ci.yml/badge.svg)](https://github.com/taut-lang/plumb/actions/workflows/ci.yml)
[![Go 1.24–1.28](https://img.shields.io/badge/Go-1.24--1.28-00ADD8?logo=go&logoColor=white)](docs/DESIGN.md)
[![Built with Taut + Kova](https://img.shields.io/badge/Built%20with-Taut%20%2B%20Kova-4F46E5)](https://github.com/taut-lang/taut)
[![Lean 4 Proofs](https://img.shields.io/badge/Lean%204-60%20Theorems%20%C2%B7%200%20sorry-10B981)](proofs/lean4/PlumbMetatheory.lean)
[![Zero C / Zero LLVM](https://img.shields.io/badge/Runtime-0%20.c%20%C2%B7%200%20LLVM%20%C2%B7%200%20go%20bin-111827)](runtime/)

**Plumb** (`github.com/taut-lang/plumb`) is a formally verified, standalone **Go 1.24–1.28** native compiler written in **[Taut](https://github.com/taut-lang/taut)** and **[Kova](https://github.com/taut-lang/kova)**.

Plumb compiles standard Go 1.24–1.28 packages directly into **36 KB** standalone native executables in **~37–43 ms** — with **zero local `go` compiler dependency**, **zero LLVM / `clang` / external linker dependency**, and a **100% Pure-Taut Go Runtime (`0 .c` files, `0` multi-package overlays)**.

---

## Why Plumb?

| Capability | **Plumb** | Stock `go` (1.27) | `marmot` | `llgo2` | `tinygo` |
|---|---|---|---|---|---|
| **Compiler Implementation** | Pure Taut + Kova + `p9ir` M2.3 (~5.1 MB native, incl. 6-arch Plan 9 `.s` + SVE/AVX-512/x87/Wasm-SIMD) | Go (~200+ MB toolchain) | Go | Go + LLVM | Go + LLVM |
| **External Toolchain Required** | **None** (0 `go`, 0 LLVM, 0 `cc`/`ld`) | Go toolchain (+ `cc` for cgo) | Go + C/LLVM | Go + LLVM + `clang` | Go + LLVM + `lld` |
| **Go Version Target** | **Go 1.24–1.28** (clean cut, no `< 1.24`) | Go 1.27 | Go subset | Go + `//llgo:*` ext | Go subset |
| **Runtime Implementation** | **100% Pure Taut** (`0 .c` files, Tricolor GC + Goroutines/Chan/Select + Reflect/JSON) | Go + Plan 9 asm | Go + C | Go + C overlays | Go + C |
| **Native Binary Size (Hello / Bench)** | **36.4 KB** (signed Mach-O / ELF / PE) | 1,789 KB raw / 1,167 KB `-s -w` | ~50–200 KB | ~1+ MB | ~20–200 KB |
| **C / `stdcall` Interop** | Zero-cgo `plumb.CFunc[F]` / `StdcallFunc[F]` (**4.88× faster** than cgo, `go vet` clean) | `cgo` (~19× slower build, ~5× slower callbacks) | C FFI | `//llgo:link` + `cdecl` | `cgo` |
| **Formal Verification Stack** | **3-Tier**: Taut L0/L1 (`--strict-overflow`), `@verify.model_check`, per-compile cert auditor, **Lean 4 (0 `sorry`)** | None | Lean 4 + model tests (20 targets) | None | None |

---

## Highlights

- **Zero-Toolchain Native Compilation**: Lowers Go 1.24–1.28 multi-file packages and local `go.mod` subpackages directly to flat-arena Go-MIR -> verified Kova KIR -> native Mach-O ARM64 / ELF64 / PE-COFF executables using in-process `libkova` (`dlopen`, ABI >= 700) + Kova ThinLTO against compact binary `plumb_rt.kbc`.
- **100% Standard-Go Native C & Windows `stdcall` Interop (`cfunc.go`)**:
  - `plumb.CFunc[F]` and `plumb.StdcallFunc[F]` are defined as `*[0]F` — **100% legal standard Go** passing `gopls` and `go vet` with **0 errors and 0 warnings**, native `nil` comparisons (`cb == nil`), C `NULL` callbacks, and exact **1-word `PointerSize`** layout (`PtrBytes = 0`, no GC scan inside Plumb).
  - `plumb.Func(fn)` / `plumb.Stdcall(fn)` infer `F` automatically, statically reject capturing closures (`E_CFUNC_CLOSURE`), synthesize C-ABI callback trampolines for top-level Go functions, and take direct native addresses for `//go:linkname ... C.*` / `stdcall.*` externs.
  - `plumb.Fn(cb)(args...)` / `plumb.StdcallFn(cb)(args...)` lower directly to zero-overhead native `OP_CALL_INDIRECT`.
  - C variadics (`//go:linkname cSnprintf C.snprintf`) apply ISO C11 default argument promotions with **zero Go `[]any` slice allocation**.
- **Pure-Taut Go Runtime (`0 .c` files)**:
  - **Concurrent Goroutines, Channels, `select`, `sync` & Hardware `sync/atomic`**: Real multi-threaded `go` execution across macOS ARM64, Linux x86_64/AArch64, and Windows x86_64 (`pthread` / `_beginthreadex`), buffered & unbuffered synchronous rendezvous `chan T`, fair multi-case `select` with epoch wakeup (zero lost wakeups), `sync.{Mutex,RWMutex,WaitGroup,Once}`, `time.{Now,Since,Sleep}`, and hardware `atomic_*.seq_cst` `sync/atomic.{Int32,Int64,Uint32,Uint64,Bool}`.
  - **Tricolor Mark-Sweep GC & Kova `KSM0` StackMaps**: Exact 32-byte GC headers (`pack_bits[UInt32]`), O(1) live-set membership, 9 power-of-2 size-class free lists, global & doubly-linked shadow-stack root frames (with lexical scope clearing and zero overhead on pure scalar/leaf functions), static `.rodata` Kova `KSM0` v1 stackmap emission (`@__plumb_ksm0_table`), `runtime.GC()`, and `runtime.ReadMemStats(&ms)`.
  - **Self-Relative `.rodata` RTTI (`reflect`) & `encoding/json`**: Zero-relocation position-independent `.rodata` RTTI blob (`@__plumb_rtti_table`) powering `reflect.{TypeOf,ValueOf,Type,Value,StructField,StructTag,Kind}` and full RTTI-driven `encoding/json.{Marshal,Unmarshal}` (structs with `json:"name,omitempty"` & `json:"-"` tags, embedded struct promotion, sorted-key maps, slices, pointers, floats, escapes, case-insensitive matching, and error diagnostics).
  - **Core Data Structures & OS Bridges**: Strings, verified `SliceGrow`, verified SwissTable SWAR `MapMatch`, IEEE-754 `float32`/`float64`/`complex64`/`complex128`, RFC 3629 UTF-8 codec, interface `itab` dispatch, OpenDefer + loop defer + SJLJ `panic`/`recover`, cross-OS `os.*`, `path/filepath.*`, `fmt.*`, and fail-closed defensive 512 MiB allocation guards.
- **In-Process Plan 9 `.s` -> Kova KIR (`taut-lang/p9ir` M2.3)**: Compiles Go packages containing real Plan 9 assembly files (`*_arm64.s`, `*_amd64.s`, `*_riscv64.s`, etc.) in-process via [`taut-lang/p9ir`](https://github.com/taut-lang/p9ir) (`100.0%` Go 1.24–1.27 stdlib `.s` coverage across 6 arches, incl. SVE/AVX-512/x87/Wasm-SIMD128 + raw `WORD`/`BYTE` decoding, both `ABI0` and `<ABIInternal>`, and untouched GOROOT `internal/bytealg/*.s`) — zero Go assembler, zero `cc`, zero LLVM!
- **Untouched GOROOT Stdlib & Official Go `syntax + types2` Native Execution (Go 1.24–1.27)**: Compiles and executes untouched upstream Go stdlib packages (`errors`, `math`, `math/bits`, `math/big`, `go/constant`, `go/token`, `go/version`, `container/heap`, `unicode`, `unicode/utf8`, `unicode/utf16`, `strconv`, `strings`, `bytes`, `sort`, `io`, `cmp`, `slices`, `maps`, `go/build/constraint`, `internal/types/errors`) and **100% of untouched GOROOT `cmd/compile/internal/syntax` + `cmd/compile/internal/types2`** natively via static `.rodata` constant-table lowering (`unicode/tables.go`) and verified topological `init()` ordering — zero overlays, zero local `go` binary!

### Example: Zero-cgo `C.qsort` Callback & Variadic `C.snprintf` (`go vet` Clean!)

```go
package main

import (
	"fmt"
	"structs"
	"unsafe"

	"github.com/taut-lang/plumb"
)

type CmpFn = plumb.CFunc[func(a, b unsafe.Pointer) int32]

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
	cb := plumb.Func(myCmp) // auto-synthesized C-ABI trampoline; capturing closures -> E_CFUNC_CLOSURE
	cQsort(unsafe.Pointer(&arr[0]), uintptr(len(arr)), unsafe.Sizeof(arr[0]), cb)
	cmp := plumb.Fn(cb)(unsafe.Pointer(&arr[0]), unsafe.Pointer(&arr[5])) // zero-overhead call_indirect

	buf := make([]byte, 32)
	n := cSnprintf(unsafe.Pointer(&buf[0]), uintptr(len(buf)), unsafe.Pointer(unsafe.StringData("min=%d cmp=%d")), arr[0], cmp)
	fmt.Println(string(buf[:int(n)])) // min=1 cmp=-1
}
```

Run directly with Plumb (zero `go`, zero `clang`, zero LLVM):

```bash
./plumb run tests/e2e/06_c_interop_qsort
# 06_C_INTEROP_QSORT_PASS 1 99 -1 123 43 n=42:99
```

---

## Benchmarks: Plumb M2 (Kova `-O2`) vs Stock Go (`go1.27.4 darwin/arm64`)

Measured on Apple Silicon (`darwin/arm64`) via our pure-Taut harness (`tools/bench/main.taut`): cold single-package compile with pre-cached runtime/stdlib on both sides; runtime = median of 5 runs with mandatory exact bit-for-bit checksum parity:

| Benchmark | Workload | Plumb M2 Build | Go 1.27 Build | Plumb Size | Go Raw / `-s -w` | Plumb M2 Run | Go 1.27 Run | Speed (`Go/Plumb`) | Checksum |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `compute_loop` | 50M LCG + bitwise mix iterations | **38.7 ms** (3.1× faster) | 121.5 ms | **36.4 KB** | 1,789 / 1,167 KB | **66.02 ms** | 68.62 ms | **1.04× faster** | `819249089211` |
| `fib_rec` | Recursive `fib(38)` (~126M calls) | **37.2 ms** (3.3× faster) | 124.2 ms | **36.4 KB** | 1,789 / 1,167 KB | **87.12 ms** | 98.30 ms | **1.13× faster** | `39088169` |
| `slice_grow` | 20 × 100K `append` (2M total) + scan | **40.3 ms** (2.8× faster) | 114.5 ms | **36.4 KB** | 1,789 / 1,167 KB | **12.44 ms** | 8.85 ms | **0.71×** *(M1: 0.48×)* | `2701312` |
| `map_ops` | 50K SwissTable insert + lookup + delete | **41.7 ms** (2.9× faster) | 120.5 ms | **36.4 KB** | 1,789 / 1,167 KB | **4.32 ms** | 5.15 ms | **1.19× faster** | `6249965000` |
| `c_callback_qsort` | 100K `int32` libc `C.qsort` (`CFunc` vs `cgo`) | **43.4 ms** (19.2× faster) | 833.2 ms | **36.4 KB** | 1,945 / 1,202 KB | **11.59 ms** | 56.50 ms | **4.88× faster** | `1461957780` |

> Plumb M2 **beats Go 1.27 on 4 of 5 runtime benchmarks** (`compute_loop`, `fib_rec`, `map_ops`, `c_callback_qsort`), builds **2.8×–19.2× faster**, and produces **36.4 KB** native binaries (**49×–53× smaller** than raw Go, **32×–33× smaller** than stripped Go).

---

## 3-Tier Formal Verification Architecture

Plumb covers the complete 20-item formal verification taxonomy pioneered by `Gaurav-Gosain/marmot` across three machine-checked tiers (details in [`docs/DESIGN.md`](docs/DESIGN.md#4-three-tier-formal-verification-matrix-marmot-20-item-coverage)):

| Tier | Engine | Scope & Verified Coverage |
|---|---|---|
| **Tier 1 · Static Contracts** | Taut L0Fast + L1-Z3 (`--strict-overflow`, `@verify.checkfree`, `@mem.no_cow`) | **`cmd/plumb`** (incl. `p9ir` M2.3): **5,224+ proofs** · **`layout`** (`--strict-overflow`): 234 L0 + 98 L1 (`TypeLayout` alignment, `CFunc` 1-word `PtrBytes=0`, multi-arch C-ABI) · **`runtime`** (`--strict-overflow`): 243 proofs (`0 .ovf`, Tricolor GC size-classes, `SliceGrow`, SwissTable SWAR `MapMatch`, RFC 3629 UTF-8, `pack_bits` headers, RTTI bounds) · **`mir`**: `@verify.checkfree` Plan 9 ABI0 slot alignment & return area |
| **Tier 2 · Model Checking & Per-Compile Certs** | Taut `@verify.model_check` (Shared-MIR BFS + Source-DPOR) + `mir/cert.taut` | **12/12 protocol checks PASS** (`ChanRingState`, `ChanWakeState`, `RunqState`, `GcStwState`, `ChanWgState`, `TricolorGcState` — 6 exhaustive safety proofs + 6 fault negative controls) + independent fail-closed per-compile verifier auditing every BCE, Escape, and OpenDefer LIFO certificate |
| **Tier 3 · Independent Proof Kernel** | Lean 4 (`tools/verify_lean4/main.taut`, pure Taut, zero Python) | **34/34** native `--export-lean4` `TautSpec.lean` certificates proved unsat + **26/26** metatheory theorems in [`proofs/lean4/PlumbMetatheory.lean`](proofs/lean4/PlumbMetatheory.lean) = **60 Lean 4 theorems · 0 `sorry`** (axioms strictly `[propext, Classical.choice, Quot.sound]`) |

### Upstream Go Stdlib, Plan 9 `.s` & Official `syntax + types2` Bootstrap Checkpoints

Plumb compiles and natively executes real, untouched upstream Go 1.24–1.27 standard library packages, Plan 9 assembly files, and Go's own official parser + type-checker — with zero overlays and zero local `go` compiler binary:

- **20+ Untouched GOROOT Stdlib Packages Executing Natively (Go 1.24–1.27)**: `errors`, `math`, `math/bits`, `math/big`, `go/constant`, `go/token`, `go/version`, `container/heap`, `unicode` (incl. ~7,000-line `unicode/tables.go` lowered directly to static `.rodata` blobs), `unicode/utf8`, `unicode/utf16`, `strconv`, `strings`, `bytes`, `sort`, `io`, `cmp`, `slices`, `maps`, `go/build/constraint`, and `internal/types/errors` (`tests/e2e/12_goroot_stdlib_core`, `tests/e2e/14_rodata_tables_unicode`, `tests/e2e/17_goroot_types2_native`).
- **Real Plan 9 `.s` Assembly -> Kova KIR (`taut-lang/p9ir`)**: User packages with `asm_arm64.s` + `asm_amd64.s` (`tests/e2e/15_plan9_asm_p9ir`, passing natively across macOS ARM64, Linux x86_64, Linux AArch64, and Windows x86_64) AND untouched GOROOT `internal/bytealg/{indexbyte,count,index}_arm64.s` / `indexbyte_amd64.s` (`PLUMB_STDLIB_ASM=1`).
- **100% Untouched GOROOT `cmd/compile/internal/syntax` + `cmd/compile/internal/types2` Native Execution (Go 1.24–1.27)**: All 16 `syntax` files (~7,400 LOC) AND all 66–69 `types2` files (~2,746–2,873 MIR fns, ~14,104–14,956 audited certs, ~910 MiB peak RSS, ~1.45 s compile+link) compile cleanly via Plumb + Kova and execute natively (`tests/e2e/16_goroot_syntax_native`, `tests/e2e/17_goroot_types2_native`), verifying `syntax.Parse`, `types2.Config.Check`, generic type inference, embedded method promotion, `types2.Implements`, `go/constant` arbitrary-precision evaluation, and exact `types2` diagnostics identically across **all 4 Go versions (1.24.13, 1.25.14, 1.26.7, 1.27.4)** — and cross-compiling cleanly to Mach-O ARM64, ELF64 x86_64, ELF64 AArch64, and PE32+ Windows x86_64!

---

## CLI Reference

| Command | Description |
|---|---|
| `plumb build <file.go\|dir> [-o <out>] [--target <t>] [--opt O0\|O2\|O3\|Oz]` | Compile a Go file or multi-file package (+ local `go.mod` imports) to a standalone native binary (`--emit-mir`, `--emit-kir`, `--no-verify-certs`, `--stdlib`) |
| `plumb run <file.go\|dir> [flags]` | Build and execute immediately, cleaning up temporary binary |
| `plumb check <file.go\|dir> [--target <t>]` | Parse, type-check, lower to MIR, audit certificates, and verify KIR emission |
| `plumb test <file.go\|dir>...` | Compile and run multiple Go targets |
| `plumb toolchain <path\|fetch\|probe> [1.24..1.28]` | Resolve cached stdlib sources or fetch official `go<ver>.src.tar.gz` without `go` |

---

## Platform & Architecture Support Matrix

| Target | Format | Host Compiler CI | Native Execution / Cross-Emit | Calling Conventions |
|---|---|---|---|---|
| `darwin/arm64` (`aarch64-macos`) | Mach-O ARM64 (`libSystem.B.dylib`, ad-hoc SHA-256 signed) | `macos-15` | Native E2E + Benchmarks + `libkova` | Go, AAPCS64 `C.` / `CFunc` |
| `linux/amd64` (`x86_64-linux`) | ELF64 x86_64 (`libc.so.6`) | `ubuntu-24.04` | Native E2E + Lean 4 Tier-3 + `libkova` | Go, SysV AMD64 `C.` / `CFunc` |
| `linux/arm64` (`aarch64-linux`) | ELF64 AArch64 (`libc.so.6`) | `ubuntu-24.04-arm` | Native E2E + `libkova` | Go, AAPCS64 `C.` / `CFunc` |
| `windows/amd64` (`x86_64-windows`) | PE-COFF PE32+ (`msvcrt.dll`) | `windows-2025` | Native E2E + `stdcall` check | Go, Win64 `C.` / `stdcall.` / `StdcallFunc` |
| `windows/arm64` (`aarch64-windows`) | PE-COFF ARM64 | Cross-target checked | Cross-emit via Kova | Go, AAPCS64 `C.` / `stdcall.` |
| `windows/386` | PE-COFF x86 (`RET imm16`) | Verified in `layout/cabi` | Verified ABI classification | Win32 `stdcall` callee cleanup |
| `wasip1/wasm` (`wasm32`) | WebAssembly | M4 Target | In-process `libkova` target `4` | Wasm32 + `//go:wasmimport`/`export` |
| `riscv32im` / `riscv64gc` / `arm32` / `xtensa` | Embedded ELF32/64 | M4 Roadmap | Planned via Kova Target Packs | Bare-metal / freestanding Go |

---

## Roadmap

- **M0 + M1 (Done)**: Pure-Taut Go 1.24–1.28 compiler scaffold, verified `layout/` & `cabi/`, Go-MIR + per-compile cert auditor, Pure-Taut Go Runtime (`0 .c`), direct Kova KIR backend, `plumb.CFunc` / `StdcallFunc`, 3-tier formal proofs (L0/L1 + `@verify.model_check` + Lean 4 `0 sorry`), 10 E2E suites.
- **M2 (Done)**: SSA local promotion + fast `i1` branches, in-place `append` fast-path + uninit scalar `malloc`, specialized `map_*_i64` SwissTable (**beating Go 1.27 on 4/5 benchmarks**), in-process `libkova` + binary `plumb_rt.kbc` (**37–43 ms cold builds**), multi-file packages + `go.mod` local imports (`11_multipkg`), pure-Taut `tools/verify_lean4` (`0 .py`), 4-platform GitHub Actions CI.
- **M3.1 (Done)**: Static `.rodata` constant-table lowering (`unicode/tables.go`), verified topological package `init()` DAG + intra-package `var` dependency sort, full Go 1.23+ `range`-over-func, struct embedding promotion, generic type inference, RFC 3629 UTF-8 runtime, Go hex-float literals, and 13 untouched GOROOT stdlib packages executing natively across Go 1.24–1.27 (`12_goroot_stdlib_core`, `13_generics_embed_rangefunc`, `14_rodata_tables_unicode`).
- **M3.2 (Done)**: In-process Plan 9 `.s` -> Kova KIR compilation via `taut-lang/p9ir` (`15_plan9_asm_p9ir` on all 4 platforms + untouched GOROOT `internal/bytealg/*.s`), typed `const` preservation + type-alias method dispatch + Go `goto`/labels + pure-Taut `os.Open`/`path/filepath`/`fmt.Sprintf`, and **100% untouched GOROOT `cmd/compile/internal/syntax` running natively across Go 1.24–1.27** (`16_goroot_syntax_native`), plus **42 Lean 4 theorems (0 `sorry`)**.
- **M3.3 (Done)**: Complete IEEE-754 `float32`/`float64`/`complex64`/`complex128` MIR & KIR lowering, untouched GOROOT `math` + `math/big` + `go/constant` + `go/token` + `go/version` + `container/heap` + `internal/types/errors`, Go dot-imports, Go type-alias tag identity, interface-target type switches, aggregate-key SwissTable maps, per-function escape analysis, pure-Taut `os.Stdout`/`Stderr`/`Getenv` + `internal/buildcfg` bridge, **100% untouched GOROOT `cmd/compile/internal/types2` executing natively identically across Go 1.24–1.27** (`17_goroot_types2_native`), and **48 Lean 4 theorems (0 `sorry`)**.
- **M4 (Done)**: Upgraded `p9ir` to M2.3 (SVE/AVX-512/x87/Wasm-SIMD128 + `WORD`/`BYTE`), real multi-threaded goroutines + buffered/unbuffered channels + multi-case `select` + `sync.{Mutex,RWMutex,WaitGroup,Once}` + hardware `sync/atomic` + `time` (`18_goroutines_channels_select`), real Tricolor Mark-Sweep GC + shadow-stack root tracking + `.rodata` Kova `KSM0` stackmap metadata (`19_gc_reclamation_and_ksm0`, 63,005 objects reclaimed at 4.0 MiB peak RSS), zero-reloc self-relative `.rodata` RTTI (`reflect`) + full RTTI-driven `encoding/json` (`20_reflect_and_json`), **12/12 `@verify.model_check` protocol proofs**, and **60 Lean 4 theorems (0 `sorry`)**.
- **M5 (Next)**: Package native `syntax + types2` as Stage-1 frontend library (`libplumb_gofront.a`), `wasip1/wasm` full E2E (`//go:wasmimport`/`//go:wasmexport`), and embedded targets (`riscv32im`, `riscv64gc`, `arm32-thumb2`, `xtensa-esp32s3`).

---

## Quick Start & Build from Source

Requires **[Taut](https://github.com/taut-lang/taut)** and **[Kova](https://github.com/taut-lang/kova)** (plus optional **Lean 4** for Tier-3 kernel replay):

```bash
# 1. Build Pure-Taut Go Runtime (KIR + compact binary KBC; 0 .c files)
mkdir -p build
taut build runtime/rt_exports.taut --backend kova --lib static --no-runtime --opt O2 \
  --emit-kir build/plumb_rt.kir -o build/plumb_rt.a
kova check build/plumb_rt.kir
kova encode build/plumb_rt.kir build/plumb_rt.kbc

# 2. Build standalone Plumb compiler binary (Kova -O2: ~942 KB native executable)
taut build cmd/plumb/main.taut --backend kova --opt O2 -o plumb

# 3. Compile & execute Go 1.24+ packages directly (no `go` binary required!)
./plumb run tests/e2e/01_basic
./plumb run tests/e2e/06_c_interop_qsort
./plumb run tests/e2e/11_multipkg
./plumb check --target windows-amd64 tests/e2e/08_negative_stdcall_nonwin
```

### Run the Complete Verification & Benchmark Suite

```bash
# Formatting check
taut fmt --check toolchain layout runtime front mir backend cmd proofs tests tools

# Tier 1: Static L0Fast + L1-Z3 + --strict-overflow proofs
taut check toolchain && taut check layout --strict-overflow && taut check runtime --strict-overflow
taut check front && taut check mir && taut check backend/kova && taut check cmd/plumb

# Tier 2: Exhaustive concurrency & GC model checking (6 protocols + 6 fault controls)
taut modelcheck runtime/protocols.taut

# Unit tests (Kova + LLVM AOT Perceus live=0)
taut test tests/unit_test.taut --backend kova && taut test runtime/runtime_test.taut --backend kova
taut test tests/unit_test.taut --backend aot && taut test runtime/runtime_test.taut --backend aot

# Tier 3: Pure-Taut Lean 4 auditor (34/34 export certs + 26/26 PlumbMetatheory, 0 sorry)
taut run tools/verify_lean4/main.taut --backend kova

# Head-to-head Benchmarks vs Stock Go
taut build tools/bench/main.taut --backend kova --opt O2 -o build/plumb_bench && ./build/plumb_bench
```
