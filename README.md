# Gantry

**A formally verified, standalone Go 1.24–1.28 native compiler written in 100% Pure Taut + Kova — zero Go toolchain, zero LLVM, zero C runtime.**

[![CI](https://github.com/taut-lang/gantry/actions/workflows/ci.yml/badge.svg)](https://github.com/taut-lang/gantry/actions/workflows/ci.yml)
[![Pre-1.0](https://img.shields.io/badge/status-pre--1.0%20(v0.1.x)-f59e0b)](taut.toml)
[![Lean 4](https://img.shields.io/badge/Lean%204.36-2%2C546%20Theorems%20%C2%B7%200%20sorry-10b981)](proofs/lean4/GantryMetatheory.lean)
[![Proof Coverage](https://img.shields.io/badge/Proof%20Coverage-4%2C295%2F4%2C295%20%C2%B7%2017%2F17%20LOCKED__100-0ea5e9)](verify/proof_coverage_allowlist.txt)
[![Pure Taut + Kova](https://img.shields.io/badge/Runtime-0%20.c%20%C2%B7%200%20LLVM%20%C2%B7%200%20go%20bin-4f46e5)](https://github.com/taut-lang/taut)

Gantry compiles unmodified Go 1.24–1.28 packages and Plan 9 `.s` assembly directly into compact, self-contained native executables (Mach-O ARM64, ELF64 x86_64/AArch64, PE32+ Windows x86_64) via in-process [Kova](https://github.com/taut-lang/kova), beating Stock Go 1.27.4 across **19 / 19** core workloads and **5 / 5** macro/web workloads while proving **100.00%** of its safe compiler and runtime functions.

---

## Why Gantry?

- **Zero External Toolchain**: Compiles Go 1.24–1.28 packages, local `go.mod` modules, and 6-architecture Plan 9 `.s` assembly (via in-process [`taut-lang/p9ir`](https://github.com/taut-lang/p9ir)) straight to native binaries — **0 `go` compiler**, **0 LLVM/`clang`**, **0 external linker**, **0 `.c` runtime files**.
- **Faster & Smaller Than Stock Go**: Beats Go 1.27.4 on **19 / 19 (`100%`)** core benchmarks (`1.06×–5.00×` faster runtime, `19/19` smaller binaries starting at `33 KB`, `19/19` lower peak RSS) and **5 / 5 (`100%`)** Go `Sweet`-class & `web_frameworks` workloads (`1.06×–1.49×` faster, `5.3×–9.0×` smaller stripped binaries).
- **100% Pure-Taut Go Runtime (`0` `unsafe` Outside `runtime/rt_mem.taut`)**: Stackless coroutines + cooperative M:N deque scheduler, 64 KiB TLAB Tricolor Mark-Sweep GC with `KSM0` stackmaps & two-pass finalizers, lock-free 3-state Dekker STW C-boundary, self-relative `.rodata` RTTI (`reflect`/`encoding/json`), and zero-cgo `go vet`-clean `gantry.CFunc[F]` / `StdcallFunc[F]` (`cfunc.go`).
- **Battle-Tested Upstream Go Compatibility**: **`179 / 179` (`100.0%`)** unmodified `tests/std` packages (`70 / 70` CI `tests/std_compat`), **`2,485 / 2,485` (`100.0%` applicable)** full-tree `$GOROOT/test` (`500 / 500` CI baseline), native execution of untouched GOROOT `syntax + types2`, and **`25 / 25` packages (`1,039 / 1,039` tests)** of untouched `cpunion/wasmvm`.
- **Full-Repo 100.00% Formal Certification**: **`4,295 / 4,295`** safe functions locked (`17/17 LOCKED_100`, `0 ALLOWLIST`), **`2,546`** `0-sorry` Lean 4.36.0 theorems, **`73/73`** `@verify.model_check` concurrency/STW/GC protocols, and **`421/421`** native `@verify.lean` + **`301/301`** SHA-256 token-hash pins.

---

## 30-Second Quickstart

**Prerequisites**: [Taut](https://github.com/taut-lang/taut) (`>= 0.6.1`) and [Kova](https://github.com/taut-lang/kova) (`kova`, `libkova`). Optional: Lean 4 (`v4.36.0`) for Tier-3 replay.

```bash
# 1. Build the Pure-Taut Go Runtime (KIR + compact binary KBC; 0 .c files)
mkdir -p build
taut build runtime/rt_exports.taut --backend kova --lib static --no-runtime --opt O2 \
  --emit-kir build/gantry_rt.kir -o build/gantry_rt.a
kova check build/gantry_rt.kir && kova encode build/gantry_rt.kir build/gantry_rt.kbc

# 2. Build the standalone Gantry compiler binary
taut build cmd/gantry/main.taut --backend kova --opt O2 -o gantry

# 3. Compile & execute Go 1.24+ packages directly (no `go` binary required)
./gantry run tests/e2e/01_basic
./gantry run tests/e2e/06_c_interop_qsort      # zero-cgo C.qsort callback + C.snprintf
./gantry run tests/e2e/22_plan9_asm_p9ir       # in-process Plan 9 .s -> Kova KIR
./gantry test -v tests/e2e/21_gantry_test_pkg  # native Go `testing` runner

# 4. Run core verification & unit tests (live=0 zero Perceus leaks)
taut test tests/unit_test.taut --backend kova
taut test runtime/runtime_test.taut --backend kova
taut modelcheck runtime/protocols.taut
taut run tools/verify_lean4/main.taut --backend kova
```

### Core CLI Commands

| Command | Purpose |
|---|---|
| `gantry build <file.go\|dir> [-o <out>] [--target <t>] [--opt O0\|O2\|O3\|Oz] [-j <N>]` | Compile Go + Plan 9 `.s` + local `go.mod` imports to a standalone native executable |
| `gantry run <file.go\|dir>` | Compile and execute immediately |
| `gantry check <file.go\|dir> [--target <t>]` | Parse, type-check, lower to MIR, audit per-compile certificates, and check KIR |
| `gantry test [-v] [-run <pat>] <dir\|file_test.go>...` | Discover `*_test.go` suites and execute natively with embedded `testing` |
| `gantry toolchain <path\|fetch\|probe> [1.24..1.28]` | Resolve or fetch official Go stdlib sources without installing `go` |

### Zero-cgo C Interop (`go vet` Clean, `5.00×` Faster Than `cgo`)

`gantry.CFunc[F]` (`*[0]F` in [`cfunc.go`](cfunc.go)) passes `gopls` & `go vet` cleanly, synthesizes C-ABI trampolines automatically, rejects capturing closures at compile time (`E_CFUNC_CLOSURE`), and lowers calls directly to native `call_indirect`:

```go
type CmpFn = gantry.CFunc[func(a, b unsafe.Pointer) int32]

//go:linkname cQsort C.qsort
func cQsort(base unsafe.Pointer, nmemb, size uintptr, cmp CmpFn)

func myCmp(a, b unsafe.Pointer) int32 {
    va, vb := *(*int32)(a), *(*int32)(b)
    if va < vb { return -1 } else if va > vb { return 1 }
    return 0
}

// cb := gantry.Func(myCmp); cQsort(unsafe.Pointer(&arr[0]), uintptr(len(arr)), 4, cb)
```

### Target Platforms

| Target | Object Format | CI Runner | Calling Conventions |
|---|---|---|---|
| `darwin/arm64` | Mach-O ARM64 (ad-hoc signed) | `macos-15` | Go, AAPCS64 `C.` / `CFunc`, Plan 9 ABI0 |
| `linux/amd64` · `linux/arm64` | ELF64 (`libc.so.6`) | `ubuntu-24.04` / `-arm` | Go, SysV / AAPCS64 `C.` / `CFunc`, Plan 9 ABI0 |
| `windows/amd64` | PE-COFF PE32+ (`msvcrt.dll`) | `windows-2025` | Go, Win64 `C.` / `stdcall.` / `StdcallFunc`, Plan 9 ABI0 |

---

## Verified Performance & Footprint Scorecard

Measured on **Apple M4 Max (`darwin/arm64`)** via pure-Taut `tools/bench_suite/main.taut` against **Stock Go 1.27.4** (`--opt O3`, 5–7 interleaved runs, `/usr/bin/time -l`, **100% bit-exact checksum parity** across every workload). Full 19-workload, 6-compiler (`Go` / `LLGo` / `LLGo2` / `TinyGo` / `Marmot`), and leaderboard tables live in **[`docs/BENCHMARKS.md`](docs/BENCHMARKS.md)**.

| Workload | Category | Gantry (`-O3`) | Go 1.27.4 | Speedup | Stripped Binary (Gantry vs Go) | Peak RSS (Gantry vs Go) |
|---|---|---:|---:|---:|---:|---:|
| `fib_rec` | Compute | **44.85 ms** | 95.50 ms | **2.13×** | **33.2 KB** vs 1,167 KB | **1.8 MiB** vs 4.0 MiB |
| `sha256_pure_go` | Crypto | **42.22 ms** | 68.89 ms | **1.63×** | **69.6 KB** vs 1,167 KB | **2.0 MiB** vs 4.0 MiB |
| `c_callback_qsort` | C Interop | **12.34 ms** | 61.72 ms | **5.00×** | **70.6 KB** vs 1,202 KB | **2.3 MiB** vs 4.5 MiB |
| `defer_recover` | Control Flow | **3.11 ms** | 5.08 ms | **1.64×** | **34.6 KB** vs 1,167 KB | **1.9 MiB** vs 4.0 MiB |
| `fanout_fanin` | Concurrency | **4.02 ms** | 15.55 ms | **3.87×** | **87.5 KB** vs 1,167 KB | **3.1 MiB** vs 4.5 MiB |
| `chan_pingpong_buf` | Concurrency | **5.35 ms** | 12.14 ms | **2.27×** | **87.4 KB** vs 1,167 KB | **2.0 MiB** vs 4.0 MiB |
| `wasmvm_exec` | Real App | **322.25 ms** | 399.46 ms | **1.24×** | **3,106 KB** vs 4,484 KB | **3.9 MiB** vs 6.0 MiB |
| `related_post_gen` (5k) | Leaderboard | **27.10 ms** | 28.39 ms | **1.05×** | **668.4 KB** vs 3,582 KB | **13.6 MiB** vs 20.8 MiB |
| `web_frameworks` | HTTP/1.1 | **50.51 ms** | 53.63 ms | **1.06×** | **835.1 KB** vs 4,411 KB | **8.5 MiB** vs 11.1 MiB |
| `sweet_gopher_lua` | Macro (`Sweet`) | **15.55 ms** | 23.15 ms | **1.49×** | **272.1 KB** vs 2,293 KB | **4.2 MiB** vs 9.4 MiB |
| `sweet_fauxgl_raster` | Macro (`Sweet`) | **15.04 ms** | 18.77 ms | **1.25×** | **255.5 KB** vs 2,276 KB | **3.5 MiB** vs 5.7 MiB |
| `inc_multipkg` (Cold) | Build Speed | **162.6 ms** | 1,397.7 ms | **8.60×** | **74.8 KB** vs 1,789 KB | **14.7 MiB** vs 274.8 MiB |

> **Honest Pre-1.0 Gaps**: Gantry is pre-1.0 (`v0.1.x`). Large multi-package cold builds (e.g., `wasmvm_exec`: `16.1 s` vs Go `0.56 s`) await a package-level `.kbc` incremental stdlib cache; sequential `HttpArena` `net/http` throughput (`4,915 req/s` vs Go `8,015 req/s`) still trails Stock Go; and `wasip1/wasm` plus embedded targets (`riscv32im`/`riscv64gc`/`arm32`/`xtensa`) remain on the roadmap. See [`docs/CONFORMANCE.md`](docs/CONFORMANCE.md) and [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) for transparent manifests.

---

## Formal Verification Architecture

Gantry enforces three independent, non-conflated verification tiers (`D-53`) directly over live production code — zero detached proof copies:

```mermaid
flowchart LR
    SRC["Go 1.24-1.28 + Plan 9 .s"] --> FRONT["front/ (SWAR64 Lexer + Types + p9ir)"]
    FRONT --> MIR["mir/ (Go-MIR + MaySuspend IPA + Certs)"]
    MIR --> KOVA["backend/kova/ (In-Process libkova + ThinLTO)"]
    RT["runtime/ (Pure-Taut GC + M:N Coros + RTTI)"] --> KOVA
    KOVA --> BIN["Native Binary (Mach-O / ELF64 / PE32+)"]

    KERN["kernels/ (Zero-Dep Production Kernels)"] --> FRONT
    KERN --> MIR
    KERN --> RT

    T1["Tier 1: Taut L0/L1-Z3 (4,295/4,295 = 100.00% Safe)"] -.-> MIR
    T2["Tier 2: ModelCheck (73/73 Concurrency & STW Models)"] -.-> RT
    T3["Tier 3: Lean 4.36.0 (2,546 Theorems, 0 sorry)"] -.-> KERN
    PINS["Source Pins (421 @verify.lean + 301 SHA-256)"] -.-> T3
```

| Verification Layer (`D-53`) | Engine / Gate | Verified Coverage | Audit Standard |
|---|---|---|---|
| **Tier 1 · Static Proof Coverage** | `taut check` + `tools/check_proof_coverage` | **`4,295 / 4,295` (`100.00%`)** safe functions · **`17 / 17 LOCKED_100`** · **`0 ALLOWLIST`** | Unified `D-08` overflow/cast checks, `0` `unsafe` outside `runtime/rt_mem.taut`, `0` `W0466` |
| **Tier 2 · Protocol Model Checking** | `taut modelcheck runtime/*_protocols.taut` | **`73 / 73` PASS** (safety proofs + fault-injected negative controls) | Exhaustive BFS/DPOR over Channels, M:N Runq, Tricolor GC, `Mutex3State`, `RwMutex`, `Pool`, `Once`/`WaitGroup`, & Dekker STW C-Boundary |
| **Tier 3 · Direct-Production Lean 4** | `tools/verify_lean4` (`Lean v4.36.0` + `lake build`) | **`2,546` audited theorems · `0 sorry`** (`86` direct-exported + `2,460` metatheory across 15 Lean modules) | Standard axioms `[propext, Classical.choice, Quot.sound]` only; `0` drift on all 3 `Taut*SpecDefs.lean` |
| **Source-to-Proof Pinning & KIR** | `taut verify-proofs` + `tools/check_pins --self-test` | **`421 / 421`** native `@verify.lean` pins + **`301 / 301`** SHA-256 canonical-token pins | Fail-closed on 1-token drift; A-09 5-color lock-CFG & `0` heap allocs in `gantry_rt.kir` |
| **Conformance & Unit Suites** | `gantry test` + `taut test` (Kova + LLVM AOT) | **`179/179`** `tests/std`, **`2,485/2,485`** applicable `$GOROOT/test`, **`1,039/1,039`** `wasmvm`, **`100/100`** unit/runtime (`live=0`) | Cross-OS CI on `macos-15`, `ubuntu-24.04`, `ubuntu-24.04-arm`, `windows-2025` |

---

## Documentation & Ecosystem

### Project Docs
- **[Architecture & Formal Design](docs/DESIGN.md)** — Compiler pipeline, Go-MIR, runtime memory model, and 20-item verification taxonomy.
- **[Benchmarks & Leaderboard Results](docs/BENCHMARKS.md)** — Full 19-workload, 6-compiler, `Sweet`-class, `related_post_gen`, and `HttpArena` measurements.
- **[Conformance & `$GOROOT/test` Report](docs/CONFORMANCE.md)** — Full `tests/std`, `$GOROOT/test`, and `cpunion/wasmvm` manifests and reproduction commands.
- **[A-11 v2 TargetCaps & Intrinsics Readiness](docs/A11_V2_READINESS.md)** — Hardware FP/bitmanip intrinsics and `.kbc` v2 `FACT` emission.
- **[Zero-cgo C Interop Types (`cfunc.go`)](cfunc.go)** — Standard-Go `gantry.CFunc[F]` and `StdcallFunc[F]` definitions.

### Taut Ecosystem
- **[`taut-lang/taut`](https://github.com/taut-lang/taut)** — Pure-Taut formally verified systems language & self-hosting compiler.
- **[`taut-lang/kova`](https://github.com/taut-lang/kova)** — Zero-LLVM verified native codegen backend & `libkova` JIT/AOT engine.
- **[`taut-lang/p9ir`](https://github.com/taut-lang/p9ir)** — In-process 6-architecture Plan 9 `.s` assembly to Kova KIR compiler.
- **[`taut-lang/taut-kit`](https://github.com/taut-lang/taut-kit)** — Shared zero-dep Pure-Taut compiler, coroutine, and verification foundation libraries.
- **[Live Taut Arena Dashboard](https://taut-lang.github.io/taut-arena/)** · **[Live Taut Leaderboards](https://taut-lang.github.io/taut-leaderboards/)** — Continuous cross-ecosystem verification and performance tracking.

---

## Contributing & License

Contributions are welcome — open an issue or PR following the verification gates in `.github/workflows/ci.yml` (`taut fmt --check`, `check_proof_coverage`, `check_pins`, `verify_lean4`, and `live=0` unit tests).
All commits must preserve `17/17 LOCKED_100` (`0 ALLOWLIST`) and `0 sorry` Lean 4 proof invariants.
See the [`taut-lang`](https://github.com/taut-lang) organization and repository metadata for licensing details.
