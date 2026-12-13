# Plumb Go 1.24–1.27 Conformance, Benchmark & Proof-Pin Report (M5)

This document records Plumb's **measured, reproducible, zero-fudging** compatibility against real external Go standard library test suites, the official `$GOROOT/test` compiler specification suite, post-GC head-to-head benchmarks against stock Go 1.27.4, and Marmot-style source token-hash proof pins.

All harnesses (`tools/run_std_compat`, `tools/run_goroot_spec`, `tools/bench`, `tools/check_pins`, `tools/verify_lean4`) are **100% Pure Taut** (`0 .c`, `0 .py`, `0` local `go` compiler invocations inside Plumb).

---

## 1. 13-Core Go Stdlib Gate Scoreboard (`llgo2/test/std` & `tests/std_compat`)

Measured natively via `./plumb test` (embedded pure-Go `testing` package + untouched GOROOT stdlib sources, per-package timeout 12s, Go 1.27.4 GOROOT):

### A. External Unmodified `llgo2/test/std` (13 Core Gate Packages)

| Package | Stdlib Source | Status | Tests | Elapsed | Honest Notes / Remaining Gaps |
|---|---|---|---:|---:|---|
| `errors` | Untouched GOROOT | **PASS** | 14 | 1,004 ms | Full `New`, `Is`, `As`, `Unwrap`, `Join`, Go 1.26 `AsType[*os.PathError]`, `fmt.Errorf("%w")` |
| `math/bits` | Untouched GOROOT | **PASS** | 10 | 5,318 ms | Full 32/64-bit ops, `Mul`/`Div`/`Rem`, recoverable divide-by-zero panic |
| `sort` | Untouched GOROOT | **PASS** | 7 | 2,201 ms | `Ints`/`Search`, `sort.Slice`/`SliceStable` (`reflectlite.Swapper`), `sort.Reverse` (embedded interface promotion) |
| `bytes` | Untouched GOROOT | **PASS** | 9 | 6,622 ms | Full Go 1.24–1.27 `bytes` incl. `iter` / `Lines` / `Buffer` |
| `strings` | Untouched GOROOT | **PASS** | 6 | 4,384 ms | Full Go 1.24–1.27 `strings` incl. `Builder` / `Reader` / `Replacer` |
| `strconv` | Untouched GOROOT | **PASS** | 12 | 4,427 ms | Int/uint/float/quote parsing & formatting + `errors.Is(..., ErrSyntax)` |
| `bufio` | Untouched GOROOT | **PASS** | 5 | 4,251 ms | `Reader`, `Writer`, `Scanner`, `ReadWriter`, `UnreadByte`/`UnreadRune` |
| `sync/atomic` | Plumb native atomic | **PASS** | 55 | 1,253 ms | Full `Int32`/`Int64`/`Uint32`/`Uint64`/`Bool`/`Pointer` + concurrent CAS/Add |
| `encoding/binary` | Untouched GOROOT | **FAIL** | partial | 2,752 ms | Compiles & passes `TestEndianUintRoundTrip`; `binary.Size` fails (`sync.Map` cache not yet wired) |
| `io` | Untouched GOROOT | **TIMEOUT** | partial | 12,013 ms | Compiles natively; `io.Pipe` blocks on unbuffered pipe select/close edge case |
| `sync` | Plumb native sync | **TIMEOUT** | partial | 12,010 ms | Compiles natively; `sync.Cond`/`sync.Pool`/`sync.Map` full semantics planned for M6 |
| `fmt` | Plumb native fmt | **COMPILE_ERR** | 0 | 105 ms | `fmt.Scan` / `fmt.Sscan` / `fmt.Sscanf` input scanning not yet implemented |
| `encoding/json` | Plumb native json | **COMPILE_ERR** | 0 | 93 ms | `go127_symbols_test.go` imports Go 1.27 `GOEXPERIMENT=jsonv2` (`encoding/json/jsontext`) |

- **External `llgo2/test/std` Summary**: **`8 / 13` packages PASS (118 passing Go tests)**, `1` partial-run fail, `2` compile-and-timeout, `2` compile errors.
- **In-Repo CI Gate (`tests/std_compat`)**: **`8 / 8` active packages PASS** (`errors`, `math/bits`, `sort`, `bytes`, `strings`, `strconv`, `bufio`, `sync/atomic`) — verified on every CI run via `tools/run_std_compat/main.taut`.

Reproduce locally:
```bash
taut build tools/run_std_compat/main.taut --backend kova --opt O2 -o build/run_std_compat
PLUMB_STD_DIR=tests/std_compat PLUMB_STD_MIN_PASS=8 ./build/run_std_compat
# External audit (if llgo2 is checked out locally):
PLUMB_STD_DIR=/path/to/llgo2/test/std PLUMB_STD_TIMEOUT=12 ./build/run_std_compat
```

---

## 2. Official `$GOROOT/test` Compiler Spec Baseline (`go1.27.4`)

Measured by pure-Taut `tools/run_goroot_spec/main.taut` across all **356** top-level `$GOROOT/test/*.go` files (`timeout=6s` per test, strict fail-closed header classifier):

| Category | Count | Notes |
|---|---:|---|
| Top-level `$GOROOT/test/*.go` files | 356 | Standard Go 1.27.4 distribution |
| Skipped (`// errorcheck`, `// cmpout`, `// rundir`, `// runoutput`, `// skip`, etc.) | 195 | Non-standalone or compiler-diagnostic-regex harnesses |
| **Evaluated standalone tests** (`// run`, `// compile`, `// build`) | **161** | 139 `// run` + 16 `// compile`/`// build` + 6 timeouts |
| **`// run` PASS (compile + native execute + exit 0)** | **53 / 139** (38.1%) | Incl. `switch.go`, `simassign.go`, `slicecap.go`, `defernil.go`, `chancap.go`, `closedchan.go`, `const7.go`, `reorder2.go`, `struct0.go`, `turing.go`, `unsafe_string.go`, `utf.go`, `varinit.go` |
| **`// compile` / `// build` PASS** | **15 / 16** (93.8%) | Incl. `rune.go`, `shift2.go`, `sieve.go`, `solitaire.go`, `torture.go` |
| **Total PASS (`tests/goroot_baseline.txt`)** | **68 / 161** (42.2%) | Tracked in [`tests/goroot_baseline.txt`](../tests/goroot_baseline.txt) as a fail-closed regression baseline |

Reproduce locally:
```bash
taut build tools/run_goroot_spec/main.taut --backend kova --opt O2 -o build/run_goroot_spec
# Fast fail-closed baseline regression gate:
PLUMB_GOROOT_MODE=baseline ./build/run_goroot_spec
# Full top-level scan:
PLUMB_GOROOT_MODE=all PLUMB_GOROOT_TIMEOUT=6 ./build/run_goroot_spec
```

---

## 3. Post-GC Benchmarks: Plumb M5 (Kova `-O2`) vs Stock Go (`go1.27.4 darwin/arm64`)

Measured on Apple Silicon (`darwin/arm64`) via pure-Taut `tools/bench/main.taut` (cold single-package compile with pre-cached runtime/stdlib on both sides; runtime = median of 5 runs; **mandatory bit-for-bit checksum parity**):

| Benchmark | Workload | Plumb M5 Build | Go 1.27 Build | Plumb Size | Go Raw / `-s -w` | Plumb M5 Run | Go 1.27 Run | Speed (`Go/Plumb`) | Checksum |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `compute_loop` | 50M LCG + bitwise mix | **114.8 ms** | 130.0 ms | **294.4 KB** | 1,789 / 1,167 KB | **69.26 ms** | 69.47 ms | **1.00×** | `819249089211` |
| `fib_rec` | Recursive `fib(38)` (~126M calls) | **114.9 ms** | 128.8 ms | **294.4 KB** | 1,789 / 1,167 KB | **87.98 ms** | 94.52 ms | **1.07× faster** | `39088169` |
| `slice_grow` | 20 × 100K `append` (2M) + scan | **129.1 ms** | 142.5 ms | **310.5 KB** | 1,789 / 1,167 KB | **9.07 ms** | 9.81 ms | **1.08× faster** *(10.0 MiB RSS)* | `2701312` |
| `map_ops` | 50K SwissTable insert/get/delete | **138.0 ms** | 138.6 ms | **310.5 KB** | 1,789 / 1,167 KB | **5.47 ms** | 4.91 ms | **0.90×** *(0.90×–1.15×)* | `6249965000` |
| `c_callback_qsort` | 100K `int32` `C.qsort` (`CFunc` vs `cgo`) | **129.0 ms** (6.7× faster) | 858.1 ms | **310.5 KB** | 1,945 / 1,202 KB | **13.87 ms** | 56.58 ms | **4.08× faster** | `1461957780` |
| `goroutine_chan_ring` | 4 workers × 5K buffered chan msgs | 314.5 ms | 120.6 ms | **487.9 KB** | 1,790 / 1,168 KB | **6.59 ms** | 4.32 ms | **0.65×** | `600050000` |
| `gc_tree_churn` | 15 × 4K heap nodes + `runtime.GC()` | 132.3 ms | 126.7 ms | **310.5 KB** | 1,789 / 1,167 KB | **6.65 ms** | 4.35 ms | **0.65×** | `268578` |
| `json_marshal_unmarshal` | 2,000 tagged struct `Marshal`+`Unmarshal` | **170.5 ms** (3.1× faster) | 524.1 ms | **326.7 KB** | 3,695 / 2,436 KB | **8.23 ms** | 5.02 ms | **0.61×** | `4282701` |
| `multipkg_compile` | 2-pkg `11_multipkg` cold build | 125.3 ms | 69.4 ms | **310.5 KB** | 2,373 / 1,551 KB | (build) | (build) | **7.6× smaller** | `match` |

### Key M5 Performance Engineering Findings
- **Dead GC shadow-stack frame elision (`mir/passes.taut`)**: Eliminating `plumb_rt_gc_push_frame`/`pop_frame` on leaf callbacks and pointer-free functions recovered a **29× regression** on `c_callback_qsort` (`412.75 ms` -> `13.87 ms`, **4.08× faster than Go `cgo`**) while keeping Tricolor GC root tracking 100% sound (`19_gc_reclamation_and_ksm0`: 63,005 objects reclaimed at 4.0 MiB RSS, plus Lean 4 proof `dead_gc_frame_elision_sound`).
- **Auto-GC + uninitialized `noscan` slice buffers (`runtime/gc_collect.taut` + `runtime/str_slice_map.taut`)**: Skipping redundant `calloc` zero-fills on `noscan` slice growth (`noscan = 2`) and triggering auto-GC at 1.5 MiB when `RT_OFF_GO_ACTIVE == 0` reduced `slice_grow` peak RSS by **8.4×** (`84.3 MiB` -> `10.0 MiB`, `5,584` -> `830` page faults) and improved runtime from `18.13 ms` -> **`9.07 ms` (1.08× faster than Go 1.27)**.
- **Same-machine `llgo (devel)` build-speed note**: On the same Apple Silicon host, `llgo (devel)` compiled the 7 pure-Go benchmarks in `830 ms–2,921 ms` (LLVM backend) compared to Plumb's `115 ms–315 ms` (**5×–17× faster builds** without LLVM).

---

## 4. Marmot-Style Source Token-Hash Pinning & Lean 4 Audit

- **Source Token-Hash Pins (`verify/pins.txt`, `tools/check_pins/main.taut`)**:
  - **39 / 39** verified production `.taut` functions across 15 source files (`runtime/`, `layout/`, `front/`, `mir/`, `tools/`) are pinned by whitespace- and comment-insensitive canonical SHA-256 token hashes.
  - Built-in fail-closed negative tamper control verifies that formatting/comment changes leave the hash unchanged while any 1-token semantic edit fails closed.
- **Tier-3 Lean 4 Proof Kernel (`tools/verify_lean4/main.taut`)**:
  - **38 / 38** Taut-exported `TautSpec.lean` proof certificates proved unsat + **30 / 30** audited theorems in [`proofs/lean4/PlumbMetatheory.lean`](../proofs/lean4/PlumbMetatheory.lean) = **68 Lean 4 theorems · `0 sorry` · `0` custom axioms**.
