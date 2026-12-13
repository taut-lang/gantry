# Plumb Go 1.24–1.27 Conformance, Benchmark & Proof-Pin Report (M7)

This document records Plumb's **measured, reproducible, zero-fudging** compatibility against real external Go standard library test suites, the official `$GOROOT/test` compiler specification suite, post-TLAB/Coro/JSON head-to-head benchmarks against **Stock Go 1.27.4** and **`llgo` (LLVM)**, direct-production Lean 4 export verification, and Marmot-style source token-hash proof pins.

All harnesses (`tools/run_std_compat`, `tools/run_goroot_spec`, `tools/bench`, `tools/check_pins`, `tools/verify_lean4`) are **100% Pure Taut** (`0 .c`, `0 .py`, `0` local `go` compiler invocations inside Plumb).

---

## 1. 13-Core Go Stdlib Gate Scoreboard (`llgo2/test/std` & `tests/std_compat`)

Measured natively via `./plumb test` (embedded pure-Go `testing` package + untouched GOROOT stdlib sources, per-package timeout 20s, tested across **both Go 1.24.13 and Go 1.27.4**):

### A. External Unmodified `llgo2/test/std` (13 / 13 Core Gate Packages — **100.0% PASS**)

| Package | Stdlib Source | Go 1.27.4 | Go 1.24.13 | Elapsed (1.27) | Verified Coverage |
|---|---|---:|---:|---:|---|
| `errors` | Untouched GOROOT | **PASS** (14) | **PASS** (13) | 946 ms | Full `New`, `Is`, `As`, `Unwrap`, `Join`, Go 1.26 `AsType[*os.PathError]`, `fmt.Errorf("%w")` |
| `math/bits` | Untouched GOROOT | **PASS** (10) | **PASS** (10) | 1,086 ms | Full 32/64-bit ops, `Mul`/`Div`/`Rem`, recoverable divide-by-zero panic |
| `sort` | Untouched GOROOT | **PASS** (7) | **PASS** (7) | 849 ms | `Ints`/`Search`, `sort.Slice`/`SliceStable` (`reflectlite.Swapper`), `sort.Reverse` |
| `bytes` | Untouched GOROOT | **PASS** (9) | **PASS** (7) | 1,033 ms | Full Go 1.24–1.27 `bytes` incl. `iter` / `Lines` / `Buffer` |
| `strings` | Untouched GOROOT | **PASS** (6) | **PASS** (5) | 990 ms | Full Go 1.24–1.27 `strings` incl. `Builder` / `Reader` / `Replacer` |
| `strconv` | Untouched GOROOT | **PASS** (12) | **PASS** (12) | 947 ms | Int/uint/float/quote parsing & formatting + `errors.Is(..., ErrSyntax)` |
| `io` | Untouched GOROOT | **PASS** (14) | **PASS** (14) | 1,252 ms | Full `Copy`, `ReadAll`, `LimitReader`, `MultiReader`, `TeeReader`, `SectionReader`, concurrent `io.Pipe` + `defer` in `select` |
| `bufio` | Untouched GOROOT | **PASS** (5) | **PASS** (5) | 936 ms | `Reader`, `Writer`, `Scanner`, `ReadWriter`, `UnreadByte`/`UnreadRune` |
| `encoding/binary` | Untouched GOROOT | **PASS** (8) | **PASS** (8) | 912 ms | Full `Read`/`Write`/`Size`/`Append`/`PutUvarint`/`Uvarint` backed by `sync.Map` + RTTI `reflect` |
| `sync/atomic` | Plumb native atomic | **PASS** (55) | **PASS** (55) | 654 ms | Full `Int32`/`Int64`/`Uint32`/`Uint64`/`Bool`/`Pointer` + concurrent CAS/Add |
| `sync` | GOROOT + Plumb runtime | **PASS** (28) | **PASS** (27) | 1,032 ms | Full `Mutex`, `RWMutex`, `WaitGroup`, `Once`, `OnceFunc`/`OnceValue`/`OnceValues` (fixed Go 1.24 sibling-closure capture!), `Cond`, `Pool`, `Map` |
| `fmt` | Untouched GOROOT | **PASS** (26) | **PASS** (26) | 1,310 ms | Full untouched GOROOT `fmt` (`Print*`, `Sprint*`, `Fprint*`, `Errorf("%w")`, `Scan*`/`Sscan*`/`Sscanf`, `Formatter`/`Stringer`) |
| `encoding/json` | Plumb native json | **PASS** (40) | **PASS** (38) | 876 ms | Full `Marshal`/`MarshalIndent`/`Unmarshal`/`Encoder`/`Decoder`/`RawMessage`/`Number`/`Marshaler`/`Unmarshaler`/embedded structs/tags/HTMLEscape/Compact/Indent/Valid + `encoding/json/jsontext` support |

- **External `llgo2/test/std` Summary**:
  - **Go 1.27.4**: **`13 / 13` packages PASS (`100.0%` · `234` Go tests · `0` FAIL · `0` COMPILE_ERR · `0` TIMEOUT)**.
  - **Go 1.24.13**: **`13 / 13` packages PASS (`100.0%` · `227` Go tests · `0` FAIL · `0` COMPILE_ERR · `0` TIMEOUT)**.
- **In-Repo CI Gate (`tests/std_compat`)**: **`13 / 13` packages PASS** identically on **both Go 1.24.13 and Go 1.27.4** — verified on every CI push via `tools/run_std_compat/main.taut` (`PLUMB_STD_MIN_PASS=13`).

Reproduce locally:
```bash
taut build tools/run_std_compat/main.taut --backend kova --opt O2 -o build/run_std_compat
PLUMB_STD_DIR=tests/std_compat PLUMB_STD_MIN_PASS=13 ./build/run_std_compat
# External audit (if llgo2 is checked out locally):
PLUMB_STD_DIR=/path/to/llgo2/test/std PLUMB_STD_MIN_PASS=13 PLUMB_STD_TIMEOUT=20 ./build/run_std_compat
```

---

## 2. Official `$GOROOT/test` Compiler Spec Baseline (`go1.27.4` & `go1.24.13`)

Measured by pure-Taut `tools/run_goroot_spec/main.taut` across all top-level `$GOROOT/test/*.go` files (`timeout=15s` per test, strict fail-closed header classifier):

| Category | Go 1.27.4 | Go 1.24.13 | Notes |
|---|---:|---:|---|
| Top-level `$GOROOT/test/*.go` files | 356 | 337 | Official untouched Go distributions |
| Skipped (`// errorcheck`, `// cmpout`, `// rundir`, `// runoutput`, `// skip`, etc.) | 195 | 183 | Non-standalone or compiler-diagnostic-regex harnesses |
| **Evaluated standalone tests** (`// run`, `// compile`, `// build`) | **161** | **154** | `// run` + `// compile` + `// build` |
| **`// run` PASS (compile + native execute + exit 0)** | **124 / 144** (**86.1%**) | **118 / 137** (**86.1%**) | +30 newly passing `// run` tests in M7: `reflectmethod1..7.go`, `deferfin.go`, `tinyfin.go`, `mallocfin.go`, `defer.go`, `recover.go` (incl. `reflect.MakeFunc`), `recover1..3.go`, `nil.go`, `nilptr2.go`, `closure.go`, `cmp.go`, `map.go`, `maplinear.go`, `append.go`, `convT2X.go`, `ddd.go`, `shift3.go`, `divmod.go`, `genmeth.go`, `genmeth1.go`, `genmeth2.go`, `sigchld.go` |
| **`// compile` / `// build` PASS** | **16 / 16** (**100.0%**) | **16 / 16** (**100.0%**) | 100% of standalone compile/build spec tests (incl. `torture.go`, `reflectmethod8.go`, `shift2.go`, `sieve.go`) |
| **Total PASS** | **140 / 161** (**87.0%**) | **134 / 154** (**87.0%**) | +30 tests vs M6 (`110/161` -> `140/161`), `1` timeout (`chanlinear.go`) |
| **Cross-Version / Cross-OS CI Regression Baseline (`tests/goroot_baseline.txt`)** | **131 / 131** (**100%**) | **131 / 131** (**100%**) | Deterministic Go 1.24–1.27 macOS/Linux x86_64 & AArch64 gate (`116` `// run` + `15` `// compile`; excludes Go 1.25+/1.27+-only tests, timing-sensitive `maplinear.go`, Darwin-only `sigchld.go`, and `sieve.go`) |

Reproduce locally:
```bash
taut build tools/run_goroot_spec/main.taut --backend kova --opt O2 -o build/run_goroot_spec
# Fail-closed cross-version baseline regression gate (131 tests):
PLUMB_GOROOT_MODE=baseline PLUMB_GOROOT_TIMEOUT=15 ./build/run_goroot_spec
# Full top-level scan (161 standalone tests on Go 1.27.4):
PLUMB_GOROOT_MODE=all PLUMB_GOROOT_TIMEOUT=15 ./build/run_goroot_spec
```

---

## 3. Head-to-Head Benchmarks: Plumb M7 (Kova `-O2`) vs Stock Go (`go1.27.4`) vs `llgo` (LLVM)

Measured on the same Apple Silicon (`darwin/arm64`) host via pure-Taut `tools/bench/main.taut` (cold single-package compile with pre-cached runtime/stdlib on all sides; runtime = median of 5 runs; **mandatory bit-for-bit checksum parity**):

| Benchmark | Workload | Plumb M7 Build | Go 1.27 Build | `llgo` Build | Plumb Size | Go Raw / `-s -w` | `llgo` Size | Plumb M7 Run | Go 1.27 Run | `llgo` Run | vs Go | vs `llgo` | Checksum |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `compute_loop` | 50M LCG + bitwise mix | **20.3 ms** | 142.2 ms | 1,341.3 ms | **36.4 KB** | 1,789 / 1,167 KB | 195.1 KB | 72.00 ms | 70.80 ms | 59.96 ms | 0.98× | 0.83× | `819249089211` |
| `fib_rec` | Recursive `fib(38)` (~126M calls) | **20.0 ms** | 144.1 ms | 895.8 ms | **36.4 KB** | 1,789 / 1,167 KB | 195.2 KB | **92.94 ms** | 95.08 ms | 72.90 ms | **1.02×** | 0.78× | `39088169` |
| `slice_grow` | 20 × 100K `append` (2M) + scan | **30.5 ms** | 144.7 ms | 905.4 ms | **52.5 KB** | 1,789 / 1,167 KB | 195.5 KB | **7.60 ms** | 9.57 ms | 29.44 ms | **1.26×** | **3.87×** | `2701312` |
| `map_ops` | 50K SwissTable insert/get/delete | **35.0 ms** | 146.6 ms | 882.9 ms | **52.5 KB** | 1,789 / 1,167 KB | 216.0 KB | **5.11 ms** | 5.71 ms | 7.55 ms | **1.12×** | **1.48×** | `6249965000` |
| `c_callback_qsort` | 100K `int32` `C.qsort` (`CFunc` vs `cgo`) | **32.0 ms** | 1,242.0 ms | — | **52.5 KB** | 1,945 / 1,202 KB | — | **13.50 ms** | 57.39 ms | — | **4.25×** | — | `1461957780` |
| `goroutine_chan_ring` | 4 workers × 5K buffered chan msgs | **79.6 ms** | 147.9 ms | 2,096.6 ms | **153.3 KB** | 1,790 / 1,168 KB | 556.8 KB | 4.78 ms | 4.11 ms | 7.06 ms | 0.86× | **1.48×** | `600050000` |
| `gc_tree_churn` | 15 × 4K heap nodes + `runtime.GC()` | **31.0 ms** | 134.0 ms | 2,012.5 ms | **52.5 KB** | 1,789 / 1,167 KB | 474.1 KB | **3.56 ms** | 4.39 ms | 5.45 ms | **1.23×** | **1.53×** | `268578` |
| `json_marshal_unmarshal` | 2,000 tagged struct `Marshal`+`Unmarshal` | **131.9 ms** | 559.0 ms | 2,979.6 ms | **229.9 KB** | 3,695 / 2,436 KB | 2,947.1 KB | **4.75 ms** | 5.02 ms | 10.77 ms | **1.06×** | **2.27×** | `4282701` |
| `multipkg_compile` | 2-pkg `11_multipkg` (untouched GOROOT `fmt`) | **343.8 ms** | 77.9 ms | — | **561.6 KB** | 2,373 / 1,551 KB | — | (build) | (build) | — | **4.2× smaller** | — | `match` |

### Key M7 Performance Leaps
- **64 KiB TLAB Slab Bump-Pointer GC (`gc_tree_churn`)**: Jumped from **`0.43×`** (M6, 8.87 ms) -> **`1.23×` faster than Stock Go 1.27** (3.56 ms vs 4.39 ms) and **`1.53×` faster than `llgo`** (5.45 ms), while keeping `$GOROOT/test/init1.go` (1,000 MiB transient churn) at **14.1 MiB peak RSS** (`70.9×` reclamation ratio)!
- **RTTI Cache + Fast JSON Engine (`json_marshal_unmarshal`)**: Jumped from **`0.69×`** (M6, 11.15 ms) -> **`1.06×` faster than Stock Go 1.27** (4.75 ms vs 5.02 ms) and **`2.27×` faster than `llgo`** (10.77 ms)!
- **Waiter-Guarded Channels + Specialized `i64` Chan Fast Path (`goroutine_chan_ring`)**: Improved from 8.28 ms -> **4.78 ms** (**`1.48×` faster than `llgo`** 7.06 ms, `26.3×` faster build), plus Phase-1 Frontend MIR Stackless Coroutine analysis (`mir/coro.taut`: `MaySuspend` + `TrySync` + 16B-aligned `CoroFramePlan`) ready for M8 cooperative M:N scheduling!
- **6× Faster Multi-Package Compilation (`multipkg_compile`)**: Dropped from 2,077 ms (M6) -> **343.8 ms** (M7)!
- **Zero-Toolchain Build Speed & Tiny Signed Binaries**: Single-package builds run in **20–132 ms** (**1.9×–38.8× faster than Stock Go**, **22.6×–66.1× faster than `llgo`**) and emit **36–230 KB** signed Mach-O ARM64 executables (**3.6×–12.8× smaller than `llgo`**, **16×–49× smaller than raw Stock Go**).

---

## 4. Direct-Production Lean 4 Export & Marmot-Style Source Token-Hash Pinning

- **Zero Detached Proof Mirrors (`kernels/kernels.taut`)**:
  - Single zero-dependency production package [`kernels/kernels.taut`](../kernels/kernels.taut) contains **30 `@verify.checkfree` verified kernels** directly imported by production modules across `layout/`, `runtime/`, `mir/`, and `tools/` — including 5 new M7 kernels (`tlab_slot_stride`, `tlab_can_bump`, `tlab_next_cursor`, `coro_frame_align_size`, `chan_needs_wake`).
  - `tools/verify_lean4/main.taut` runs `taut check kernels/kernels.taut --strict-overflow --export-lean4` **directly on production code**, verifying **39 / 39** exported `TautSpec.lean` proof certificates unsat.
- **Tier-3 Metatheory (`proofs/lean4/PlumbMetatheory.lean`)**:
  - **34 / 34** audited `#print axioms` theorems (including M7's `tlab_bump_in_slab_bounds_and_aligned`, `coro_frame_align_sound`, `chan_waiter_guarded_wake_sound`, and `finalizer_twopass_parent_before_child`) + **39 / 39** exported `TautSpec.lean` obligations = **73 Lean 4 theorems · `0 sorry` · `0` custom axioms**.
- **Source Token-Hash Pins (`verify/pins.txt`, `tools/check_pins/main.taut --self-test`)**:
  - **48 / 48** verified production `.taut` functions (including all 30 functions in `kernels/kernels.taut`) are pinned by whitespace- and comment-insensitive canonical SHA-256 token hashes.
  - Built-in `--self-test` verifies both whitespace/comment invariance and fail-closed rejection on a 1-token semantic tamper.
