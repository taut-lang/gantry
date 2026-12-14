# Gantry Go 1.24–1.27 Conformance, Benchmark & Proof-Pin Report (M10)

This document records Gantry's **measured, reproducible, zero-fudging** compatibility against real external Go standard library test suites (all 181 `llgo2/test/std` packages + 28 in-repo CI suites), the full official `$GOROOT/test` compiler specification suite (with explicit `notapplicable.yaml` / `xfail.yaml` governance), frozen 6-compiler benchmarks against **Stock Go 1.27.4**, **`llgo`**, **`llgo2`**, **`tinygo 0.39.0`**, and **`marmot v0.1.0`** ([`docs/BENCHMARKS.md`](BENCHMARKS.md)), direct-production Lean 4 export verification, Marmot-style source token-hash proof pins, and ecosystem ABI alignment with **Carve (`CL-05`)** and **`taut-kit/coro_kit`**.

All harnesses (`tools/run_std_compat`, `tools/run_goroot_spec`, `tools/bench`, `tools/bench_suite`, `tools/check_pins`, `tools/verify_lean4`) are **100% Pure Taut** (`0 .c`, `0 .py`, `0` local `go` compiler invocations inside Gantry).

---

## 1. Go Stdlib Compatibility Scoreboard (`tests/std_compat` 28/28 · External `llgo2/test/std` 13/13 Core · 22/28 Extended · 64/179 All-181)

Measured natively via `./gantry test` (embedded pure-Go `testing` package + untouched GOROOT stdlib sources, per-package timeout 20s, tested across **both Go 1.24.13 and Go 1.27.4**):

### A. External Unmodified `llgo2/test/std` (13 / 13 Core Gate Packages — **100.0% PASS**)

| Package | Stdlib Source | Go 1.27.4 | Go 1.24.13 | Elapsed (1.27) | Verified Coverage |
|---|---|---:|---:|---:|---|
| `errors` | Untouched GOROOT | **PASS** (14) | **PASS** (13) | 953 ms | Full `New`, `Is`, `As`, `Unwrap`, `Join`, Go 1.26 `AsType[*os.PathError]`, `fmt.Errorf("%w")` |
| `math/bits` | Untouched GOROOT | **PASS** (10) | **PASS** (10) | 1,218 ms | Full 32/64-bit ops, `Mul`/`Div`/`Rem`, recoverable divide-by-zero panic |
| `sort` | Untouched GOROOT | **PASS** (7) | **PASS** (7) | 987 ms | `Ints`/`Search`, `sort.Slice`/`SliceStable` (`reflectlite.Swapper`), `sort.Reverse` |
| `bytes` | Untouched GOROOT | **PASS** (9) | **PASS** (7) | 1,042 ms | Full Go 1.24–1.27 `bytes` incl. `iter` / `Lines` / `Buffer` |
| `strings` | Untouched GOROOT | **PASS** (6) | **PASS** (5) | 1,102 ms | Full Go 1.24–1.27 `strings` incl. `Builder` / `Reader` / `Replacer` |
| `strconv` | Untouched GOROOT | **PASS** (12) | **PASS** (12) | 1,015 ms | Int/uint/float/quote parsing & formatting + `errors.Is(..., ErrSyntax)` |
| `io` | Untouched GOROOT | **PASS** (14) | **PASS** (14) | 1,314 ms | Full `Copy`, `ReadAll`, `LimitReader`, `MultiReader`, `TeeReader`, `SectionReader`, concurrent `io.Pipe` + `defer` in `select` |
| `bufio` | Untouched GOROOT | **PASS** (5) | **PASS** (5) | 1,004 ms | `Reader`, `Writer`, `Scanner`, `ReadWriter`, `UnreadByte`/`UnreadRune` |
| `encoding/binary` | Untouched GOROOT | **PASS** (8) | **PASS** (8) | 904 ms | Full `Read`/`Write`/`Size`/`Append`/`PutUvarint`/`Uvarint` backed by `sync.Map` + RTTI `reflect` |
| `sync/atomic` | Gantry native atomic | **PASS** (55) | **PASS** (55) | 574 ms | Full `Int32`/`Int64`/`Uint32`/`Uint64`/`Bool`/`Pointer` + concurrent CAS/Add |
| `sync` | GOROOT + Gantry runtime | **PASS** (28) | **PASS** (27) | 1,116 ms | Full `Mutex`, `RWMutex`, `WaitGroup`, `Once`, `OnceFunc`/`OnceValue`/`OnceValues`, `Cond`, `Pool`, `Map` |
| `fmt` | Untouched GOROOT | **PASS** (26) | **PASS** (26) | 1,385 ms | Full untouched GOROOT `fmt` (`Print*`, `Sprint*`, `Fprint*`, `Errorf("%w")`, `Scan*`/`Sscan*`/`Sscanf`, `Formatter`/`Stringer`) |
| `encoding/json` | Gantry native json | **PASS** (40) | **PASS** (38) | 1,026 ms | Full `Marshal`/`MarshalIndent`/`Unmarshal`/`Encoder`/`Decoder`/`RawMessage`/`Number`/`Marshaler`/`Unmarshaler`/embedded structs/tags/HTMLEscape/Compact/Indent/Valid + `encoding/json/jsontext` support |

- **External `llgo2/test/std` Summary**:
  - **Core 13 Gate (Go 1.27.4)**: **`13 / 13` packages PASS (`100.0%` · `234` Go tests · `0` FAIL · `0` COMPILE_ERR · `0` TIMEOUT)**.
  - **Core 13 Gate (Go 1.24.13)**: **`13 / 13` packages PASS (`100.0%` · `227` Go tests · `0` FAIL · `0` COMPILE_ERR · `0` TIMEOUT)**.
  - **Extended 28 Audit (`GANTRY_STD_SCOPE=all`)**: **`22 / 28` packages PASS** on BOTH Go 1.27.4 and Go 1.24.13 (adding untouched GOROOT `unicode/utf8`, `unicode`, `path`, `crypto/sha256`, `crypto/sha512`, `crypto/md5`, `crypto/subtle`, `math/big`, and `html` on top of the 13 core packages).
  - **Full 181-Package External Sweep (`GANTRY_STD_SCOPE=all181` on Go 1.27.4)**: **`64 / 179` (`35.8%`) packages PASS**, **`2` `NOT_APPLICABLE`** (`runtime/cgo`, `simd` — governed in [`tests/conformance/std_notapplicable.yaml`](../tests/conformance/std_notapplicable.yaml)), and **`115` tracked XFAILs** in [`tests/conformance/std_xfail.yaml`](../tests/conformance/std_xfail.yaml).
- **In-Repo CI Gate (`tests/std_compat` — 28 / 28 Packages PASS)**: **`28 / 28` packages PASS (`100.0%`)** identically on **both Go 1.24.13 and Go 1.27.4** — verified on every CI push via `tools/run_std_compat/main.taut` (`GANTRY_STD_MIN_PASS=28`), covering all 13 core packages plus 15 untouched GOROOT additions: `slices`, `maps`, `context`, `unicode/utf8`, `unicode`, `math`, `encoding/hex`, `encoding/base64`, `path`, `crypto/sha256`, `crypto/sha512`, `crypto/md5`, `crypto/subtle`, `math/big`, and `html`.

Reproduce locally:
```bash
taut build tools/run_std_compat/main.taut --backend kova --opt O2 -o build/run_std_compat
GANTRY_STD_DIR=tests/std_compat GANTRY_STD_MIN_PASS=28 ./build/run_std_compat
# External audit (if llgo2 is checked out locally):
GANTRY_STD_DIR=/path/to/llgo2/test/std GANTRY_STD_SCOPE=all181 \
  GANTRY_STD_NA=tests/conformance/std_notapplicable.yaml \
  GANTRY_STD_XFAIL=tests/conformance/std_xfail.yaml ./build/run_std_compat
```

---

## 2. Official `$GOROOT/test` Compiler Spec Baseline (`go1.27.4` & `go1.24.13`)

Measured by pure-Taut `tools/run_goroot_spec/main.taut` across all top-level `$GOROOT/test/*.go` files (`timeout=20s` per test, strict fail-closed header classifier):

| Category | Go 1.27.4 | Go 1.24.13 | Notes |
|---|---:|---:|---|
| Top-level `$GOROOT/test/*.go` files | 356 | 337 | Official untouched Go distributions |
| Skipped (`// errorcheck`, `// cmpout`, `// rundir`, `// runoutput`, `// skip`, etc.) | 195 | 183 | Non-standalone or compiler-diagnostic-regex harnesses |
| **Evaluated standalone tests** (`// run`, `// compile`, `// build`) | **161** | **154** | `// run` + `// compile` + `// build` |
| Excluded by Go's own `//go:build` tags (`gc` / `aix` / `!darwin\|\|!arm64`) | 5 | 5 | `linkobj.go`, `linkx_run.go`, `nosplit.go`, `nilptr.go`, `nilptr_aix.go` |
| Requires `os/exec` shelling out to external `go` binary | 2 | 2 | `const7.go`, `linkmain_run.go` (Gantry has zero `go` subprocess dependency) |
| **Applicable pure-Go standalone tests** | **154** | **147** | Every standalone test executable without `gc` / `go` subprocess |
| **`// run` PASS (compile + native execute + exit 0)** | **138 / 138** (**100.0%** applicable) | **131 / 131** (**100.0%** applicable) | **+14 newly passing `// run` tests in M8**: `peano.go`, `stack.go`, `chanlinear.go`, `gcgort.go`, `winbatch.go`, `recover4.go`, `stackobj.go`, `stackobj3.go`, `float_lit2.go`, `const.go`, `inline_literal.go`, `devirtualization_nil_panics.go`, `finprofiled.go`, `heapsampling.go` |
| **`// compile` / `// build` PASS** | **16 / 16** (**100.0%**) | **16 / 16** (**100.0%**) | 100% of standalone compile/build spec tests |
| **Total PASS (all / applicable)** | **154 / 161** (**95.7%** total · **100.0%** applicable) | **147 / 154** (**95.5%** total · **100.0%** applicable) | **ZERO compiler failures · ZERO runtime failures · ZERO timeouts!** |
| **Cross-Version / Cross-OS CI Regression Baseline (`tests/goroot_baseline.txt`)** | **354 / 354** (**100%**) | **354 / 354** (**100%**) | Deterministic Go 1.24–1.27 macOS/Linux x86_64 & AArch64 gate (`296` `// run` + `58` `// compile`; `147` top-level + `37/40` `ken/` + `12/12` `interface/` + `14/17` `chan/` + `144/184` `typeparam/`) |
| **Full-Tree 12-Subdir `$GOROOT/test` Sweep (`GANTRY_GOROOT_SUBDIRS=FULL`)** | **1,407 / 1,616** (**87.1%**) | — | `868/1,047` `// run` + **`539/560` (`96.25%`) `// compile`** across `.`, `fixedbugs`, `typeparam`, `ken`, `interface`, `chan`, `abi`, `syntax`, `simd`, `dwarf`, `arenas`, `codegen` (`12` `NA` in [`notapplicable.yaml`](../tests/conformance/notapplicable.yaml), `209` `XFAIL` in [`xfail.yaml`](../tests/conformance/xfail.yaml)) |

Reproduce locally:
```bash
taut build tools/run_goroot_spec/main.taut --backend kova --opt O2 -o build/run_goroot_spec
# Fail-closed cross-version baseline regression gate (354 tests across top-level + ken/interface/chan/typeparam):
GANTRY_GOROOT_MODE=baseline GANTRY_GOROOT_TIMEOUT=20 ./build/run_goroot_spec
# Full 12-subdir tree audit (`1,407 / 1,616` PASS on Go 1.27.4):
GANTRY_GOROOT_MODE=all GANTRY_GOROOT_SUBDIRS=FULL \
  GANTRY_GOROOT_NA=tests/conformance/notapplicable.yaml \
  GANTRY_GOROOT_XFAIL=tests/conformance/xfail.yaml ./build/run_goroot_spec
```

---

## 3. Frozen 6-Compiler Comprehensive Benchmarks (Gantry M10 vs Go 1.27.4 · LLGo · LLGo2 · TinyGo 0.39 · Marmot v0.1)

The complete 19-workload + Cold/Warm/Incremental multi-package benchmark matrix (runtime latency, unstripped/stripped binary sizes, peak RSS, compile speed, and honest unsupported contender diagnostics) is frozen in **[`docs/BENCHMARKS.md`](BENCHMARKS.md)** with its machine-readable JSON snapshot at [`benchmarks/results/darwin_arm64_m10.json`](../benchmarks/results/darwin_arm64_m10.json) (generated by pure-Taut `tools/bench_suite/main.taut`):

- **Runtime**: Beats **Stock Go 1.27.4 on 14/19 workloads** (including **6/6 clean sweep across concurrency & TCP HTTP loopback**: `fanout_fanin` **2.72×**, `mutex_contention` **2.15×**, `chan_pingpong_buf` **1.91×**, `chan_pingpong_unbuf` **1.71×**, `goroutine_chan_ring` **1.50×**, `http_loopback` **1.29×**; plus `c_callback_qsort` **5.71×**, `fib_rec` **1.42×**, `defer_recover` **1.38×**), beats **LLGo on 14/19** (up to **37.51×**), and beats **LLGo2 on 10/18** (up to **10.17×**).
- **Real-World App (`cpunion/wasmvm`)**: Compiles and executes untouched `github.com/cpunion/wasmvm` with exact checksum parity (`17976504292948862973`) at **608.4 ms / 4.8 MiB peak RSS** (lower than Go's 6.1 MiB RSS; 6.4× speedup & 390× RSS reduction from M10 pre-opt `3,870 ms / 1,876 MiB`; both TinyGo and Marmot fail to compile it).
- **Compile Speed & Size (`benchmarks/inc_multipkg`)**: **#1 Fastest Cold build (`51.8 ms`, 18.8× faster than Go)**, **#1 Fastest Incremental 1-line edit (`50.3 ms`)**, and **#1 Smallest Binary (`36–69 KB`, 25×–49× smaller than Stock Go)**.

---

## 4. Direct-Production Lean 4 Export, Model Checking & Source Token-Hash Pinning

- **Zero Detached Proof Mirrors (`kernels/kernels.taut`)**:
  - Single zero-dependency production package [`kernels/kernels.taut`](../kernels/kernels.taut) contains **39 `@verify.checkfree` verified kernels** directly imported by production modules across `layout/`, `runtime/`, `mir/`, and `tools/`.
  - `tools/verify_lean4/main.taut` runs `taut check kernels/kernels.taut --strict-overflow --export-lean4` **directly on production code**, verifying **47 / 47** exported `TautSpec.lean` proof certificates unsat.
- **Tier-3 Metatheory (`proofs/lean4/GantryMetatheory.lean`)**:
  - **42 / 42** audited `#print axioms` theorems + **47 / 47** exported `TautSpec.lean` obligations = **89 machine-checked Lean 4 theorems · `0 sorry` · `0` custom axioms**.
- **Tier-2 Concurrency & GC Protocol Model Checking (`runtime/protocols.taut`)**:
  - **22 / 22** `@verify.model_check` protocol checks PASS (10 safety proofs + 12 negative fault controls, including `DEF-62` `JmpShadowUnwindState` proving `GcShadowFrame` unwind before `_longjmp` and `Mutex3State` [`deadlock_free = true`] proving 3-thread 3-state atomic futex-style mutex mutual exclusion & zero lost wakeups).
- **Source Token-Hash Pins & Native `@verify.pin` (`verify/pins.txt`, `verify/taut_pins.txt`)**:
  - **60 / 60** verified production `.taut` functions pinned by whitespace- and comment-insensitive canonical SHA-256 token hashes (`tools/check_pins --self-test` PASS) + **32 / 32** native Taut `@verify.pin` proofs audited via `taut verify-proofs --pins verify/taut_pins.txt`.

---

## 5. Ecosystem ABI Alignment (`Carve CL-05` & `taut-kit/coro_kit`)

Gantry's C interop and Phase-2 stackless coroutine contracts maintain explicit ABI parity with sibling Pure-Taut ecosystem repositories:

- **`taut-kit/coro_kit` (`coro_kit/kernels.taut`)**:
  - **3-Point Suspension Lattice**: Gantry's `kernels.coro_effect_join(a, b)` matches `coro_kit`'s `coro_suspend_lattice_join(a, b)` monotone join (`0 < 1 < 2`, proven commutative/associative/idempotent in Lean 4 `coro_effect_lattice_laws`).
  - **8-Byte Contiguous GC `ptrdata` Prefix**: Gantry's `coro_ptr_prefix_advance` & `coro_ptr_prefix_valid` mirror `coro_kit`'s `coro_ptr_prefix_advance` / `coro_ptr_prefix_valid` (every GC pointer slot resides in `[0, ptrdata)` aligned to 8 bytes; non-pointer scalar locals live strictly at `>= ptrdata`).
  - **Disjoint Live-State Slot Union & 16-Byte Frame Alignment**: Gantry's `coro_state_masks_disjoint` / `coro_slot_ranges_disjoint` / `coro_fused_frame_bytes` align bit-for-bit with `coro_kit`'s `coro_slots_disjoint` / `coro_ranges_disjoint` / `coro_align_up`.
- **`Carve CL-05` (`carve/front/header_api.taut` — Pure-Taut C/C++ Header Index)**:
  - Gantry's `layout/cabi.taut` + `gantry.CFunc[F]` / `gantry.StdcallFunc[F]` (`cfunc.go`, 1-word `PtrBytes=0`, **5.71× faster** than `cgo` on `c_callback_qsort`, **7.9× faster build**) maps 1:1 onto Carve's `CarveHeaderIndex` (`HeaderStructInfo`, `HeaderFieldInfo`, `HeaderEnumInfo`, `HeaderTypedefInfo`, `HeaderFuncProto { name, ret_type, params, is_variadic, is_extern_c }`), enabling direct Pure-Taut C header ingestion for zero-`cgo` Go/C interop with zero `libclang` or `gcc` dependency.
