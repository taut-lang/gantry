# Gantry Go 1.24–1.28 Conformance, `@layout.niche`, Real-World `wasmvm` & Proof-Pin Report (Phase 4)

This document records Gantry's **measured, reproducible, zero-fudging** compatibility against the self-contained in-repo 181-package Go standard library test suite (**`179 / 179` (`100.0%`)** across all 181 unmodified packages in `tests/std`, `2` `NOT_APPLICABLE`, **`0` XFAILs · `0` COMPILE_ERR · `0` RUNTIME_FAIL · `0` TIMEOUT** + **`13 / 13` (`100.0%`)** core CI gate + **`70 / 70` (`100.0%`)** `tests/std_compat` CI suites, zero external `llgo2` path dependency), the full official `$GOROOT/test` compiler specification suite (**500/500** CI baseline + **2,485/2,485 (`100.0%` of all applicable darwin/arm64 pure-Go tests · `0` XFAIL · `40` audited `NA`)** full-tree across **ALL 15 pure-Go `$GOROOT/test` directives** including `errorcheckdir` `19/19`, `errorcheckoutput` `4/4`, and `builddir` `2/2` with strict `notapplicable.yaml` / `xfail.yaml` governance), untouched real-world multi-package **`cpunion/wasmvm`** with full **`CGO_ENABLED=1`** native ARM64 JIT + interpreter (**25 / 25 packages · 1,039 / 1,039 tests = `100.0%` PASS**, including `internal/engine/execute` **57/57** [all 64,902 Core 3.0 spec commands + `TestForwardedReturnFuelAndValues` + `TestFuelBeforeEffectsAndReuse`], `pkg/vm` **102/102** [`/interpreter` + `/native`], `pkg/component` **190/190** [all upstream Component Model spec suites], `internal/compiler/codegen` **307/307**, `internal/engine/nativeexec` **40/40**, `internal/platform/native` **38/38**, and `wasmvm_exec` checksum parity `17976504292948862973`), **`28` proved `@layout.niche(...)` (`D-78`)** zero-cost nominal compiler/runtime ID & enum types, frozen 6-compiler benchmarks against **Stock Go 1.27.4**, **`llgo`**, **`llgo2`**, **`tinygo 0.39.0`**, and **`marmot v0.1.0`** including `/usr/bin/time -l` peak compiler RSS ([`docs/BENCHMARKS.md`](BENCHMARKS.md)), direct-production Lean 4 export verification (**152 theorems · 0 `sorry`**), Marmot-style source token-hash proof pins (**70/70** + **38/38** native `@verify.lean` + **52/52** `@verify.model_check`), and ecosystem ABI alignment with **Carve (`CL-05`)** and **`taut-kit/coro_kit`**.

All harnesses (`tools/run_std_compat`, `tools/run_goroot_spec`, `tools/bench`, `tools/bench_suite`, `tools/check_pins`, `tools/verify_lean4`) are **100% Pure Taut** (`0 .c`, `0 .py`, `0` local `go` compiler invocations inside Gantry).

---

## 1. Go Stdlib Compatibility Scoreboard (`tests/std` 179/179 All-181 · `tests/std_compat` 70/70)

Measured natively via `./gantry test` (embedded pure-Go `testing` package + untouched GOROOT stdlib sources, tested across **both Go 1.24.13 and Go 1.27.4**):

### A. In-Repo Unmodified `tests/std` (13 / 13 Core Gate Packages — **100.0% PASS**)

| Package | Stdlib Source | Go 1.27.4 | Go 1.24.13 | Elapsed (1.27) | Verified Coverage |
|---|---|---:|---:|---:|---|
| `errors` | Untouched GOROOT | **PASS** (14) | **PASS** (13) | 976 ms | Full `New`, `Is`, `As`, `Unwrap`, `Join`, Go 1.26 `AsType[*os.PathError]`, `fmt.Errorf("%w")` |
| `math/bits` | Untouched GOROOT | **PASS** (10) | **PASS** (10) | 2,137 ms | Full 32/64-bit ops, `Mul`/`Div`/`Rem`, recoverable divide-by-zero panic |
| `sort` | Untouched GOROOT | **PASS** (7) | **PASS** (7) | 1,003 ms | `Ints`/`Search`, `sort.Slice`/`SliceStable` (`reflectlite.Swapper`), `sort.Reverse` |
| `bytes` | Untouched GOROOT | **PASS** (9) | **PASS** (7) | 1,401 ms | Full Go 1.24–1.27 `bytes` incl. `iter` / `Lines` / `Buffer` |
| `strings` | Untouched GOROOT | **PASS** (6) | **PASS** (5) | 1,108 ms | Full Go 1.24–1.27 `strings` incl. `Builder` / `Reader` / `Replacer` |
| `strconv` | Untouched GOROOT | **PASS** (12) | **PASS** (12) | 1,155 ms | Int/uint/float/quote parsing & formatting + `errors.Is(..., ErrSyntax)` |
| `io` | Untouched GOROOT | **PASS** (14) | **PASS** (14) | 1,804 ms | Full `Copy`, `ReadAll`, `LimitReader`, `MultiReader`, `TeeReader`, `SectionReader`, concurrent `io.Pipe` + `defer` in `select` |
| `bufio` | Untouched GOROOT | **PASS** (5) | **PASS** (5) | 961 ms | `Reader`, `Writer`, `Scanner`, `ReadWriter`, `UnreadByte`/`UnreadRune` |
| `encoding/binary` | Untouched GOROOT | **PASS** (8) | **PASS** (8) | 1,238 ms | Full `Read`/`Write`/`Size`/`Append`/`PutUvarint`/`Uvarint` backed by `sync.Map` + RTTI `reflect` |
| `sync/atomic` | Gantry native atomic | **PASS** (55) | **PASS** (55) | 461 ms | Full `Int32`/`Int64`/`Uint32`/`Uint64`/`Bool`/`Pointer` + concurrent CAS/Add |
| `sync` | GOROOT + Gantry runtime | **PASS** (28) | **PASS** (27) | 1,808 ms | Full `Mutex`, `RWMutex`, `WaitGroup`, `Once`, `OnceFunc`/`OnceValue`/`OnceValues`, `Cond`, `Pool`, `Map` |
| `fmt` | Untouched GOROOT | **PASS** (26) | **PASS** (26) | 1,854 ms | Full untouched GOROOT `fmt` (`Print*`, `Sprint*`, `Fprint*`, `Errorf("%w")`, `Scan*`/`Sscan*`/`Sscanf`, `Formatter`/`Stringer`) |
| `encoding/json` | Gantry native json | **PASS** (40) | **PASS** (38) | 1,127 ms | Full `Marshal`/`MarshalIndent`/`Unmarshal`/`Encoder`/`Decoder`/`RawMessage`/`Number`/`Marshaler`/`Unmarshaler`/embedded structs/tags/HTMLEscape/Compact/Indent/Valid + `encoding/json/jsontext` support |

- **Self-Contained In-Repo `tests/std` Summary (181 Unmodified Packages Migrated In-Repo, Zero External `llgo2` Dependency)**:
  - **Core 13 CI Gate (`GANTRY_STD_DIR=tests/std GANTRY_STD_SCOPE=core13`, Go 1.27.4)**: **`13 / 13` packages PASS (`100.0%` · `234` Go tests · `0` FAIL · `0` COMPILE_ERR · `0` TIMEOUT)** — verified on every CI push (`macos-arm64`, `linux-x86_64`, `linux-arm64`).
  - **Full 181-Package Sweep (`./build/run_std_compat`, default `tests/std`, Go 1.27.4)**: **`179 / 179` (`100.0%`) applicable packages PASS** (`0` `COMPILE_ERR`, `0` `RUNTIME_FAIL`, `0` `TIMEOUT`, `0` `XFAIL`, `0` stale `XPASS` in [`tests/conformance/std_xfail.yaml`](../tests/conformance/std_xfail.yaml)), plus **`2` `NOT_APPLICABLE`** (`runtime/cgo`, `simd` — governed in [`tests/conformance/std_notapplicable.yaml`](../tests/conformance/std_notapplicable.yaml); strict fail-closed enforcement in `tools/run_std_compat/main.taut`).
- **In-Repo CI Gate (`tests/std_compat` — 70 / 70 Packages PASS)**: **`70 / 70` packages PASS (`100.0%`)** across **Go 1.24–1.27** — verified on every CI push via `tools/run_std_compat/main.taut` (`GANTRY_STD_DIR=tests/std_compat GANTRY_STD_MIN_PASS=70`).
- **Retired Hand-Written Shims (Phase 4)**: Replaced hand-written `net`, `time`, `path/filepath`, and `regexp` shims with real untouched GOROOT compilation + pure-Go `net`, deleting `mir/shim_net.taut` (`-158` LOC) and shrinking `mir/shim_*.taut` (`3,181 -> 2,611`, **`-570` net LOC**) plus retired runtime shims in `runtime/{stdlib_rt,sys_ext}.taut` (**`-153` net LOC**; **`-723` net LOC** combined).

Reproduce locally:
```bash
taut build tools/run_std_compat/main.taut --backend kova --opt O2 -o build/run_std_compat
# Core 13 gate on migrated in-repo `tests/std`:
GANTRY_STD_DIR=tests/std GANTRY_STD_SCOPE=core13 GANTRY_STD_MIN_PASS=13 ./build/run_std_compat
# Full 181-package in-repo sweep (strict zero-unexpected-failure & zero-stale-XFAIL):
GANTRY_STD_TIMEOUT=60 ./build/run_std_compat
# Existing 70-package CI gate:
GANTRY_STD_DIR=tests/std_compat GANTRY_STD_MIN_PASS=70 ./build/run_std_compat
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
| **Cross-Version / Cross-OS CI Regression Baseline (`tests/goroot_baseline.txt`)** | **500 / 500** (**100%**) | **500 / 500** (**100%**) | Deterministic Go 1.24–1.27 macOS/Linux x86_64 & AArch64 gate (`388` `run` + `102` `compile` + `10` `build`; `44.3s`) |
| **Full-Tree 14-Subdir `$GOROOT/test` Sweep — All 15 Pure-Go Directives (`GANTRY_GOROOT_DIRECTIVES=full`)** | **2,485 / 2,485** (**100.0%** applicable · **0** XFAIL · **40** audited NA) | — | All 15 non-gc-internal `$GOROOT/test` directives across `.`, `fixedbugs`, `typeparam`, `typeparam/mdempsky`, `ken`, `interface`, `chan`, `abi`, `syntax`, `simd`, `dwarf`, `arenas`, `codegen`, `internal/runtime/sys`: `run=1046/1046`, `compile=531/531`, `build=34/34`, `errorcheck=566/566`, `runoutput=22/22`, `rundir=116/116`, `runindir=10/10`, `compiledir=125/125`, `buildrun=1/1`, `buildrundir=4/4`, `errorcheckandrundir=5/5`, `errorcheckdir=19/19`, `errorcheckoutput=4/4`, `builddir=2/2` (`40` audited `NA` in [`notapplicable.yaml`](../tests/conformance/notapplicable.yaml): `14` `gc`-only / external `go` subprocess tests, `6` `cmd/compile`-internal flags & upstream Go 1.27.4 `types2Failures` [`nosplit.go`, `maymorestack.go`, `shift1.go`, `fixedbugs/issue10700.go`, `fixedbugs/issue18419.go`, `fixedbugs/issue31053.go`], and `20` target-excluded `//go:build` constraints on `darwin/arm64`; **`0` XFAIL · `0` XPASS · `0` UNEXP_FAIL · `0` TIMEOUT**) |

Reproduce locally:
```bash
taut build tools/run_goroot_spec/main.taut --backend kova --opt O2 -o build/run_goroot_spec
# Fail-closed cross-version baseline regression gate (500 tests across top-level + ken/interface/chan/typeparam/fixedbugs):
GANTRY_GOROOT_MODE=baseline GANTRY_GOROOT_TIMEOUT=20 ./build/run_goroot_spec
# Full 14-subdir tree audit across all 15 pure-Go directives (`2,485 / 2,509` PASS on Go 1.27.4):
GANTRY_GOROOT_MODE=all GANTRY_GOROOT_SUBDIRS=FULL GANTRY_GOROOT_DIRECTIVES=full GANTRY_GOROOT_TIMEOUT=20 \
  GANTRY_GOROOT_STRICT_XFAIL=1 GANTRY_GOROOT_NA=tests/conformance/notapplicable.yaml \
  GANTRY_GOROOT_XFAIL=tests/conformance/xfail.yaml ./build/run_goroot_spec
```

---

## 2b. Real-World Multi-Package `cpunion/wasmvm` Load Audit (`CGO_ENABLED=1`) & `@layout.niche` Proof Metrics

- **Untouched Multi-Package `cpunion/wasmvm` Test Audit (`./gantry test`, strictly read-only, default `CGO_ENABLED=1` with native ARM64 JIT + interpreter)**:
  - **25 / 25 packages PASS `100.0%` (`1,039 / 1,039` real Go tests!)**:
    - Core & Binary: `pkg/wasm` (`8`), `internal/binary` (`7`), `internal/compat` (`5`), `internal/core/constant` (`1`), `internal/core/module` (`4`), **`internal/core/decode` (`15`, incl. all `4,581` Wasm Core 2.0 binaries across 148 scripts)**, **`internal/core/validate` (`18`, incl. all `4,581` Core 2.0 validation suites)**.
    - Execution Engine & Native JIT: `internal/engine/memory` (`19`), `internal/engine/state` (`46`), `internal/engine/numeric` (`3`), `internal/engine/simd` (`5`, 1,515+ SIMD assertions), **`internal/engine/execute` (`57 / 57` = `100%`, incl. ALL `64,902` Wasm Core 3.0 spec commands across `60,954` binaries, `TestCompleteCore2Native`, `TestForwardedReturnFuelAndValues`, and zero-alloc `TestFuelBeforeEffectsAndReuse` under MT!)**, **`internal/engine/nativeexec` (`40 / 40` = `100%`)**, **`pkg/vm` (`102 / 102` = `100%` across BOTH `/interpreter` and `/native`, incl. `TestHostPanicDrainsConcurrentCapability`, `TestScalarHostInvalidSignaturesFailuresAndContinuation`, and `TestScalarLeafPreservesLinkedContinuationAndCancellation`!)**.
    - Component Model: `internal/component/decode` (`3`), **`internal/component/validate` (`59`)**, **`internal/component/canonical` (`64`)**, **`pkg/component` (`190 / 190` = `100%` across BOTH `/interpreter` and `/native`, incl. ALL upstream Wasm Component Model spec suites and `TestHostCompletionUnpublishedFileLease`!)**.
    - Wasm Compiler & Native Platform: `internal/compiler/ir` (`7`), `internal/compiler/slots` (`19`), `internal/compiler/opt` (`9`), `internal/compiler/lower` (`8`), `internal/compiler/nativeabi` (`5`), **`internal/compiler/codegen` (`307 / 307` = `100%`, ARM64 + AMD64 codegen & native JIT loop execution)**, **`internal/platform/native` (`38 / 38` = `100%`, W^X publishing, signal guard pages, atomic widths, and Go-nil recovery)**.
    - `benchmarks/wasmvm_exec`: **100% exact checksum parity (`17976504292948862973`)**.
- **Nominal `type ... where` Domain Invariants & Zero-Cost `@layout.niche(...)` (`D-78`)**:
  - **24 / 24 (`100%`)** bounded non-sentinel/non-VA compiler & runtime nominal `Int where self >= 0 ...` domains carry proved **`@layout.niche(-1)`** (`layout`: `TypeTag`, `MethodHash`, `FieldIdx`, `FieldOffset`; `runtime`: `GcSizeClass`, `ItabBucketIdx`, `JmpSlotIdx`, `PanicSlotIdx`, `DeferStackIdx`, `RetRingSlot`, `SyncStripeIdx`, `TcpFd`, `TcpPort`; `front`: `DeclId`, `ClosureId`, `PkgNodeId`; `mir`: `MirFuncId`, `DeferSlotId`, `RodataBlobId`, `GcRootSlotId`, `CoroStateId`, `ScopeId`; `backend/kova`: `KirTempId`, `KirBlockId`), plus **4** `@ffi.repr(UInt8)` unit enums carrying **`@layout.niche(255u8)`** (`KirWidth`, `ReflectKind`, `CoroPollStatus`, `ChanSelectDir`) = **28 proved zero-cost niche types**.
  - Verified at `L0Fast` (`Option[DeclId]`/`Option[Id]` shrinks `16B -> 8B`, `Option[KirWidth]`/`Option[ReflectKind]` shrinks `2B -> 1B`; `runtime/net_rt.taut` replaces manual `-1` sentinel checks with zero-cost `TcpFd.try_from(...) ?? return -1`), achieving `runtime` **`725` proofs (`628 .nsw / 0 .ovf` ops)**, `cmd/gantry` **`22,761` proofs**, `32/32` `--strict-wired` `@verify.lean` + `60/60` SHA-256 pins, and `0` `kova_taut_` runtime symbol leaks.

---

## 3. Frozen 6-Compiler Comprehensive Benchmarks (Gantry M11 vs Go 1.27.4 · LLGo · LLGo2 · TinyGo 0.39 · Marmot v0.1)

The complete 19-workload + Cold/Warm/Incremental multi-package benchmark matrix (runtime latency, unstripped/stripped binary sizes, peak runtime RSS, compile speed, and `/usr/bin/time -l` peak **compiler RSS**, plus honest unsupported contender diagnostics) is frozen in **[`docs/BENCHMARKS.md`](BENCHMARKS.md)** with its machine-readable JSON snapshot at [`benchmarks/results/darwin_arm64_m11.json`](../benchmarks/results/darwin_arm64_m11.json) (generated by pure-Taut `tools/bench_suite/main.taut`):

- **Runtime**: Beats **Stock Go 1.27.4 on 14/19 workloads** (plus dead-even `1.00×` on `iface_dispatch` after 2-level binary-split guarded devirtualization: **21.64 ms → 15.88 ms (-26.6%)**; `closure_generics` **11.11 ms → 10.44 ms**, beating Go `10.50 ms`; `sha256_pure_go` **87.66 ms → 81.79 ms** via zero-cost unsigned narrow-alloca widening; `string_parse_alloc` **44.6 → 14.3 MiB RSS (-68.0%)** and **28.84 → 25.30 ms (-12.3%)**; plus 5/5 clean sweep across concurrency: `mutex_contention` **1.94×**, `fanout_fanin` **1.93×**, `chan_pingpong_buf` **1.84×**, `chan_pingpong_unbuf` **1.58×**, `goroutine_chan_ring` **1.36×**, and `c_callback_qsort` **5.87×**), beats **LLGo on 14/19** (up to **36.52×**), and beats **LLGo2 on 10/18** (up to **10.39×**).
- **Real-World App (`cpunion/wasmvm`)**: Compiles and executes untouched `github.com/cpunion/wasmvm` with exact checksum parity (`17976504292948862973`) at **609.2 ms / 4.7 MiB peak runtime RSS** (lower than Go's 5.5 MiB RSS; both TinyGo and Marmot fail to compile it).
- **Compile Efficiency, Peak Compiler RSS & Binary Size (`benchmarks/inc_multipkg`)**: **#1 Fastest Cold build (`85.6 ms`, 18.1× faster than Go `1,552.0 ms`)**, **#1 Lowest Cold Compiler RSS (`14.7 MiB`, 18.7× lower than Go `274.8 MiB`, 6.2× lower than LLGo2 `91.5 MiB`, 10.3× lower than TinyGo `151.7 MiB`, 3.9× lower than Marmot `56.8 MiB`)**, **#1 Lowest Incremental 1-line RSS (`15.4 MiB`)**, and **#1 Smallest Binary (`36–69 KB`, 26×–49× smaller than Stock Go)**.

---

## 4. Direct-Production Lean 4 Export, Model Checking & Source Token-Hash Pinning

- **Zero Detached Proof Mirrors (`kernels/kernels.taut`)**:
  - Single zero-dependency production package [`kernels/kernels.taut`](../kernels/kernels.taut) contains **39 `@verify.checkfree` verified kernels** directly imported by production modules across `layout/`, `runtime/`, `mir/`, and `tools/`.
  - `tools/verify_lean4/main.taut` runs `taut check --export-lean4` **directly on production code** (`kernels`, `kernels/rt`, `kernels/coro`), verifying **86 / 86** exported `TautSpec.lean` proof certificates unsat plus 3/3 zero-drift Lake IDE/LSP builds.
- **Tier-3 Metatheory (`proofs/lean4/GantryMetatheory.lean`)**:
  - **66 / 66** audited `#print axioms` theorems + **86 / 86** exported `TautSpec.lean` obligations = **152 machine-checked Lean 4 theorems · `0 sorry` · `0` custom axioms**.
- **Tier-2 Concurrency & GC Protocol Model Checking (`runtime/protocols.taut`)**:
  - **52 / 52** `@verify.model_check` protocol checks PASS (including `DEF-62` `JmpShadowUnwindState`, `Mutex3State` [`deadlock_free = true`], `RwMutexState` [`rwmutex_writer_fair_safe` + `rwmutex_fault_reader_barge_past_wait_bit`], `EhCFenceState`, `CoroSelectMtState`, and negative fault controls).
- **Source Token-Hash Pins & Native `@verify.lean` (`verify/pins.txt`, `verify/taut_pins.txt`)**:
  - **70 / 70** verified production `.taut` functions pinned by whitespace- and comment-insensitive canonical SHA-256 token hashes (`tools/check_pins --self-test --rt-kir build/gantry_rt.kir` PASS + **76** `NoNormalSafepoint`/`UnwindOnly`/`PanicAlloc` runtime exports audited transitively GC-free) + **38 / 38** native Taut `@verify.lean` proofs audited via `taut verify-proofs --pins verify/taut_pins.txt --solver kernel`.

---

## 5. Ecosystem ABI Alignment (`Carve CL-05` & `taut-kit/coro_kit`)

Gantry's C interop and Phase-2 stackless coroutine contracts maintain explicit ABI parity with sibling Pure-Taut ecosystem repositories:

- **`taut-kit/coro_kit` (`coro_kit/kernels.taut`)**:
  - **3-Point Suspension Lattice**: Gantry's `kernels.coro_effect_join(a, b)` matches `coro_kit`'s `coro_suspend_lattice_join(a, b)` monotone join (`0 < 1 < 2`, proven commutative/associative/idempotent in Lean 4 `coro_effect_lattice_laws`).
  - **8-Byte Contiguous GC `ptrdata` Prefix**: Gantry's `coro_ptr_prefix_advance` & `coro_ptr_prefix_valid` mirror `coro_kit`'s `coro_ptr_prefix_advance` / `coro_ptr_prefix_valid` (every GC pointer slot resides in `[0, ptrdata)` aligned to 8 bytes; non-pointer scalar locals live strictly at `>= ptrdata`).
  - **Disjoint Live-State Slot Union & 16-Byte Frame Alignment**: Gantry's `coro_state_masks_disjoint` / `coro_slot_ranges_disjoint` / `coro_fused_frame_bytes` align bit-for-bit with `coro_kit`'s `coro_slots_disjoint` / `coro_ranges_disjoint` / `coro_align_up`.
- **`Carve CL-05` (`carve/front/header_api.taut` — Pure-Taut C/C++ Header Index)**:
  - Gantry's `layout/cabi.taut` + `gantry.CFunc[F]` / `gantry.StdcallFunc[F]` (`cfunc.go`, 1-word `PtrBytes=0`, **5.71× faster** than `cgo` on `c_callback_qsort`, **7.9× faster build**) maps 1:1 onto Carve's `CarveHeaderIndex` (`HeaderStructInfo`, `HeaderFieldInfo`, `HeaderEnumInfo`, `HeaderTypedefInfo`, `HeaderFuncProto { name, ret_type, params, is_variadic, is_extern_c }`), enabling direct Pure-Taut C header ingestion for zero-`cgo` Go/C interop with zero `libclang` or `gcc` dependency.
