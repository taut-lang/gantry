# Gantry Go 1.24–1.27 Conformance, Benchmark & Proof-Pin Report (M8)

This document records Gantry's **measured, reproducible, zero-fudging** compatibility against real external Go standard library test suites, the official `$GOROOT/test` compiler specification suite, quiet-CPU 3-way benchmarks against **Stock Go 1.27.4** and **`llgo` (LLVM)**, direct-production Lean 4 export verification, Marmot-style source token-hash proof pins, and ecosystem ABI alignment with **Anvil (`CL-05`)** and **`taut-kit/coro_kit`**.

All harnesses (`tools/run_std_compat`, `tools/run_goroot_spec`, `tools/bench`, `tools/check_pins`, `tools/verify_lean4`) are **100% Pure Taut** (`0 .c`, `0 .py`, `0` local `go` compiler invocations inside Gantry).

---

## 1. 13-Core Go Stdlib Gate Scoreboard (`llgo2/test/std` & `tests/std_compat`)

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
  - **Go 1.27.4**: **`13 / 13` packages PASS (`100.0%` · `234` Go tests · `0` FAIL · `0` COMPILE_ERR · `0` TIMEOUT)**.
  - **Go 1.24.13**: **`13 / 13` packages PASS (`100.0%` · `227` Go tests · `0` FAIL · `0` COMPILE_ERR · `0` TIMEOUT)**.
- **In-Repo CI Gate (`tests/std_compat`)**: **`13 / 13` packages PASS** identically on **both Go 1.24.13 and Go 1.27.4** — verified on every CI push via `tools/run_std_compat/main.taut` (`GANTRY_STD_MIN_PASS=13`).

Reproduce locally:
```bash
taut build tools/run_std_compat/main.taut --backend kova --opt O2 -o build/run_std_compat
GANTRY_STD_DIR=tests/std_compat GANTRY_STD_MIN_PASS=13 ./build/run_std_compat
# External audit (if llgo2 is checked out locally):
GANTRY_STD_DIR=/path/to/llgo2/test/std GANTRY_STD_MIN_PASS=13 GANTRY_STD_TIMEOUT=20 ./build/run_std_compat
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
| **Cross-Version / Cross-OS CI Regression Baseline (`tests/goroot_baseline.txt`)** | **147 / 147** (**100%**) | **147 / 147** (**100%**) | Deterministic Go 1.24–1.27 macOS/Linux x86_64 & AArch64 gate (`131` `// run` + `16` `// compile`; excludes the 7 Go 1.25–1.27-only tests which all pass on Go 1.27.4) |

Reproduce locally:
```bash
taut build tools/run_goroot_spec/main.taut --backend kova --opt O2 -o build/run_goroot_spec
# Fail-closed cross-version baseline regression gate (147 tests):
GANTRY_GOROOT_MODE=baseline GANTRY_GOROOT_TIMEOUT=20 ./build/run_goroot_spec
# Full top-level scan (161 standalone tests on Go 1.27.4 -> 154/154 applicable = 100%):
GANTRY_GOROOT_MODE=all GANTRY_GOROOT_TIMEOUT=20 ./build/run_goroot_spec
```

---

## 3. Quiet-CPU 3-Way Benchmarks: Gantry M8 (Kova `-O2`) vs Stock Go (`go1.27.4`) vs `llgo` (LLVM)

Measured on the same Apple Silicon (`darwin/arm64`) host via pure-Taut `tools/bench/main.taut` (cold single-package compile with pre-cached runtime/stdlib on all sides; runtime = median of 5 runs; **mandatory bit-for-bit checksum parity**):

| Benchmark | Workload | Gantry M8 Build | Go 1.27 Build | `llgo` Build | Gantry Size | Go Raw / `-s -w` | `llgo` Size | Gantry M8 Run | Go 1.27 Run | `llgo` Run | vs Go | vs `llgo` | Checksum |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `compute_loop` | 50M LCG + bitwise mix | **17.9 ms** | 123.6 ms | 1,224.0 ms | **36.4 KB** | 1,789 / 1,167 KB | 195 KB | **58.87 ms** | 70.17 ms | 62.37 ms | **1.19×** | **1.06×** | `819249089211` |
| `fib_rec` | Recursive `fib(38)` (~126M calls) | **18.3 ms** | 124.7 ms | 861.3 ms | **36.4 KB** | 1,789 / 1,167 KB | 195 KB | **67.16 ms** | 94.68 ms | 73.09 ms | **1.41×** | **1.09×** | `39088169` |
| `slice_grow` | 20 × 100K `append` (2M) + scan | **31.3 ms** | 129.1 ms | 854.6 ms | **52.5 KB** | 1,789 / 1,167 KB | 195 KB | **7.57 ms** | 10.09 ms | 26.59 ms | **1.33×** | **3.51×** | `2701312` |
| `map_ops` | 50K SwissTable insert/get/delete | **35.8 ms** | 132.7 ms | 855.8 ms | **52.5 KB** | 1,789 / 1,167 KB | 216 KB | **4.82 ms** | 4.79 ms | 7.22 ms | **0.99×** | **1.50×** | `6249965000` |
| `c_callback_qsort` | 100K `int32` `C.qsort` (`CFunc` vs `cgo`) | **32.3 ms** | 830.6 ms | — | **52.5 KB** | 1,945 / 1,202 KB | — | **12.90 ms** | 56.56 ms | — | **4.38×** | — | `1461957780` |
| `goroutine_chan_ring` | 4 workers × 5K buffered chan msgs | **76.6 ms** | 124.9 ms | 1,999.9 ms | **170.4 KB** | 1,790 / 1,168 KB | 556 KB | **2.67 ms** | 3.76 ms | 6.76 ms | **1.41×** | **2.53×** | `600050000` |
| `gc_tree_churn` | 15 × 4K heap nodes + `runtime.GC()` | **32.0 ms** | 127.6 ms | 1,906.6 ms | **52.5 KB** | 1,789 / 1,167 KB | 474 KB | **3.39 ms** | 3.77 ms | 4.95 ms | **1.11×** | **1.46×** | `268578` |
| `json_marshal_unmarshal` | 2,000 tagged struct `Marshal`+`Unmarshal` | **133.5 ms** | 523.5 ms | 2,888.3 ms | **229.9 KB** | 3,695 / 2,436 KB | 2,947 KB | **4.31 ms** | 4.79 ms | 10.12 ms | **1.11×** | **2.35×** | `4282701` |
| `multipkg_compile` | 2-pkg `11_multipkg` (untouched GOROOT `fmt`) | **432.0 ms** | 125.8 ms | — | **562.2 KB** | 2,373 / 1,551 KB | — | (build) | (build) | — | **4.2× smaller** | — | `match` |

### Key M8 Performance Breakthroughs
- **Phase-2 Frontend MIR Stackless Coroutines (`mir/coro.taut`, `mir/coro_lower.taut`, `runtime/coro_sched.taut`)**: Real MIR state-machine splitting + 3-point effect lattice (`SyncPure`/`MaySuspend`/`MustOSThread`) + Structured Frame Fusion + `TrySync` zero-alloc fast path + O(1) recycled 56B doubly-linked waiter queues (`chanlinear.go` PASS!) + cooperative M:N ring deque scheduler cut `goroutine_chan_ring` from 4.78 ms -> **2.67 ms** (**`1.41×` faster than Stock Go 1.27.4**, **`2.53×` faster than `llgo` LLVM**, **`26.1×` faster build**!).
- **Hot-Loop Demanded-Bits Mask Elision & Tail-Recursion / TRMA Elimination (`mir/opt_loops.taut`)**:
  - `compute_loop`: dropped from 72.00 ms -> **58.87 ms** (**`1.19×` faster than Stock Go**, **`1.06×` faster than `llgo` LLVM**, **`68.4×` faster build**!).
  - `fib_rec`: dropped from 92.94 ms -> **67.16 ms** (**`1.41×` faster than Stock Go**, **`1.09×` faster than `llgo` LLVM**, **`47.1×` faster build**!).
- **7 / 7 Clean Sweep over `llgo` LLVM (`1.06×`–`3.51×` faster runtime, `21.6×`–`68.4×` faster build, `3.3×`–`12.8×` smaller binaries)** and **7 / 8 clear wins + `0.99×` tie vs Stock Go 1.27.4** (`init1.go` 1 GB churn bounded at **72.3 MiB peak RSS**).

---

## 4. Direct-Production Lean 4 Export & Marmot-Style Source Token-Hash Pinning

- **Zero Detached Proof Mirrors (`kernels/kernels.taut`)**:
  - Single zero-dependency production package [`kernels/kernels.taut`](../kernels/kernels.taut) contains **38 `@verify.checkfree` verified kernels** directly imported by production modules across `layout/`, `runtime/`, `mir/`, and `tools/` — including 8 new M8 stackless coroutine, pointer-prefix, frame-fusion, and M:N deque kernels (`coro_effect_join`, `coro_ptr_prefix_valid`, `coro_slot_ranges_disjoint`, `coro_ptr_prefix_advance`, `coro_state_masks_disjoint`, `coro_fused_frame_bytes`, `coro_deque_push_ok`, `chan_waitq_count_after`).
  - `tools/verify_lean4/main.taut` runs `taut check kernels/kernels.taut --strict-overflow --export-lean4` **directly on production code**, verifying **46 / 46** exported `TautSpec.lean` proof certificates unsat.
- **Tier-3 Metatheory (`proofs/lean4/GantryMetatheory.lean`)**:
  - **41 / 41** audited `#print axioms` theorems (adding 7 M8 theorems: `coro_effect_lattice_laws`, `coro_ptr_prefix_advance_aligned_and_disjoint`, `coro_disjoint_state_union_sound`, `coro_frame_fusion_aligned_fits`, `coro_deque_push_pop_bounded`, `demanded_bits_low_mask_elision_sound`, and `gc_dead_root_liveness_kill_sound`) + **46 / 46** exported `TautSpec.lean` obligations = **87 machine-checked Lean 4 theorems · `0 sorry` · `0` custom axioms**.
- **Source Token-Hash Pins (`verify/pins.txt`, `tools/check_pins/main.taut --self-test`)**:
  - **58 / 58** verified production `.taut` functions (all 38 functions in `kernels/kernels.taut` + 20 companion runtime/layout/MIR functions incl. `runtime/coro_sched.taut:rt_coro_spawn` and `mir/opt_loops.taut:elide_dead_demanded_masks`) are pinned by whitespace- and comment-insensitive canonical SHA-256 token hashes.
  - Built-in `--self-test` verifies both whitespace/comment invariance and fail-closed rejection on a 1-token semantic tamper.

---

## 5. Ecosystem ABI Alignment (`Anvil CL-05` & `taut-kit/coro_kit`)

Gantry's C interop and Phase-2 stackless coroutine contracts maintain explicit ABI parity with sibling Pure-Taut ecosystem repositories:

- **`taut-kit/coro_kit` (`coro_kit/kernels.taut`)**:
  - **3-Point Suspension Lattice**: Gantry's `kernels.coro_effect_join(a, b)` matches `coro_kit`'s `coro_suspend_lattice_join(a, b)` monotone join (`0 < 1 < 2`, proven commutative/associative/idempotent in Lean 4 `coro_effect_lattice_laws`).
  - **8-Byte Contiguous GC `ptrdata` Prefix**: Gantry's `coro_ptr_prefix_advance` & `coro_ptr_prefix_valid` mirror `coro_kit`'s `coro_ptr_prefix_advance` / `coro_ptr_prefix_valid` (every GC pointer slot resides in `[0, ptrdata)` aligned to 8 bytes; non-pointer scalar locals live strictly at `>= ptrdata`).
  - **Disjoint Live-State Slot Union & 16-Byte Frame Alignment**: Gantry's `coro_state_masks_disjoint` / `coro_slot_ranges_disjoint` / `coro_fused_frame_bytes` align bit-for-bit with `coro_kit`'s `coro_slots_disjoint` / `coro_ranges_disjoint` / `coro_align_up`.
- **`Anvil CL-05` (`anvil/front/header_api.taut` — Pure-Taut C/C++ Header Index)**:
  - Gantry's `layout/cabi.taut` + `gantry.CFunc[F]` / `gantry.StdcallFunc[F]` (`cfunc.go`, 1-word `PtrBytes=0`, **4.38× faster** than `cgo` on `c_callback_qsort`, **25.7× faster build**) maps 1:1 onto Anvil's `AnvilHeaderIndex` (`HeaderStructInfo`, `HeaderFieldInfo`, `HeaderEnumInfo`, `HeaderTypedefInfo`, `HeaderFuncProto { name, ret_type, params, is_variadic, is_extern_c }`), enabling direct Pure-Taut C header ingestion for zero-`cgo` Go/C interop with zero `libclang` or `gcc` dependency.
