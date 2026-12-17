# Gantry Go 1.24–1.28 Conformance, `@layout.niche`, Real-World `wasmvm` & Proof-Pin Report (Phase 4)

This document records Gantry's **measured, reproducible, zero-fudging** compatibility against real external Go standard library test suites (**`143 / 179` (`79.9%`)** across all 181 unmodified `llgo2/test/std` packages + **`70 / 70` (`100.0%`)** in-repo CI suites), the full official `$GOROOT/test` compiler specification suite (**500/500** CI baseline + **1,447/1,616** full-tree with explicit `notapplicable.yaml` / `xfail.yaml` governance), untouched real-world multi-package **`cpunion/wasmvm`** core/component/compiler/platform packages (**20 packages / 643 tests 100% PASS** + `execute` 56/57 incl. all 64,902 Core 3.0 spec commands + `pkg/vm` 98/101 + `wasmvm_exec` checksum parity `17976504292948862973`), **`28` proved `@layout.niche(...)` (`D-78`)** zero-cost nominal compiler/runtime ID & enum types, frozen 6-compiler benchmarks against **Stock Go 1.27.4**, **`llgo`**, **`llgo2`**, **`tinygo 0.39.0`**, and **`marmot v0.1.0`** including `/usr/bin/time -l` peak compiler RSS ([`docs/BENCHMARKS.md`](BENCHMARKS.md)), direct-production Lean 4 export verification (**90 theorems · 0 `sorry`**), Marmot-style source token-hash proof pins, and ecosystem ABI alignment with **Carve (`CL-05`)** and **`taut-kit/coro_kit`**.

All harnesses (`tools/run_std_compat`, `tools/run_goroot_spec`, `tools/bench`, `tools/bench_suite`, `tools/check_pins`, `tools/verify_lean4`) are **100% Pure Taut** (`0 .c`, `0 .py`, `0` local `go` compiler invocations inside Gantry).

---

## 1. Go Stdlib Compatibility Scoreboard (`tests/std_compat` 70/70 · External `llgo2/test/std` 143/179 All-181)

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

- **External `llgo/test/std` & `llgo2/test/std` Summary**:
  - **Core 13 Gate (Go 1.27.4)**: **`13 / 13` packages PASS (`100.0%` · `233` Go tests · `0` FAIL · `0` COMPILE_ERR · `0` TIMEOUT)**.
  - **Core 13 Gate (Go 1.24.13)**: **`13 / 13` packages PASS (`100.0%` · `227` Go tests · `0` FAIL · `0` COMPILE_ERR · `0` TIMEOUT)**.
  - **Extended 28 Audit (`GANTRY_STD_SCOPE=all` on Go 1.27.4)**: **`28 / 28` packages PASS (`100.0%` · `354` Go tests · `0` FAIL · `0` COMPILE_ERR · `0` TIMEOUT)** — upgraded from `22 / 28` in M10 by unlocking unmodified `slices`, `maps`, `context`, `math`, `encoding/hex`, and `encoding/base64`.
  - **Full External Sweep (`GANTRY_STD_SCOPE=all181` on `/Users/lijie/source/goplus/llgo2/test/std`, Go 1.27.4, `GANTRY_STD_TIMEOUT=60`)**: **`143 / 179` (`79.9%`) packages PASS** (**+59 newly passing unmodified stdlib packages over M12's `84 / 179`**: `archive/{tar,zip}`, `crypto/{aes,cipher,dsa,ecdh,ed25519,hpke,rand,x509/pkix}`, `database/sql`, `debug/{buildinfo,dwarf,elf,macho,pe}`, `encoding/{asn1,gob,xml}`, `expvar`, `flag`, `go/{ast,build,doc,doc/comment,format,parser,printer,scanner,token}`, `hash/maphash`, `index/suffixarray`, `io/{fs,ioutil}`, `log/slog`, `math/rand/v2`, `mime/multipart`, `net/http/{cgi,cookiejar,fcgi,httptrace}`, `net/{mail,netip,smtp,url}`, `os/exec`, `path/filepath`, `regexp`, `runtime/{coverage,metrics}`, `syscall`, `testing{,/cryptotest,/fstest,/slogtest}`, `time{,/tzdata}`, `unique`, `weak`), **`2` `NOT_APPLICABLE`** (`runtime/cgo`, `simd` — governed in [`tests/conformance/std_notapplicable.yaml`](../tests/conformance/std_notapplicable.yaml)), and **`36` tracked XFAILs** in [`tests/conformance/std_xfail.yaml`](../tests/conformance/std_xfail.yaml) (`0` unexpected failures, `0` stale XFAILs, `0` timeouts).
- **In-Repo CI Gate (`tests/std_compat` — 70 / 70 Packages PASS)**: **`70 / 70` packages PASS (`100.0%`)** across **Go 1.24–1.27** — verified on every CI push via `tools/run_std_compat/main.taut` (`GANTRY_STD_MIN_PASS=70`), covering all 13 core packages plus 57 untouched GOROOT additions (upgraded from `44 -> 70` in Phase 4 with `+26` packages: `archive/{tar,zip}`, `crypto/{aes,cipher,ed25519}`, `database/sql`, `encoding/{asn1,gob,xml}`, `flag`, `go/{format,parser}`, `hash/maphash`, `io/fs`, `log/slog`, `math/rand/v2`, `mime/multipart`, `net/{mail,netip,url}`, `os/exec`, `path/filepath`, `regexp`, `time`, `unique`, `weak`).
- **Retired Hand-Written Shims (Phase 4)**: Replaced hand-written `net`, `time`, `path/filepath`, and `regexp` shims with real untouched GOROOT compilation + pure-Go `net`, deleting `mir/shim_net.taut` (`-158` LOC) and shrinking `mir/shim_*.taut` (`3,181 -> 2,611`, **`-570` net LOC**) plus retired runtime shims in `runtime/{stdlib_rt,sys_ext}.taut` (**`-153` net LOC**; **`-723` net LOC** combined).

Reproduce locally:
```bash
taut build tools/run_std_compat/main.taut --backend kova --opt O2 -o build/run_std_compat
GANTRY_STD_DIR=tests/std_compat GANTRY_STD_MIN_PASS=70 ./build/run_std_compat
# External audit (if llgo2 is checked out locally):
GANTRY_STD_DIR=/path/to/llgo2/test/std GANTRY_STD_SCOPE=all181 GANTRY_STD_TIMEOUT=60 \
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
| **Cross-Version / Cross-OS CI Regression Baseline (`tests/goroot_baseline.txt`)** | **500 / 500** (**100%**) | **500 / 500** (**100%**) | Deterministic Go 1.24–1.27 macOS/Linux x86_64 & AArch64 gate with byte-exact Go 1.27.4 parity (`388` `// run` + `112` `// compile`; `147` top-level + `37` `ken/` + `12` `interface/` + `14` `chan/` + `144` `typeparam/` + **`146` `fixedbugs/`**) |
| **Full-Tree 12-Subdir `$GOROOT/test` Sweep (`GANTRY_GOROOT_SUBDIRS=FULL`)** | **1,447 / 1,616** (**89.5%**) | — | `904/1,056` `// run` + **`543/560` (`97.0%`) `// compile`** across `.`, `fixedbugs`, `typeparam`, `ken`, `interface`, `chan`, `abi`, `syntax`, `simd`, `dwarf`, `arenas`, `codegen` (**+21 new passes over M11's 1,426**, `12` `NA` in [`notapplicable.yaml`](../tests/conformance/notapplicable.yaml), `169` `XFAIL` in [`xfail.yaml`](../tests/conformance/xfail.yaml), `0` unexpected failures, `0` timeouts) |

Reproduce locally:
```bash
taut build tools/run_goroot_spec/main.taut --backend kova --opt O2 -o build/run_goroot_spec
# Fail-closed cross-version baseline regression gate (500 tests across top-level + ken/interface/chan/typeparam/fixedbugs):
GANTRY_GOROOT_MODE=baseline GANTRY_GOROOT_TIMEOUT=20 ./build/run_goroot_spec
# Full 12-subdir tree audit (`1,447 / 1,616` PASS on Go 1.27.4):
GANTRY_GOROOT_MODE=all GANTRY_GOROOT_SUBDIRS=FULL GANTRY_GOROOT_TIMEOUT=20 \
  GANTRY_GOROOT_NA=tests/conformance/notapplicable.yaml \
  GANTRY_GOROOT_XFAIL=tests/conformance/xfail.yaml ./build/run_goroot_spec
```

---

## 2b. Real-World Multi-Package `cpunion/wasmvm` Load Audit & `@distinct ... where` Proof Metrics (M12)

- **Untouched Multi-Package `cpunion/wasmvm` Test Audit (`./gantry test`, strictly read-only)**:
  - **20 / 20 core, component, compiler & platform packages PASS `100%` (`643` real Go tests!)**:
    - Core & Binary: `pkg/wasm` (`8`), `internal/binary` (`7`), `internal/core/constant` (`1`), `internal/core/module` (`4`), **`internal/core/decode` (`15`, incl. all `4,581` Wasm Core 2.0 binaries across 148 scripts)**, **`internal/core/validate` (`18`, incl. all `4,581` Core 2.0 validation suites)**.
    - Execution Engine & Component Model: `internal/engine/memory` (`19`), `internal/engine/state` (`46`), `internal/engine/numeric` (`3`), `internal/engine/simd` (`5`, 1,515+ SIMD assertions), `internal/component/decode` (`3`), **`internal/component/validate` (`59`)**, **`internal/component/canonical` (`64`)**.
    - Wasm Compiler & Native Platform: `internal/compiler/ir` (`7`), `internal/compiler/slots` (`19`), `internal/compiler/opt` (`9`), `internal/compiler/lower` (`8`), `internal/compiler/nativeabi` (`5`), **`internal/compiler/codegen` (`305`)**, **`internal/platform/native` (`38`)**.
  - **Near-Complete Suites & Remaining Blockers**:
    - `internal/engine/execute`: **`56 / 57` tests PASS** (including **ALL `64,902` Wasm Core 3.0 spec commands across `60,954` binaries** and **ALL `12` Wasm proposals**; 1 remaining failure: `TestForwardedReturnFuelAndValues`).
    - `pkg/vm`: **`98 / 101` tests PASS** (3 remaining concurrent-host-panic / scalar-host interrupt tests: `TestHostPanicDrainsConcurrentCapability`, `TestScalarHostInvalidSignaturesFailuresAndContinuation`, `TestScalarLeafPreservesLinkedContinuationAndCancellation`).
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
  - `tools/verify_lean4/main.taut` runs `taut check --export-lean4` **directly on production code** (`kernels` + `kernels/rt`), verifying **48 / 48** exported `TautSpec.lean` proof certificates unsat.
- **Tier-3 Metatheory (`proofs/lean4/GantryMetatheory.lean`)**:
  - **42 / 42** audited `#print axioms` theorems + **48 / 48** exported `TautSpec.lean` obligations = **90 machine-checked Lean 4 theorems · `0 sorry` · `0` custom axioms**.
- **Tier-2 Concurrency & GC Protocol Model Checking (`runtime/protocols.taut`)**:
  - **22 / 22** `@verify.model_check` protocol checks PASS (10 safety proofs + 12 negative fault controls, including `DEF-62` `JmpShadowUnwindState` proving `GcShadowFrame` unwind before `_longjmp` and `Mutex3State` [`deadlock_free = true`] proving 3-thread 3-state atomic futex-style mutex mutual exclusion & zero lost wakeups).
- **Source Token-Hash Pins & Native `@verify.lean` (`verify/pins.txt`, `verify/taut_pins.txt`)**:
  - **60 / 60** verified production `.taut` functions pinned by whitespace- and comment-insensitive canonical SHA-256 token hashes (`tools/check_pins --self-test` PASS) + **32 / 32** native Taut `@verify.lean` proofs audited via `taut verify-proofs --pins verify/taut_pins.txt`.

---

## 5. Ecosystem ABI Alignment (`Carve CL-05` & `taut-kit/coro_kit`)

Gantry's C interop and Phase-2 stackless coroutine contracts maintain explicit ABI parity with sibling Pure-Taut ecosystem repositories:

- **`taut-kit/coro_kit` (`coro_kit/kernels.taut`)**:
  - **3-Point Suspension Lattice**: Gantry's `kernels.coro_effect_join(a, b)` matches `coro_kit`'s `coro_suspend_lattice_join(a, b)` monotone join (`0 < 1 < 2`, proven commutative/associative/idempotent in Lean 4 `coro_effect_lattice_laws`).
  - **8-Byte Contiguous GC `ptrdata` Prefix**: Gantry's `coro_ptr_prefix_advance` & `coro_ptr_prefix_valid` mirror `coro_kit`'s `coro_ptr_prefix_advance` / `coro_ptr_prefix_valid` (every GC pointer slot resides in `[0, ptrdata)` aligned to 8 bytes; non-pointer scalar locals live strictly at `>= ptrdata`).
  - **Disjoint Live-State Slot Union & 16-Byte Frame Alignment**: Gantry's `coro_state_masks_disjoint` / `coro_slot_ranges_disjoint` / `coro_fused_frame_bytes` align bit-for-bit with `coro_kit`'s `coro_slots_disjoint` / `coro_ranges_disjoint` / `coro_align_up`.
- **`Carve CL-05` (`carve/front/header_api.taut` — Pure-Taut C/C++ Header Index)**:
  - Gantry's `layout/cabi.taut` + `gantry.CFunc[F]` / `gantry.StdcallFunc[F]` (`cfunc.go`, 1-word `PtrBytes=0`, **5.71× faster** than `cgo` on `c_callback_qsort`, **7.9× faster build**) maps 1:1 onto Carve's `CarveHeaderIndex` (`HeaderStructInfo`, `HeaderFieldInfo`, `HeaderEnumInfo`, `HeaderTypedefInfo`, `HeaderFuncProto { name, ret_type, params, is_variadic, is_extern_c }`), enabling direct Pure-Taut C header ingestion for zero-`cgo` Go/C interop with zero `libclang` or `gcc` dependency.
