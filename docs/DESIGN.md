# Gantry Architecture & Formal Verification Design (`docs/DESIGN.md`)

**Gantry** (`github.com/taut-lang/gantry`) is a formally verified, standalone **Go 1.24–1.28** compiler written in **Taut + Kova**.

It is built around four non-negotiable engineering axioms:

1. **Zero local `go` compiler binary dependency**: Gantry never invokes `go`, `gofmt`, `go list`, or `cgo`. Module resolution (`go.mod`), `//go:build` constraint evaluation, and official pure-source Go stdlib fetching (`go<ver>.src.tar.gz`) are implemented in pure Taut (`toolchain/`).
2. **Zero LLVM / C compiler / external linker dependency**: Gantry lowers checked Go directly to flat-arena Go-MIR (`mir/`), verifies per-compile optimization certificates (`mir/cert.taut`), emits Kova KIR v0.1 (`backend/kova/`), and merges + links the Go program with the Pure-Taut Go Runtime via **Kova ThinLTO** into standalone native executables (Mach-O ARM64, ELF, PE-COFF, Wasm32).
3. **100% Pure-Taut Go Runtime (Zero `.c` files, Zero multi-package overlay merges)**: `runtime/` implements Go strings, slices (`SliceGrow`), SwissTable maps (`MapMatch` SWAR), interface `itab` dispatch, OpenDefer + loop defer + SJLJ `panic`/`recover`, C-interop boundary guards, and memory allocation strictly in verified Taut compiled directly to a standalone pure-KIR runtime (`gantry_rt.kir`, referencing only 7 libc symbols and zero `_taut_*` symbols). All other Go stdlib packages compile from untouched upstream Go `.go` sources.
4. **Go 1.24–1.28 Only — Zero Legacy Extensions**: Gantry drops Go `< 1.24` (`E_UNSUPPORTED_GO_VERSION`) and rejects legacy `//llgo:*` / `LLGoPackage` / `LLGoFiles` extensions (`E_UNSUPPORTED_DIRECTIVE`). Native C and Windows `stdcall` interop uses standard `//go:linkname` (`C.sym` / `stdcall.sym`) paired with `github.com/taut-lang/gantry.{CFunc,StdcallFunc}[F]` (`*[0]F`) and helpers `gantry.{Func,Stdcall,Fn,StdcallFn}` — 100% legal standard Go passing `gopls` and `go vet` with zero errors.

---

## 1. Layered Compiler Architecture

```
  Go 1.24-1.28 Sources (.go) + go.mod
          │
          ▼
  ┌───────────────────────────┐
  │ toolchain/                │  go.mod parser, Go 1.24-1.28 gate, //go:build eval,
  │                           │  pure-Taut stdlib source cache & HTTP fetcher
  └─────────────┬─────────────┘
                ▼
  ┌───────────────────────────┐
  │ front/                    │  Stage-0 Go 1.24-1.28 lexer (ASI + @mem.no_cow),
  │                           │  recursive-descent parser, directives, type checker,
  │                           │  const/iota, closure capture & CFunc validator
  └─────────────┬─────────────┘
                ▼
  ┌───────────────────────────┐
  │ layout/                   │  Verified TypeLayout (where invariants), pack_bits RTTI,
  │                           │  CFunc 1-word (PtrBytes=0) vs Go closure 2-word, HostLayout,
  │                           │  multi-arch C-ABI & stdcall classifier (cabi.taut)
  └─────────────┬─────────────┘
                ▼
  ┌───────────────────────────┐
  │ mir/                      │  Flat-arena SSA Go-MIR, comptime opcode table,
  │                           │  const-fold + escape + BCE passes, and FAIL-CLOSED
  │                           │  per-compile certificate verifier (mir/cert.taut)
  └─────────────┬─────────────┘
                ▼
  ┌───────────────────────────┐    ┌───────────────────────────┐
  │ backend/kova/             │    │ runtime/                  │
  │ Go-MIR -> Kova KIR v0.1   │───▶│ Pure-Taut Go Runtime      │
  │ + KovaDriver (ThinLTO)    │    │ -> gantry_rt.kir (0 .c!)   │
  └─────────────┬─────────────┘    └───────────────────────────┘
                ▼
     Standalone Native Executable (Mach-O arm64 / ELF / PE-COFF / Wasm32)
```

### Package Responsibilities

| Package | Files | Responsibilities |
|---|---|---|
| `toolchain/` | `langver.taut`, `gomod.taut`, `buildtags.taut`, `fetcher.taut` | Go 1.24–1.28 policy gate, `go.mod` parser, `//go:build` evaluator, `~/.gantry/toolchains/go<ver>/src` resolver & `std.net.http` downloader |
| `layout/` | `layout.taut`, `cabi.taut` | Formally verified `TypeLayout`, `align_up`, `pack_bits[UInt32]` RTTI headers, `structs.HostLayout`, AAPCS64/SysV/Win64/Win32 `stdcall`/Wasm32 C-ABI classification & C variadic promotion |
| `front/` | `tokens.taut`, `directives.taut`, `lexer.taut`, `ast.taut`, `parser.taut`, `parser_stmt_expr.taut`, `checker.taut`, `checker_body.taut` | Comptime keyword/precedence/builtin tables, Go 1.24–1.28 scanner & parser, standard Go directives, type checking, closure capture analysis, `CFunc`/`StdcallFunc` enforcement |
| `mir/` | `mir.taut`, `builder.taut`, `builder_stmt.taut`, `builder_expr.taut`, `builder_call.taut`, `passes.taut`, `cert.taut` | Comptime Go-MIR opcode descriptor table, SSA lowering (generics, closures, interfaces, OpenDefer, SJLJ panic/recover, `C.*`/`stdcall.` externs/exports/trampolines), independent `@verify.checkfree` certificate auditor |
| `backend/kova/` | `kbc_emit.taut`, `kbc_units.taut`, `driver.taut` | Direct Go-MIR -> canonical `.kbc` v1 emission (bb0 stack-slot hoisting, BFS dead-block pruning, C variadic `...`, `returns_twice @_setjmp`, `call_indirect`), `--emit-kir` disassembly via `taut_kit.kova_sdk.KbcDisasm`, Kova native ThinLTO exe/obj driver |
| `runtime/` | `slice_grow.taut`, `map_match.taut`, `alloc_gc.taut`, `str_slice_map.taut`, `iface_defer.taut`, `chan_sched.taut`, `protocols.taut`, `rt_exports.taut` | Verified Pure-Taut runtime (`gantry_rt_*` C-ABI exports) + 4 `@verify.model_check` concurrent protocol models |
| `cmd/gantry/` | `main.taut`, `cli_os.taut` | Standalone `gantry` CLI (`build`, `run`, `test`, `check`, `toolchain`, `version`, `help`) |
| `proofs/` | `gantry_lean_core.taut`, `lean4/GantryMetatheory.lean` | Taut `--export-lean4` proof obligations + Lean 4.36 metatheory theorems (0 `sorry`, standard axioms only) |
| `tools/` | `verify_lean4/main.taut`, `bench/main.taut` | Pure-Taut fail-closed Lean 4 auditor (zero Python!) and Gantry vs Go benchmark runner |

---

## 2. First-Class `C.` / `stdcall.` & `gantry.{CFunc,StdcallFunc}[F]` Specification

Gantry achieves full semantic parity with `llgo2`'s native C and Windows `stdcall` calling conventions **without** introducing any non-standard compiler directives (`//llgo:cdecl`, `//llgo:stdcall`, `//llgo:link`):

### 2.1 Go Package Surface (`github.com/taut-lang/gantry`)

At repository root (`go.mod` + `cfunc.go`):

```go
package gantry

type CFunc[F any] *[0]F
type StdcallFunc[F any] *[0]F

func Func[F any](fn F) CFunc[F]
func Stdcall[F any](fn F) StdcallFunc[F]
func Fn[F any](p CFunc[F]) F
func StdcallFn[F any](p StdcallFunc[F]) F
```

Because `*[0]F` is 100% legal standard Go (1.20–1.28), every Go file using `gantry.CFunc`, `gantry.Func`, and `gantry.Fn` passes `gopls`, `go vet`, and `types2` with zero errors, supports native `nil` comparisons (`cb == nil`) and passing `nil` for C `NULL` callbacks, and has exact 1-word `PointerSize` layout (`PtrBytes = 0` / non-GC-scanned inside Gantry):

| Construct | Semantics & Physical Layout | Diagnostics |
|---|---|---|
| `gantry.CFunc[F]` | Preserves `CallConv.C` in `SemType`. Physical size = **1-word `PointerSize`** (`8B` on 64-bit, `4B` on 32-bit/Wasm32), `PtrBytes = 0` (no GC scan), distinct from 2-word Go closure `{codePtr, envPtr}` (`16B` on 64-bit). Supports `nil`, `== nil`, `unsafe.Sizeof`/`Alignof`/`Offsetof`, and `structs.HostLayout` fields. | `E_CFUNC_ARGS` if != 1 type arg; `E_CFUNC_NOT_FUNC` if `F` is not `func(...)` |
| `gantry.StdcallFunc[F]` | Preserves `CallConv.Stdcall` (1-word native pointer, `PtrBytes = 0`). Win64 aliases native Win64 ABI (0 callee cleanup); Win32 emits `stdcall` callee cleanup (`arg_slots * 4` bytes). | `E_STDCALL_NON_WINDOWS` fail-closed on non-Windows targets |
| `gantry.Func(fn)` / `gantry.Stdcall(fn)` | Infers `F` automatically (`cb := gantry.Func(myCmp)`). For top-level Go functions, synthesizes a C-ABI (or `stdcall`) callback trampoline (`__gantry_cabi_tramp_<fn>`) with `cabi/` marshaling & `gantry_rt_callback_enter`/`exit` guards. For `C.*` / `stdcall.*` externs, yields direct native symbol address (zero Go trampoline). | `E_CFUNC_CLOSURE` on capturing closures; `E_STDCALL_NON_WINDOWS` on non-Windows |
| `gantry.Fn(cb)(a, b)` / `gantry.StdcallFn(cb)(a, b)` | Strongly-typed callable view in standard Go; Gantry lowers directly to a zero-overhead native C-ABI / `stdcall` `OP_CALL_INDIRECT` in Kova KIR (supporting variables, `HostLayout` struct fields `gantry.Fn(tbl.Op)(6, 7)`, and `C.*` pointers). | `E_STDCALL_NON_WINDOWS` on non-Windows |
| `//go:linkname local C.sym` (no body) | Native C-ABI extern import (`extern fn @sym(...) cc(c)`). Variadic Go `args ...any` emits native C variadic `...` with ISO C11 default argument promotion (`promote_c_vararg_kind`) and **zero Go `[]any` slice allocation**. | — |
| `//go:linkname local C.sym` (with body) | Native C-ABI export (`fn @sym(...) cc(c)` wrapping Go body with `cabi/` parameter/return marshaling and foreign callback boundary guard). | — |
| `//go:linkname V C.sym` (`var`) | Extern C global storage reference. | `E_EXTERN_VAR_INIT` if a Go initializer is attached |
| `//go:linkname local stdcall.sym` | Windows `stdcall` import/export/var with target validation. | `E_STDCALL_NON_WINDOWS` on macOS/Linux/Wasm |

---

## 3. Taut Metaprogramming Architecture

Gantry leverages Taut's compile-time metaprogramming primitives extensively to eliminate boilerplate and keep tables single-sourced:

- **`comptime` tables + `quote match_arms`**:
  - `front/tokens.taut`: Go keyword table (`lookup_keyword`), operator precedence table (`binary_op_precedence`), builtin identifier table (`is_go_builtin`) generated from declarative `comptime` tuples.
  - `layout/layout.taut` & `layout/cabi.taut`: multi-target `TargetSpec` table (`DarwinArm64`, `LinuxArm64`, `LinuxAmd64`, `WindowsAmd64`, `Windows386`, `Wasm32`) and `TargetAbiProfile` table generated via `comptime` + `quote match_arms`.
  - `mir/mir.taut`: Go-MIR opcode descriptor table generating `op_mnemonic`, `op_is_pure`, `op_has_side_effect`, and `op_is_terminator` from a single declarative list.
- **`pack_bits[UInt32]` / `pack_bits[UInt8]`** (statically proved invertible by L0Fast):
  - `layout/layout.taut`: `pack_rtti_header` (Go RTTI `kind`/`tflag`/`align_log2`/`has_ptrs`/`is_native_fn`/`is_host_layout`).
  - `runtime/alloc_gc.taut`: `pack_gc_header` (tricolor mark / `noscan` / size class / byte size).
  - `runtime/map_match.taut`: `make_h2_ctrl` (SwissTable H2 control byte with MSB cleared).
- **`@ffi.repr(UInt8) @derive(FromRepr, Name)`**:
  - Zero-boilerplate FFI-safe enum discriminants & string formatting across `TargetId`, `GoKind`, `CallConv`, `AbiClass`, `TokKind`, `MirOp`, and `DirectiveKind`.
- **`@mem.no_cow`**:
  - Enforced on hot compiler scanner loops (`front/lexer.taut`) and verified arithmetic kernels to guarantee zero accidental copy-on-write clones.

---

## 4. Three-Tier Formal Verification Matrix (Marmot 20-Item Coverage)

Gantry systematically covers the 20-item formal verification taxonomy established by `Gaurav-Gosain/marmot`, replacing ad-hoc simulation scripts with compiler-checked proofs across three complementary tiers:

| # | Verification Target (Marmot Taxonomy) | Tier 1: Taut L0Fast / L1-Z3 (unified D-08 checked arithmetic) | Tier 2: `@verify.model_check` / Per-Compile Cert | Tier 3: Lean 4 (`0 sorry`) |
|---|---|---|---|---|
| 1 | `SliceGrow` (`nextslicecap_ge`) | `runtime/slice_grow.taut` (`@verify.checkfree`) | — | `gantry_lean_core` + `GantryMetatheory.slice_nextslicecap_ge` |
| 2 | `SliceGrow` (`grow_fits` & alloc bytes) | `runtime/slice_grow.taut` (`slice_alloc_bytes`, `grow_target_cap`) | — | `GantryMetatheory.slice_grow_fits` |
| 3 | `MapMatch` SWAR `match_full` soundness | `runtime/map_match.taut` (`@verify.checkfree`) | — | `GantryMetatheory.map_swar_match_full_sound` |
| 4 | `MapMatch` SWAR `match_empty` exactness | `runtime/map_match.taut` (`ctrl_is_empty`, `match_empty`) | — | `GantryMetatheory.byte_match_empty_exact` |
| 5 | `MapMatch` SWAR `match_h2` exactness | `runtime/map_match.taut` (`make_h2_ctrl`, `match_h2`) | — | `GantryMetatheory.byte_match_h2_exact` |
| 6 | `Probe` triangular sequence bijection | `runtime/map_match.taut` (`probe_group_idx` in-bounds) | — | `GantryMetatheory.probe_triangular_injective` |
| 7 | `Layout` alignment bounds & divisibility | `layout/layout.taut` (`align_up`, `TypeLayout where`) | — | `GantryMetatheory.layout_align_up_{bounds,divisible}` |
| 8 | `Layout` `ptr_bytes <= size` & field monotonicity | `layout/layout.taut` (`TypeLayout.go_struct` invariants) | — | `gantry_lean_core` |
| 9 | `Layout` `CFunc` 1-word vs Go closure 2-word | `layout/layout.taut` (`TypeLayout.func_value`) | — | `GantryMetatheory.layout_cfunc_one_word` |
| 10 | `Layout` RTTI & GC bitfield bijections | `pack_rtti_header`, `pack_gc_header` (`pack_bits`) | — | `gantry_lean_core` |
| 11 | `C-ABI` parameter/HFA/return/vararg promotion | `layout/cabi.taut` (`@verify.checkfree`) | — | `GantryMetatheory.cabi_vararg_promotion_idempotent` |
| 12 | `C-ABI` Win32 `stdcall` cleanup & target gate | `layout/cabi.taut` (`stdcall_callee_cleanup_bytes`) | — | `gantry_lean_core` |
| 13 | `BCE` bounds-check elimination soundness | `mir/cert.taut` (`bce_range_is_safe`) | `verify_bce_cert` fail-closed on every compile | `GantryMetatheory.bce_cert_sound` |
| 14 | `Escape` provenance & stack-slot safety | `mir/cert.taut` (`escape_stack_size_valid`) | `verify_escape_cert` walks MIR uses every compile | `GantryMetatheory.escape_provenance_sound` |
| 15 | `OpenDefer` LIFO bitmask execution order | `mir/cert.taut` (`opendefer_slot_bit`, `opendefer_step_is_lifo`) | `verify_opendefer_cert` fail-closed every compile | `GantryMetatheory.opendefer_bitmask_lifo_sound` |
| 16 | `ChanRing` bounded buffer conservation & bounds | `runtime/chan_sched.taut` + `ChanRingState where` | `taut modelcheck`: `chan_ring_safe` (29 states) + fault control (13 states) | — |
| 17 | `ChanWake` zero lost wakeups on send/recv/close | `ChanWakeState where` | `taut modelcheck`: `chan_wake_safe` (5 states) + fault control (6 states) | — |
| 18 | `Runq` Chase-Lev work-stealing exact-once | `runtime/chan_sched.taut` + `RunqState where` | `taut modelcheck`: `runq_chase_lev_safe` (20 states) + fault control (10 states) | — |
| 19 | `GCStw` stop-the-world safepoint exclusion / no ABA | `GcStwState where` | `taut modelcheck`: `gc_stw_safe` (13 states) + fault control (7 states) | — |
| 20 | Compiler memory safety & zero leaks | All packages `taut check` (2,000+ L0Fast + 300+ L1-Z3) | `taut test --backend aot` Perceus `live=0` on all unit tests | — |

---

## 5. Stage-0 -> Stage-1 Bootstrap & M2 `purego` -> M3 Pure-Taut `p9kir` Roadmap

Rather than re-implementing every edge case of Go's evolving 1.24–1.28 type inference specification forever in Taut, Gantry follows a **bootstrap-first trajectory**:

### 5.1 Stage-0 -> Stage-1 (`syntax` + `types2`) Progress

1. **M0 + M1 (Complete)**:
   - Pure-Taut Go 1.24–1.28 frontend (`front/`), verified `layout/` + `cabi/`, `mir/` + `cert.taut`, direct Kova KIR backend (`backend/kova/`), and Pure-Taut Go Runtime (`runtime/`).
2. **M2 (Complete — Performance, Multi-File Packages, `libkova` & Pure-Go Stdlib Bootstrap)**:
   - **SSA Local Promotion + Fast Paths**: Direct `stack_slot.ptr<as0>` emission + single-def entry SSA promotion (`mir/passes.taut`), in-place `s = append(s, x)` fast-path + uninitialized `malloc` for pointer-free slices, specialized `gantry_rt_map_{get,set,delete}_i64` SwissTable paths, and in-process `libkova` (`dlopen` + ABI >= 700) + binary `gantry_rt.kbc` LTO.
   - **Multi-File Packages + Local Module Imports (`front/pkg_loader.taut`)**: Directory-level `*.go` merging, `_GOOS`/`_GOARCH` filename filtering, `//go:build` constraint evaluation (including `purego` / `gantry` tags), `go.mod` local module resolution, and pure-source `gantry toolchain fetch <ver>`.
   - **Live Upstream Bootstrap Checkpoint**:
     - **15/15** non-test upstream Go `syntax/*.go` files parse AND pass `front/checker` cleanly in multi-file package mode (merging all 15 files + real GOROOT `unicode/utf8`).
     - **4/15** standalone `syntax/*.go` files (`tokens.go`, `pos.go`, `nodes.go`, `type.go` — 109 functions, 2,838 KIR insts, 86 escape certs) AND **3 real untouched upstream GOROOT 1.27 stdlib packages** (`unicode/utf8` 23 fns / 7,961 KIR insts / 179 certs, `internal/byteorder` 19 fns / 2,336 KIR insts / 42 certs, `cmp`) pass full `parse -> check -> MIR -> cert-verify -> Kova KIR emit -> kova check` with ZERO overlays and ZERO `go` binary!
3. **M3 (Official `syntax` + `types2` Self-Host + Pure-Taut `p9kir` + Concurrent GC/Scheduler)**:
   - Add `.rodata` constant-table emission for large stdlib tables (e.g. `unicode/tables.go`), finish remaining stdlib slice (`unicode`, `strconv`, `strings`, `bytes`, `sort`, `io`, `fmt`, `go/constant`, `go/version`), and compile official Go `syntax + types2` into a native Kova static archive **`libgantry_gofront.a`** linked directly into `gantry` (100% official Go 1.24–1.28 frontend with zero local `go` binary!).
   - Expand `runtime/` M:N goroutine scheduler (`Runq` + `ChanRing` + `ChanWake` matching the already-proved `protocols.taut` state machines) and concurrent tricolor GC (`GCStw`), while retaining 0 `.c` files.

### 5.2 M2 `purego` -> M3 Pure-Taut `p9kir` (`Plan 9 .s` -> Kova KIR) Architecture

Go's upstream standard library (`crypto/*`, `math`, `bytes`, `internal/bytealg`, `syscall`, `runtime/internal/atomic`) pairs pure-Go fallback files (`*_generic.go` / `//go:build purego`) with hand-written Plan 9 assembly (`*.s`). Gantry decouples bootstrap speed from peak SIMD/syscall performance in two clean phases:

- **Phase 1 — M2 `purego` Bootstrap Path (Active Today)**:
  - `toolchain/buildtags.taut` enables `purego` and `gantry` by default during `//go:build` evaluation, automatically selecting upstream `*_generic.go` / `//go:build purego` implementations across GOROOT without needing a Plan 9 assembler to bootstrap `syntax + types2`, `unicode/utf8`, `internal/byteorder`, `cmp`, `strconv`, or `go/constant`.
  - Guarantees **zero Plan 9 assembly blocker** during M2/M3 stdlib bring-up across all 6 target architectures (`aarch64-macos`, `x86_64-linux`, `aarch64-linux`, `x86_64-windows`, `aarch64-windows`, `wasm32`).
- **Phase 2 — M3 Pure-Taut `p9kir` (`Plan 9 .s` -> Kova KIR Direct Translator)**:
  - A dedicated, formally verified pure-Taut translator (`p9kir/`) lowers Go's Plan 9 assembly (`TEXT ·sym(SB)`, `MOVD`/`ADD`/`EOR`/`CBZ`/NEON/AVX2 vector ops, `RET`) directly into **Kova KIR** — requiring **zero external assembler (`gas`/`clang`/`masm`)**:
    1. **Metaprogrammed Instruction Tables**: Declarative Taut `comptime` + `quote match_arms` + `pack_bits` tables map Go Plan 9 mnemonics (`arm64` & `amd64`) directly onto Kova KIR SSA ops and Kova SIMD/vector target ops (`x64.avx2_*`, `a64.neon_*`).
    2. **Darwin Direct Syscall Lowering (`JMP libc_*` -> Kova `tailcall`)**: On macOS (`darwin/arm64` & `darwin/amd64`), Go's `syscall` Plan 9 stubs (`TEXT ·libc_write_trampoline(SB),NOSPLIT,$0; JMP libc_write(SB)`) lower directly to Kova `tailcall` instructions referencing dynamic `libSystem.B.dylib` symbols (eliminating raw Mach syscall numbers and keeping Apple Silicon binary compatibility 100% compliant).
    3. **Formal Bit-Exact Equivalence (`kova verify-equiv` Alive2 64-Bit Z3 Proofs)**: Every `p9kir`-translated assembly routine (e.g., `bytes.IndexByte`, `crypto/sha256.block`, `math/bits`) is automatically checked bit-for-bit against its upstream `*_generic.go` reference KIR via **Kova's 64-bit `QF_BV` Alive2 Z3 refinement verifier (`kova verify-equiv`)**, failing closed with a concrete bitvector counterexample on any register/flag/overflow discrepancy!

### 5.3 M4 — Wasm32 & Embedded Targets
- Native `wasip1/wasm` compilation via in-process `libkova` (`target_id = 4`) and bare-metal/embedded Go subsets (`riscv32im`, `riscv64gc`, `arm32-thumb2`, `xtensa-esp32s3`) reusing Kova's verified Target Packs and `compiler-rt`.
