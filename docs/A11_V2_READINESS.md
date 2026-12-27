# Gantry `A-11 v2` Readiness Audit (`OPT-06` TargetCaps & `OPT-10` `.kbc` v2 `FACT`)

Read-only audit against `taut-kit@82981278` (`feat/a11-targetcaps-and-kbc-v2-caps`) and `kova` (`c122f6a` + `ceebc90`), specifying the exact cutover contract once `taut-kit` and `kova` merge and `gantry/taut.toml` advances its pinned `taut_kit` revision.

> **Current Status**: Gantry keeps `.kbc` v1 as the default wire output (100% compatible with released `kova v1.4.0`/`v1.5.0`) and `taut.toml` pinned cleanly (`0` local path overrides), while providing **real, byte-exact opt-in `.kbc` v2 `FACT` emission** via `--emit-kbc-v2-facts` / `GANTRY_KBC_V2_FACTS=1` (plus `--emit-kbc <file>`). Certified `BceCert` (`IntRange` + `NoSignedOverflow`), `ProveBceCert` (`IntRange`), and sound MIR arithmetic VRP (`BitAnd`, `LShr`, zero-extended narrow `Load`) facts are extracted, dominator-checked, SHA-256-sealed, encoded into `.kbc` v2 (`ver = 2`, `flags |= 128`, `"FACT"` trailer), and cross-verified in [`backend/kova/kbc_facts_bridge.taut`](../backend/kova/kbc_facts_bridge.taut) and [`tests/a11_v2_facts_test.taut`](../tests/a11_v2_facts_test.taut) (backed by 18 zero-`sorry` Lean 4 theorems in [`proofs/lean4/GantryMetatheory.lean`](../proofs/lean4/GantryMetatheory.lean)).

---

## 1. `OPT-06` — `TargetCaps` & `DEF-295` / `DEF-296` Alignment

### Upstream `taut-kit@82981278` Contract (`kova_sdk/target_caps.taut`, 1,274 LOC)
- **3-Axis Capability Query (`IntrinCapQuery`)**: separates (1) ISA feature bitmask (`TargetFeatureFlags`, `FEAT_*` bits `0..=34`), (2) backend `LoweringPath` (`Native = 0`, `LegalizeKir = 1`, `RejectUnsupported = 2`), and (3) `CostEstimate` (`latency_cycles`, `code_bytes`, `is_in_order`).
- **`DEF-296` Independent x86-64 Bitmanip Bits**: `FEAT_BMI1 = 1 << 11`, `FEAT_POPCNT = 1 << 33`, `FEAT_LZCNT = 1 << 34` are strictly independent (never conflated).
- **`DEF-295` 4-Way FP Separation (`FpContractMode`)**:
  - `StrictSingleRoundingFma = 0` (explicit `INTRIN_FMA` single rounding ONLY — never double-rounded `FMUL + FADD` fallback),
  - `ContractAllowed = 1` (source `FLAG_CONTRACT` authorization — never emitted by Gantry for Go `a*b + c`),
  - `FiniteOnly = 2` (value property — never authorizes contraction),
  - `ErrorBound = 3` (ULP budget — never authorizes contraction).

### Gantry Current State vs Cutover Diff

| Gantry Location | Current (`OPT-06` Adopted) | Upstream Sync Note |
|---|---|---|
| `layout/target_caps.taut` | Canonical 3-axis `TargetCaps` (`TargetFeatureFlags` `FEAT_*` 0..34, `LoweringPath`, `FpContractMode`, `CostEstimate`, `IntrinCapQuery`, `x86_64_v1/v2/v3`) locked verbatim to `taut-kit#35` | Re-export directly from `taut_kit.kova_sdk.TargetCaps` when `taut.toml` bumps `taut_kit` |
| `layout/layout.taut::TargetSpec.has_hw_fma64` | Delegates directly to `self.target_caps().can_lower_strict_fma(64)` (zero duplicated arch switch) | Already delegates via `TargetCaps` |
| `mir/builder_intrinsics.taut` | Queries `target.target_caps()` (`can_lower_intrin_bw`, `can_lower_strict_fma`) for all `OPT-01` (`math.*`) & `OPT-02` (`math/bits.*`) lowerings | Supports explicit `+fma`/`+popcnt`/`+lzcnt`/`+bmi1` via `target_caps_with_features` |
| `backend/kova/kbc_intrin.taut` | Fail-closed validation against `spec.target_caps()` (`E_KBC_DEF295_NO_HW_FMA`, `E_KBC_TARGET_CAP_BIT_INTRIN`, `E_KBC_TARGET_CAP_FP_INTRIN`) | Already unified on `TargetCaps` |
| `backend/kova/kbc_facts_bridge.taut` | `gantry_target_cap_bridge(spec)` delegates directly to `spec.target_caps()` (zero duplicated arch table) | Already unified on `TargetCaps` |

---

## 2. `OPT-10` — Forwarding Verified Go-MIR Facts via `.kbc` v2 `FACT`

### Upstream `taut-kit@82981278` + `kova@ceebc90` Wire Format (`kova_sdk/kbc_facts.taut`, 990 LOC)
- **Header Upgrade**: `.kbc` v1 (`ver = 1`, `flags & 127`) remains 100% default when no facts are attached. When any function carries facts, header upgrades to `ver = 2` (`KBC_VER_V2_VAL = 2`) with `KBC_FLAG_HAS_FACTS = 128` (`bit 7`).
- **Trailer Position & Framing**: Written immediately after the `CABI` trailer at EOF:
  1. `u32_le`: `0x54434146` (`"FACT"` LE)
  2. `u32_le`: `fn_count` (must equal module function count verbatim)
  3. Per function (`0..fn_count`):
     - `u32_le`: `fact_count`
     - Per fact:
       - `4 × u8`: `[target_kind (0=SsaVal, 1=MemRegion), kind (0..=5), evidence_kind (0..=3), pad (0)]`
       - `4 × i32_le`: `[ssa_val, mem_region (-1 for SsaVal), mem_version (0 for SsaVal), valid_bb]`
       - `2 × i64_le`: `[val0, val1]`
       - `text_lp`: non-empty `evidence_tag` or sealed `kbc-cert-sha256:<64-hex>:<origin>`
- **Cryptographic Seal Preimage** (`kbc_fact_compute_cert_hex`):
  `SHA-256(lp("kbc-v2-fact-cert") || lp(fn_name) || u8(target) || u8(kind) || u8(evidence) || 0u8 || i32(ssa_val) || i32(mem_region) || i32(mem_version) || i32(valid_bb) || i64(val0) || i64(val1) || lp(origin))`.

### Certified Go-MIR -> `.kbc` v2 `FACT` Mapping

| Gantry Certified Source (`mir/`) | `.kbc` v2 `ProofFactKind` | Scope (`valid_bb`, `ssa_val`) | Evidence Kind & Origin | Downstream Kova Opt Enabled |
|---|---|---|---|---|
| `f.bce_certs` (`mir/cert.taut::BceCert`) | `IntRange` (`kind = 0`, `[idx_lo, idx_hi]`) | `bb_map[def_bb[idx_vreg]]`, `vmap[idx_vreg]` | `FrontendReceipt` (`"gantry-bce"`) | Kova VRP / trap elimination / unsigned widen folding |
| Counted IV `Add(idx_vreg, ConstInt(step))` with `step > 0 && idx_hi <= INT64_MAX - step` | `NoSignedOverflow` (`kind = 1`, `val0 = 0, val1 = 0`) | `bb_map[def_bb[add_vreg]]`, `vmap[add_vreg]` | `FrontendReceipt` (`"gantry-iv-nsw"`) | Kova overflow-free loop reduction / IV strength reduction (`A-11 v2` Step 2) |
| `f.prove_bce_certs` (`IntervalConstLen`, `MaskedSubSliceConstLen`) | `IntRange` (`kind = 0`, `[idx_lo, idx_hi]`) | `bb_map[guard_bb]`, `vmap[idx_vreg]` | `DomDerived` (`"gantry-prove"`) | Dominator-scoped Kova range propagation |
| Future: `f.esc_certs` / `AllocaProv` non-escaping disjoint allocas | `DisjointRegion` (`kind = 3`, `MemRegion`) | Dominating entry `bb0`, region pair `(rA, rB)` | `FrontendReceipt` (`"gantry-escape"`) | Cross-slot store-to-load forwarding & alias disambiguation |

### Soundness & Fail-Closed Guarantees
1. **Zero Uncertified Emission**: Facts are extracted ONLY from certificates that already passed `MirModule.verify_certs()` (`bce_range_is_safe`, `verify_prove_bce_certs`).
2. **Exact Flat Coordinate Remapping**: Gantry's `encode_mir_func_to_kbc` (`backend/kova/kbc_emit.taut`) already computes dense `bb_map` (RPO + EH-invoke split blocks) and `vmap` (exact flat `KbcFuncEnc.insts` index). Any unmapped/dead/negative vreg or block ID is skipped (never mapped to `0`).
3. **3 Mandatory Negative Controls (`A-11 v2` Step 2)**: Verified in `tests/a11_v2_facts_test.taut`:
   - Missing / empty `evidence_tag` rejected fail-closed (`E_KBC_V2_FACT_EMPTY_TAG`);
   - Stale / out-of-range SSA value or block ID rejected fail-closed (`E_KBC_V2_FACT_BAD_SSA` / `E_KBC_V2_FACT_BAD_BB`);
   - Tampered SHA-256 digest or inverted/widened bounds (`val0 > val1` or `idx_hi` overflow on `Add`) rejected fail-closed (`E_KBC_V2_FACT_TAMPERED` / `E_KBC_V2_FACT_BAD_RANGE`).

---

## 3. Cutover Status & Remaining Upstream Bump Checklist

1. **DONE in Gantry**: `KbcFuncEnc.facts` (`backend/kova/kbc_wire.taut`), live KBC dominator-checked fact extraction from `BceCert`/`ProveBceCert`/MIR VRP (`backend/kova/kbc_emit.taut` + `backend/kova/kbc_facts_bridge.taut`), `.kbc` v2 header (`ver = 2`, `flags |= 128`) + `"FACT"` trailer emission behind opt-in `--emit-kbc-v2-facts` / `GANTRY_KBC_V2_FACTS=1` (`backend/kova/{kbc_wire,kbc_units,driver,graph_cache}.taut`, `cmd/gantry/main.taut`), and full-module byte-exact cross-verifier `parse_and_verify_kbc_v2_module` + positive/negative-control suite (`tests/a11_v2_facts_test.taut`).
2. **After `taut-kit` & `kova` A-11 v2 release**: Bump `taut_kit` git `rev` in `taut.toml` and Kova toolchain pin, replace the mirrored enums/encoder in `backend/kova/kbc_facts_bridge.taut` with direct `ksdk.KbcFact` / `ksdk.TargetCaps` calls, enable `.kbc` v2 by default once minimum supported Kova is v2, and flip `OPT-06` & `OPT-10` in `taut-arena/ADOPTION_MATRIX.md` to `DONE`.
