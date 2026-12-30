/-
  proofs/lean4/GantryRtContractEscapeProofs.lean — Zero-`sorry` Lean 4.36.0 Formal Proofs for
  `gantry#56` P1: Closed-World Multi-Dimensional `rt_symbols` Contract Gate +
  `NoCapture`/`ReadOnly`/`RetAlias`/`DeepNoEscape` Escape Integration.

  Pure Lean 4.36.0 standard library (zero Mathlib, zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `native_decide`), standard axioms `[propext, Classical.choice, Quot.sound]` ONLY:
    1. Closed-world `RtHelperContract` lookup & fail-closed soundness:
       - Every unregistered `gantry_rt_*` fails closed (`unregisteredRtError`, never silently
         downgrades to `General` or trusts `noEscape`/`readOnly`/`noAlloc`/`noSuspend`/`noUnwind`).
       - Well-formedness invariants across the 4 bitmasks & 4 effect flags:
         `readOnly ⊆ noEscape`, `readOnly ∩ retAlias = ∅`,
         `deepNoEscape ⊆ noEscape`, `deepNoEscape ∩ retAlias = ∅`,
         `noAlloc → noSafepoint`.
    2. Bidirectional compiled-KIR contract audit soundness (`tools/check_pins/rt_coloring.taut`):
       - Rejects any `@gantry_rt_*` exported in compiled runtime KIR absent from `mir/rt_symbols.taut`.
       - Soundly enforces `noAlloc`, `noSafepoint`, `noSuspend`, and `noUnwind` against transitive
         KIR call-graph reachability, with negative controls for every false-claim bug class.
    3. Operational memory-safety soundness of `NoEscape`/`ReadOnly`/`RetAlias`/`DeepNoEscape`
       propagation in `mir/opt_escape.taut`, `mir/opt_ssa_cfg.taut`, `mir/opt_inline_fwd.taut`,
       and `mir/opt_param_copy.taut`, plus explicit negative counterexamples proving memory
       unsafety if `retAlias` is ignored, if an escaping store is misclassified `NoEscape`,
       if a shallow-copying helper is trusted on a `container_owner`, or if a mutating helper
       is marked `ReadOnly`.
    4. Concrete contract well-formedness & bitmask proofs for audited Gantry runtime helpers.
-/

namespace GantryRtContractEscapeProofs

-- ============================================================================
-- 1. Multi-Dimensional `RtHelperContract` & Closed-World Lookup Soundness
-- ============================================================================

/-- Bit test `bit i` of a 32-bit parameter contract mask (`0 <= i < 32`). -/
def maskHasBit (mask : Nat) (i : Nat) : Bool :=
  i < 32 && ((mask / (2 ^ i)) % 2 == 1)

/-- Multi-dimensional contract for a registered Gantry runtime helper (`mir/rt_symbols.taut`). -/
structure RtContract where
  noEscapeMask     : Nat
  readOnlyMask     : Nat
  retAliasMask     : Nat
  deepNoEscapeMask : Nat
  noAlloc          : Bool
  noSuspend        : Bool
  noUnwind         : Bool
  noSafepoint      : Bool
  deriving DecidableEq

/-- Conservative fail-closed contract: zero trusted parameter masks, all effects assumed possible. -/
def conservativeContract : RtContract :=
  { noEscapeMask := 0
    readOnlyMask := 0
    retAliasMask := 0
    deepNoEscapeMask := 0
    noAlloc := false
    noSuspend := false
    noUnwind := false
    noSafepoint := false }

/-- Closed-world lookup outcome for a call target symbol. -/
inductive RtLookupOutcome where
  | found (c : RtContract)
  | userOrForeign
  | unregisteredRtError
  deriving DecidableEq

/-- Fail-closed closed-world runtime lookup (`mir/rt_symbols.taut::try_lookup_rt_helper_contract`). -/
def lookupRtContractClosed (isGantryRt : Bool) (entry : Option RtContract) : RtLookupOutcome :=
  if isGantryRt then
    match entry with
    | some c => .found c
    | none   => .unregisteredRtError
  else
    match entry with
    | some c => .found c
    | none   => .userOrForeign

/-- Effective contract used by optimization passes (fail-closed conservative on `none`/error). -/
def effectiveContract (out : RtLookupOutcome) : RtContract :=
  match out with
  | .found c => c
  | .userOrForeign => conservativeContract
  | .unregisteredRtError => conservativeContract

/-- Gate verdict for `verify_rt_symbols_closed` (`Err` iff `.unregisteredRtError`). -/
def closedWorldGateOk (out : RtLookupOutcome) : Bool :=
  match out with
  | .unregisteredRtError => false
  | _ => true

/-- Structural well-formedness of an `RtContract` across all 32 parameter slots & 4 effect flags. -/
def rtContractWf (c : RtContract) : Prop :=
  (∀ i, maskHasBit c.readOnlyMask i = true → maskHasBit c.noEscapeMask i = true) ∧
  (∀ i, maskHasBit c.readOnlyMask i = true → maskHasBit c.retAliasMask i = false) ∧
  (∀ i, maskHasBit c.deepNoEscapeMask i = true → maskHasBit c.noEscapeMask i = true) ∧
  (∀ i, maskHasBit c.deepNoEscapeMask i = true → maskHasBit c.retAliasMask i = false) ∧
  (c.noAlloc = true → c.noSafepoint = true)

/-- Executable bounded well-formedness checker (`0 <= i < 32`) matching `audit_rt_contracts_consistency`. -/
def rtContractWfCheck (c : RtContract) : Bool :=
  (c.readOnlyMask &&& c.noEscapeMask == c.readOnlyMask) &&
  (c.readOnlyMask &&& c.retAliasMask == 0) &&
  (c.deepNoEscapeMask &&& c.noEscapeMask == c.deepNoEscapeMask) &&
  (c.deepNoEscapeMask &&& c.retAliasMask == 0) &&
  (!c.noAlloc || c.noSafepoint)

theorem rt_mask_oob_always_false (mask i : Nat) (h : i ≥ 32) :
    maskHasBit mask i = false := by
  unfold maskHasBit
  have hnot : ¬ (i < 32) := by omega
  simp [hnot]

theorem rt_mask_zero_always_false (i : Nat) :
    maskHasBit 0 i = false := by
  unfold maskHasBit
  simp

theorem rt_contract_unregistered_gantry_rt_fails_closed :
    lookupRtContractClosed true none = .unregisteredRtError ∧
    closedWorldGateOk (lookupRtContractClosed true none) = false := by
  decide

theorem rt_contract_unregistered_denies_all_optimizations (i : Nat) :
    let eff := effectiveContract (lookupRtContractClosed true none)
    maskHasBit eff.noEscapeMask i = false ∧
    maskHasBit eff.readOnlyMask i = false ∧
    maskHasBit eff.retAliasMask i = false ∧
    maskHasBit eff.deepNoEscapeMask i = false ∧
    eff.noAlloc = false ∧
    eff.noSuspend = false ∧
    eff.noUnwind = false ∧
    eff.noSafepoint = false := by
  refine ⟨rt_mask_zero_always_false i, rt_mask_zero_always_false i,
          rt_mask_zero_always_false i, rt_mask_zero_always_false i,
          rfl, rfl, rfl, rfl⟩

theorem rt_contract_registered_returns_found (c : RtContract) :
    lookupRtContractClosed true (some c) = .found c ∧
    closedWorldGateOk (lookupRtContractClosed true (some c)) = true := by
  simp [lookupRtContractClosed, closedWorldGateOk]

theorem rt_contract_non_rt_never_unregistered_err (entry : Option RtContract) :
    lookupRtContractClosed false entry ≠ .unregisteredRtError ∧
    closedWorldGateOk (lookupRtContractClosed false entry) = true := by
  cases entry <;> simp [lookupRtContractClosed, closedWorldGateOk]

theorem rt_contract_conservative_is_wf :
    rtContractWf conservativeContract := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i h; simp [conservativeContract, maskHasBit] at h
  · intro i h; simp [conservativeContract, maskHasBit] at h
  · intro i h; simp [conservativeContract, maskHasBit] at h
  · intro i h; simp [conservativeContract, maskHasBit] at h
  · intro h; cases h

theorem rt_contract_wf_readonly_implies_noescape (c : RtContract) (hwf : rtContractWf c)
    (i : Nat) (hro : maskHasBit c.readOnlyMask i = true) :
    maskHasBit c.noEscapeMask i = true :=
  hwf.1 i hro

theorem rt_contract_wf_readonly_implies_not_retalias (c : RtContract) (hwf : rtContractWf c)
    (i : Nat) (hro : maskHasBit c.readOnlyMask i = true) :
    maskHasBit c.retAliasMask i = false :=
  hwf.2.1 i hro

theorem rt_contract_wf_deep_implies_noescape (c : RtContract) (hwf : rtContractWf c)
    (i : Nat) (hd : maskHasBit c.deepNoEscapeMask i = true) :
    maskHasBit c.noEscapeMask i = true :=
  hwf.2.2.1 i hd

theorem rt_contract_wf_deep_implies_not_retalias (c : RtContract) (hwf : rtContractWf c)
    (i : Nat) (hd : maskHasBit c.deepNoEscapeMask i = true) :
    maskHasBit c.retAliasMask i = false :=
  hwf.2.2.2.1 i hd

theorem rt_contract_wf_noalloc_implies_nosafepoint (c : RtContract) (hwf : rtContractWf c)
    (hna : c.noAlloc = true) :
    c.noSafepoint = true :=
  hwf.2.2.2.2 hna

/-- Negative Control 1: Claiming `noAlloc = true` with `noSafepoint = false` violates `rtContractWf`! -/
theorem neg_ctrl_noalloc_without_nosafepoint_illformed :
    ¬ rtContractWf { conservativeContract with noAlloc := true, noSafepoint := false } := by
  intro h
  have hsp := h.2.2.2.2 rfl
  cases hsp

/-- Negative Control 2: Claiming `readOnly` on a parameter that is NOT `noEscape` violates `rtContractWf`! -/
theorem neg_ctrl_readonly_without_noescape_illformed :
    ¬ rtContractWf { conservativeContract with readOnlyMask := 1, noEscapeMask := 0 } := by
  intro h
  have hne := h.1 0 (by decide)
  cases hne

/-- Negative Control 3: Claiming `readOnly` on a parameter that aliases the return value violates `rtContractWf`! -/
theorem neg_ctrl_readonly_with_retalias_illformed :
    ¬ rtContractWf { conservativeContract with noEscapeMask := 1, readOnlyMask := 1, retAliasMask := 1 } := by
  intro h
  have hna := h.2.1 0 (by decide)
  cases hna

/-- Negative Control 4: Claiming `deepNoEscape` on a parameter that aliases the return value violates `rtContractWf`! -/
theorem neg_ctrl_deep_with_retalias_illformed :
    ¬ rtContractWf { conservativeContract with noEscapeMask := 2, deepNoEscapeMask := 2, retAliasMask := 2 } := by
  intro h
  have hna := h.2.2.2.1 1 (by decide)
  cases hna

-- ============================================================================
-- 2. Bidirectional Compiled-KIR Contract Audit Soundness (`rt_coloring.taut`)
-- ============================================================================

/-- Transitive effect summary extracted from compiled runtime KIR (`build/gantry_rt.kir`). -/
structure KirEffectSummary where
  definedInKir         : Bool
  registeredInTable    : Bool
  reachesGcCollect     : Bool
  reachesGcAlloc       : Bool
  reachesGcAllocNogc   : Bool
  reachesSuspend       : Bool
  reachesUnwind        : Bool
  reachesIndirect      : Bool
  deriving DecidableEq

/-- Bidirectional KIR contract verifier (`tools/check_pins/rt_coloring.taut::audit_rt_contracts_against_kir`). -/
def auditContractAgainstKir (c : RtContract) (k : KirEffectSummary) : Bool :=
  (!k.definedInKir || k.registeredInTable) &&
  (!c.noAlloc || (!k.reachesGcAlloc && !k.reachesGcAllocNogc && !k.reachesGcCollect)) &&
  (!c.noSafepoint || (!k.reachesGcCollect && !k.reachesIndirect)) &&
  (!c.noSuspend || !k.reachesSuspend) &&
  (!c.noUnwind || !k.reachesUnwind)

theorem kir_audit_rejects_unregistered_export (c : RtContract) (k : KirEffectSummary)
    (hdef : k.definedInKir = true) (hunreg : k.registeredInTable = false) :
    auditContractAgainstKir c k = false := by
  simp [auditContractAgainstKir, hdef, hunreg]

theorem kir_audit_sound_no_alloc (c : RtContract) (k : KirEffectSummary)
    (hok : auditContractAgainstKir c k = true) (hna : c.noAlloc = true) :
    k.reachesGcAlloc = false ∧ k.reachesGcAllocNogc = false ∧ k.reachesGcCollect = false := by
  unfold auditContractAgainstKir at hok
  simp [hna] at hok
  exact ⟨hok.1.1.1.2.1.1, hok.1.1.1.2.1.2, hok.1.1.1.2.2⟩

theorem kir_audit_sound_no_safepoint (c : RtContract) (k : KirEffectSummary)
    (hok : auditContractAgainstKir c k = true) (hnsp : c.noSafepoint = true) :
    k.reachesGcCollect = false ∧ k.reachesIndirect = false := by
  unfold auditContractAgainstKir at hok
  simp [hnsp] at hok
  exact hok.1.1.2

theorem kir_audit_sound_no_suspend (c : RtContract) (k : KirEffectSummary)
    (hok : auditContractAgainstKir c k = true) (hns : c.noSuspend = true) :
    k.reachesSuspend = false := by
  unfold auditContractAgainstKir at hok
  simp [hns] at hok
  exact hok.1.2

theorem kir_audit_sound_no_unwind (c : RtContract) (k : KirEffectSummary)
    (hok : auditContractAgainstKir c k = true) (hnu : c.noUnwind = true) :
    k.reachesUnwind = false := by
  unfold auditContractAgainstKir at hok
  simp [hnu] at hok
  exact hok.2

/-- Negative Control 5: Claiming `noAlloc = true` on a helper that reaches `gc_alloc` MUST fail! -/
theorem neg_ctrl_kir_audit_catches_false_no_alloc :
    auditContractAgainstKir
      { conservativeContract with noAlloc := true, noSafepoint := true }
      { definedInKir := true, registeredInTable := true, reachesGcCollect := false,
        reachesGcAlloc := true, reachesGcAllocNogc := false, reachesSuspend := false,
        reachesUnwind := false, reachesIndirect := false } = false := by
  decide

/-- Negative Control 6: Claiming `noUnwind = true` on a helper reaching `_Unwind_RaiseException`
    (the exact `sync_map_load` bug class!) MUST fail! -/
theorem neg_ctrl_kir_audit_catches_false_no_unwind :
    auditContractAgainstKir
      { conservativeContract with noUnwind := true }
      { definedInKir := true, registeredInTable := true, reachesGcCollect := false,
        reachesGcAlloc := false, reachesGcAllocNogc := false, reachesSuspend := false,
        reachesUnwind := true, reachesIndirect := false } = false := by
  decide

/-- Negative Control 7: Claiming `noSuspend = true` on a blocking helper
    (the exact `sync_once_begin` / `tcp_poll` bug class!) MUST fail! -/
theorem neg_ctrl_kir_audit_catches_false_no_suspend :
    auditContractAgainstKir
      { conservativeContract with noSuspend := true }
      { definedInKir := true, registeredInTable := true, reachesGcCollect := false,
        reachesGcAlloc := false, reachesGcAllocNogc := false, reachesSuspend := true,
        reachesUnwind := false, reachesIndirect := false } = false := by
  decide

/-- Negative Control 8: Claiming `noSafepoint = true` on a GC-collecting helper MUST fail! -/
theorem neg_ctrl_kir_audit_catches_false_no_safepoint :
    auditContractAgainstKir
      { conservativeContract with noSafepoint := true }
      { definedInKir := true, registeredInTable := true, reachesGcCollect := true,
        reachesGcAlloc := false, reachesGcAllocNogc := false, reachesSuspend := false,
        reachesUnwind := false, reachesIndirect := false } = false := by
  decide

-- ============================================================================
-- 3. Operational Memory-Safety Soundness of Escape & ReadOnly Promotion
-- ============================================================================

/-- Concrete runtime effect of a helper call on a local candidate pointer `p` passed at arg `i`. -/
structure CallParamBehavior where
  storesPtrToHeapOrGlobal : Bool
  returnsAliasToPtr       : Bool
  mutatesPointee          : Bool
  leaksInnerPtrFromSlot   : Bool
  deriving DecidableEq

/-- Ground-truth contract soundness predicate linking an `RtContract` at arg `i` to actual runtime behavior. -/
def contractSoundForParam (c : RtContract) (i : Nat) (b : CallParamBehavior) : Prop :=
  (maskHasBit c.noEscapeMask i = true → b.storesPtrToHeapOrGlobal = false) ∧
  (maskHasBit c.retAliasMask i = false → b.returnsAliasToPtr = false) ∧
  (maskHasBit c.readOnlyMask i = true →
      b.mutatesPointee = false ∧ b.storesPtrToHeapOrGlobal = false ∧ b.returnsAliasToPtr = false) ∧
  (maskHasBit c.deepNoEscapeMask i = true →
      b.storesPtrToHeapOrGlobal = false ∧ b.returnsAliasToPtr = false ∧ b.leaksInnerPtrFromSlot = false)

/-- Direct-pointer escape check in `mir/opt_escape.taut` (`owner[avi] == o`).
    When `retAlias` is set, the call result `owner[call_inst]` inherits `o`, so `o` stays
    non-escaping iff `noEscape` holds AND (`!retAlias || !retEscapesAfterCall`). -/
def directCallPromotable (c : RtContract) (i : Nat) (retEscapesAfterCall : Bool) : Bool :=
  maskHasBit c.noEscapeMask i && (!maskHasBit c.retAliasMask i || !retEscapesAfterCall)

/-- Memory-safety hazard: a stack-promoted allocation `p` dangles after return iff the callee
    stored `p` into heap/globals OR returned an alias to `p` that subsequently escaped. -/
def directPtrDangles (b : CallParamBehavior) (retEscapesAfterCall : Bool) : Bool :=
  b.storesPtrToHeapOrGlobal || (b.returnsAliasToPtr && retEscapesAfterCall)

theorem escape_direct_call_preserves_memory_safety
    (c : RtContract) (i : Nat) (b : CallParamBehavior) (retEsc : Bool)
    (hsound : contractSoundForParam c i b)
    (hprom : directCallPromotable c i retEsc = true) :
    directPtrDangles b retEsc = false := by
  unfold directCallPromotable at hprom
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hprom
  rcases hprom with ⟨hne, hret⟩
  have hno_heap : b.storesPtrToHeapOrGlobal = false := hsound.1 hne
  unfold directPtrDangles
  rw [hno_heap, Bool.false_or]
  cases hret with
  | inl hnot_ra =>
      have hno_alias : b.returnsAliasToPtr = false := hsound.2.1 hnot_ra
      simp [hno_alias]
  | inr hnot_esc =>
      simp [hnot_esc]

theorem escape_ret_alias_propagates_to_caller (c : RtContract) (i : Nat)
    (hra : maskHasBit c.retAliasMask i = true) :
    directCallPromotable c i true = false := by
  unfold directCallPromotable
  simp [hra]

theorem escape_ret_alias_local_use_still_safe (c : RtContract) (i : Nat)
    (hne : maskHasBit c.noEscapeMask i = true) :
    directCallPromotable c i false = true := by
  unfold directCallPromotable
  simp [hne]

/-- Return-alias provenance merge on `owner[call_inst]` (`mir/opt_escape.taut`):
    - `none` + `o` -> `single o`
    - `single o1` + `o2` with `o1 = o2` -> `single o1`
    - `single o1` + `o2` with `o1 ≠ o2` -> `conflict` (BOTH `o1` and `o2` marked escaped fail-closed!). -/
inductive RetOwnerState where
  | empty
  | single (cand : Nat)
  | conflict
  deriving DecidableEq

def mergeRetOwner (cur : RetOwnerState) (cand : Nat) : RetOwnerState :=
  match cur with
  | .empty => .single cand
  | .single prev => if prev == cand then .single prev else .conflict
  | .conflict => .conflict

theorem ret_owner_merge_same_idempotent (c : Nat) :
    mergeRetOwner (.single c) c = .single c := by
  simp [mergeRetOwner]

theorem ret_owner_merge_distinct_conflicts (c1 c2 : Nat) (h : c1 ≠ c2) :
    mergeRetOwner (.single c1) c2 = .conflict := by
  unfold mergeRetOwner
  have hbeq : (c1 == c2) = false := beq_false_of_ne h
  simp [hbeq]

theorem ret_owner_conflict_absorbing (c : Nat) :
    mergeRetOwner .conflict c = .conflict := rfl

/-- Container-pointer escape check in `mir/opt_escape.taut` (`container_owner[avi] == o`):
    passing a local `Alloca` holding pointer `p` at arg `i` is safe ONLY under `deepNoEscapeMask`
    (never under shallow `noEscapeMask` alone!). -/
def containerCallPromotable (c : RtContract) (i : Nat) : Bool :=
  maskHasBit c.deepNoEscapeMask i

def containerInnerPtrDangles (b : CallParamBehavior) (retEscapesAfterCall : Bool) : Bool :=
  b.storesPtrToHeapOrGlobal || (b.returnsAliasToPtr && retEscapesAfterCall) || b.leaksInnerPtrFromSlot

theorem escape_container_deep_no_escape_sound
    (c : RtContract) (i : Nat) (b : CallParamBehavior) (retEsc : Bool)
    (hsound : contractSoundForParam c i b)
    (hprom : containerCallPromotable c i = true) :
    containerInnerPtrDangles b retEsc = false := by
  unfold containerCallPromotable at hprom
  have ⟨h1, h2, h3⟩ := hsound.2.2.2 hprom
  simp [containerInnerPtrDangles, h1, h2, h3]

/-- Load-forwarding / SROA value preservation across a `ReadOnly` runtime helper call
    (`mir/opt_ssa_cfg.taut`, `mir/opt_inline_fwd.taut`, `mir/opt_param_copy.taut`). -/
def slotValueAfterCall (oldVal newVal : Int) (b : CallParamBehavior) : Int :=
  if b.mutatesPointee then newVal else oldVal

theorem readonly_call_preserves_slot_value
    (c : RtContract) (i : Nat) (b : CallParamBehavior) (oldVal newVal : Int)
    (hsound : contractSoundForParam c i b)
    (hro : maskHasBit c.readOnlyMask i = true) :
    slotValueAfterCall oldVal newVal b = oldVal ∧
    b.storesPtrToHeapOrGlobal = false ∧
    b.returnsAliasToPtr = false := by
  have ⟨hm, hs, hr⟩ := hsound.2.2.1 hro
  exact ⟨by simp [slotValueAfterCall, hm], hs, hr⟩

/-- Combined user + runtime `ReadOnly` mask query (`ro_params | rt_helper_readonly_param_mask`). -/
def effReadOnlyArg (userRoMask rtRoMask i : Nat) : Bool :=
  (i < 62 && ((userRoMask / (2 ^ i)) % 2 == 1)) || maskHasBit rtRoMask i

theorem eff_readonly_zero_masks_reject_all (i : Nat) :
    effReadOnlyArg 0 0 i = false := by
  unfold effReadOnlyArg maskHasBit
  simp

theorem eff_readonly_rt_bit_activates (userRoMask rtRoMask i : Nat)
    (hrt : maskHasBit rtRoMask i = true) :
    effReadOnlyArg userRoMask rtRoMask i = true := by
  unfold effReadOnlyArg
  simp [hrt]

/-- Negative Control 9: Ignoring `retAliasMask` on a returning-alias helper (e.g. `map_init_stack`)
    promotes a local whose returned alias escapes -> DANGLING STACK POINTER! -/
theorem neg_ctrl_ignoring_ret_alias_causes_dangling_stack_ptr :
    let c : RtContract := { conservativeContract with noEscapeMask := 2, retAliasMask := 2 }
    let b : CallParamBehavior :=
      { storesPtrToHeapOrGlobal := false, returnsAliasToPtr := true,
        mutatesPointee := true, leaksInnerPtrFromSlot := false }
    contractSoundForParam c 1 b ∧
    maskHasBit c.noEscapeMask 1 = true ∧
    directPtrDangles b true = true ∧
    directCallPromotable c 1 true = false := by
  refine ⟨?_, by decide, rfl, by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _; rfl
  · intro h; cases (by decide : maskHasBit 2 1 = true).symm.trans h
  · intro h; cases h
  · intro h; cases h

/-- Negative Control 10: Misclassifying a heap-storing helper (e.g. `map_set`/`go_spawn`) as
    `noEscape` violates `contractSoundForParam` AND produces a dangling stack pointer! -/
theorem neg_ctrl_misclassified_store_to_heap_unsound :
    let c : RtContract := { conservativeContract with noEscapeMask := 1 }
    let b : CallParamBehavior :=
      { storesPtrToHeapOrGlobal := true, returnsAliasToPtr := false,
        mutatesPointee := false, leaksInnerPtrFromSlot := false }
    ¬ contractSoundForParam c 0 b ∧
    directPtrDangles b false = true := by
  refine ⟨?_, rfl⟩
  intro h
  have := h.1 (by decide)
  cases this

/-- Negative Control 11: Trusting shallow `noEscapeMask` on a `container_owner` passed to a
    word-copying helper (`copy_bytes`/`chan_send`/`gc_slice_grow`) leaks the inner pointer! -/
theorem neg_ctrl_container_shallow_copy_leaks_inner_ptr :
    let c : RtContract := { conservativeContract with noEscapeMask := 2, deepNoEscapeMask := 0 }
    let b : CallParamBehavior :=
      { storesPtrToHeapOrGlobal := false, returnsAliasToPtr := false,
        mutatesPointee := false, leaksInnerPtrFromSlot := true }
    contractSoundForParam c 1 b ∧
    maskHasBit c.noEscapeMask 1 = true ∧
    containerInnerPtrDangles b false = true ∧
    containerCallPromotable c 1 = false := by
  refine ⟨?_, by decide, rfl, by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _; rfl
  · intro _; rfl
  · intro h; cases h
  · intro h; cases h

/-- Negative Control 12: Marking a mutating helper (`zero_bytes` arg 0 or `map_iter_next` arg 0)
    as `ReadOnly` violates `contractSoundForParam` AND corrupts load-forwarded values (`42 ≠ 0`)! -/
theorem neg_ctrl_mutating_helper_marked_readonly_unsound :
    let c : RtContract := { conservativeContract with noEscapeMask := 1, readOnlyMask := 1 }
    let b : CallParamBehavior :=
      { storesPtrToHeapOrGlobal := false, returnsAliasToPtr := false,
        mutatesPointee := true, leaksInnerPtrFromSlot := false }
    ¬ contractSoundForParam c 0 b ∧
    slotValueAfterCall 42 0 b ≠ 42 := by
  refine ⟨?_, by decide⟩
  intro h
  have := (h.2.2.1 (by decide)).1
  cases this

-- ============================================================================
-- 4. Concrete Bitmask & Well-Formedness Proofs for Key Audited Runtime Helpers
-- ============================================================================

def contractStrEq : RtContract :=
  { noEscapeMask := 5, readOnlyMask := 5, retAliasMask := 0, deepNoEscapeMask := 5,
    noAlloc := true, noSuspend := true, noUnwind := true, noSafepoint := true }

def contractZeroBytes : RtContract :=
  { noEscapeMask := 1, readOnlyMask := 0, retAliasMask := 0, deepNoEscapeMask := 0,
    noAlloc := true, noSuspend := true, noUnwind := true, noSafepoint := true }

def contractCopyBytes : RtContract :=
  { noEscapeMask := 3, readOnlyMask := 2, retAliasMask := 0, deepNoEscapeMask := 0,
    noAlloc := true, noSuspend := true, noUnwind := true, noSafepoint := true }

def contractSliceCopy : RtContract :=
  { noEscapeMask := 5, readOnlyMask := 4, retAliasMask := 0, deepNoEscapeMask := 0,
    noAlloc := true, noSuspend := true, noUnwind := true, noSafepoint := true }

def contractMapGet : RtContract :=
  { noEscapeMask := 11, readOnlyMask := 3, retAliasMask := 0, deepNoEscapeMask := 3,
    noAlloc := true, noSuspend := true, noUnwind := true, noSafepoint := true }

def contractMapInitStack : RtContract :=
  { noEscapeMask := 2, readOnlyMask := 0, retAliasMask := 2, deepNoEscapeMask := 0,
    noAlloc := true, noSuspend := true, noUnwind := true, noSafepoint := true }

def contractSliceGrow : RtContract :=
  { noEscapeMask := 32, readOnlyMask := 0, retAliasMask := 1, deepNoEscapeMask := 0,
    noAlloc := false, noSuspend := true, noUnwind := true, noSafepoint := false }

def contractUtf8DecodeRune : RtContract :=
  { noEscapeMask := 9, readOnlyMask := 1, retAliasMask := 0, deepNoEscapeMask := 1,
    noAlloc := true, noSuspend := true, noUnwind := true, noSafepoint := true }

def contractGcStrConcat : RtContract :=
  { noEscapeMask := 14, readOnlyMask := 6, retAliasMask := 0, deepNoEscapeMask := 6,
    noAlloc := false, noSuspend := true, noUnwind := true, noSafepoint := false }

def contractDeepEqual : RtContract :=
  { noEscapeMask := 6, readOnlyMask := 6, retAliasMask := 0, deepNoEscapeMask := 6,
    noAlloc := false, noSuspend := true, noUnwind := false, noSafepoint := false }

def contractMapIterNext : RtContract :=
  { noEscapeMask := 13, readOnlyMask := 0, retAliasMask := 0, deepNoEscapeMask := 0,
    noAlloc := true, noSuspend := true, noUnwind := true, noSafepoint := true }

def contractChanSend : RtContract :=
  { noEscapeMask := 2, readOnlyMask := 2, retAliasMask := 0, deepNoEscapeMask := 0,
    noAlloc := false, noSuspend := false, noUnwind := false, noSafepoint := false }

theorem concrete_contracts_wf_check_all_pass :
    rtContractWfCheck conservativeContract = true ∧
    rtContractWfCheck contractStrEq = true ∧
    rtContractWfCheck contractZeroBytes = true ∧
    rtContractWfCheck contractCopyBytes = true ∧
    rtContractWfCheck contractSliceCopy = true ∧
    rtContractWfCheck contractMapGet = true ∧
    rtContractWfCheck contractMapInitStack = true ∧
    rtContractWfCheck contractSliceGrow = true ∧
    rtContractWfCheck contractUtf8DecodeRune = true ∧
    rtContractWfCheck contractGcStrConcat = true ∧
    rtContractWfCheck contractDeepEqual = true ∧
    rtContractWfCheck contractMapIterNext = true ∧
    rtContractWfCheck contractChanSend = true := by
  decide

theorem concrete_str_eq_bits :
    maskHasBit contractStrEq.noEscapeMask 0 = true ∧
    maskHasBit contractStrEq.noEscapeMask 2 = true ∧
    maskHasBit contractStrEq.readOnlyMask 0 = true ∧
    maskHasBit contractStrEq.readOnlyMask 2 = true ∧
    maskHasBit contractStrEq.deepNoEscapeMask 0 = true ∧
    maskHasBit contractStrEq.deepNoEscapeMask 2 = true ∧
    maskHasBit contractStrEq.retAliasMask 0 = false ∧
    maskHasBit contractStrEq.retAliasMask 2 = false := by
  decide

theorem concrete_map_get_bits :
    maskHasBit contractMapGet.noEscapeMask 0 = true ∧
    maskHasBit contractMapGet.noEscapeMask 1 = true ∧
    maskHasBit contractMapGet.noEscapeMask 3 = true ∧
    maskHasBit contractMapGet.readOnlyMask 0 = true ∧
    maskHasBit contractMapGet.readOnlyMask 1 = true ∧
    maskHasBit contractMapGet.readOnlyMask 3 = false ∧
    maskHasBit contractMapGet.deepNoEscapeMask 1 = true ∧
    maskHasBit contractMapGet.deepNoEscapeMask 3 = false := by
  decide

theorem concrete_copy_bytes_bits :
    maskHasBit contractCopyBytes.noEscapeMask 0 = true ∧
    maskHasBit contractCopyBytes.noEscapeMask 1 = true ∧
    maskHasBit contractCopyBytes.readOnlyMask 0 = false ∧
    maskHasBit contractCopyBytes.readOnlyMask 1 = true ∧
    maskHasBit contractCopyBytes.deepNoEscapeMask 1 = false := by
  decide

theorem concrete_map_init_stack_ret_alias :
    maskHasBit contractMapInitStack.noEscapeMask 1 = true ∧
    maskHasBit contractMapInitStack.retAliasMask 1 = true ∧
    directCallPromotable contractMapInitStack 1 false = true ∧
    directCallPromotable contractMapInitStack 1 true = false := by
  decide

theorem concrete_slice_grow_old_escapes_out_noescape :
    maskHasBit contractSliceGrow.noEscapeMask 0 = false ∧
    maskHasBit contractSliceGrow.retAliasMask 0 = true ∧
    maskHasBit contractSliceGrow.noEscapeMask 5 = true ∧
    maskHasBit contractSliceGrow.readOnlyMask 5 = false ∧
    directCallPromotable contractSliceGrow 0 false = false ∧
    directCallPromotable contractSliceGrow 5 true = true := by
  decide

theorem concrete_utf8_decode_rune_bits :
    maskHasBit contractUtf8DecodeRune.noEscapeMask 0 = true ∧
    maskHasBit contractUtf8DecodeRune.noEscapeMask 3 = true ∧
    maskHasBit contractUtf8DecodeRune.readOnlyMask 0 = true ∧
    maskHasBit contractUtf8DecodeRune.readOnlyMask 3 = false ∧
    maskHasBit contractUtf8DecodeRune.deepNoEscapeMask 0 = true := by
  decide

theorem concrete_gc_str_concat_bits :
    maskHasBit contractGcStrConcat.noEscapeMask 1 = true ∧
    maskHasBit contractGcStrConcat.noEscapeMask 2 = true ∧
    maskHasBit contractGcStrConcat.noEscapeMask 3 = true ∧
    maskHasBit contractGcStrConcat.readOnlyMask 1 = true ∧
    maskHasBit contractGcStrConcat.readOnlyMask 2 = true ∧
    maskHasBit contractGcStrConcat.readOnlyMask 3 = false ∧
    maskHasBit contractGcStrConcat.deepNoEscapeMask 1 = true ∧
    maskHasBit contractGcStrConcat.deepNoEscapeMask 2 = true := by
  decide

-- ============================================================================
-- 5. Axiom Audit (`[propext, Classical.choice, Quot.sound]` ONLY — ZERO `sorry`)
-- ============================================================================

#print axioms rt_mask_oob_always_false
#print axioms rt_mask_zero_always_false
#print axioms rt_contract_unregistered_gantry_rt_fails_closed
#print axioms rt_contract_unregistered_denies_all_optimizations
#print axioms rt_contract_registered_returns_found
#print axioms rt_contract_non_rt_never_unregistered_err
#print axioms rt_contract_conservative_is_wf
#print axioms rt_contract_wf_readonly_implies_noescape
#print axioms rt_contract_wf_readonly_implies_not_retalias
#print axioms rt_contract_wf_deep_implies_noescape
#print axioms rt_contract_wf_deep_implies_not_retalias
#print axioms rt_contract_wf_noalloc_implies_nosafepoint
#print axioms neg_ctrl_noalloc_without_nosafepoint_illformed
#print axioms neg_ctrl_readonly_without_noescape_illformed
#print axioms neg_ctrl_readonly_with_retalias_illformed
#print axioms neg_ctrl_deep_with_retalias_illformed
#print axioms kir_audit_rejects_unregistered_export
#print axioms kir_audit_sound_no_alloc
#print axioms kir_audit_sound_no_safepoint
#print axioms kir_audit_sound_no_suspend
#print axioms kir_audit_sound_no_unwind
#print axioms neg_ctrl_kir_audit_catches_false_no_alloc
#print axioms neg_ctrl_kir_audit_catches_false_no_unwind
#print axioms neg_ctrl_kir_audit_catches_false_no_suspend
#print axioms neg_ctrl_kir_audit_catches_false_no_safepoint
#print axioms escape_direct_call_preserves_memory_safety
#print axioms escape_ret_alias_propagates_to_caller
#print axioms escape_ret_alias_local_use_still_safe
#print axioms ret_owner_merge_same_idempotent
#print axioms ret_owner_merge_distinct_conflicts
#print axioms ret_owner_conflict_absorbing
#print axioms escape_container_deep_no_escape_sound
#print axioms readonly_call_preserves_slot_value
#print axioms eff_readonly_zero_masks_reject_all
#print axioms eff_readonly_rt_bit_activates
#print axioms neg_ctrl_ignoring_ret_alias_causes_dangling_stack_ptr
#print axioms neg_ctrl_misclassified_store_to_heap_unsound
#print axioms neg_ctrl_container_shallow_copy_leaks_inner_ptr
#print axioms neg_ctrl_mutating_helper_marked_readonly_unsound
#print axioms concrete_contracts_wf_check_all_pass
#print axioms concrete_str_eq_bits
#print axioms concrete_map_get_bits
#print axioms concrete_copy_bytes_bits
#print axioms concrete_map_init_stack_ret_alias
#print axioms concrete_slice_grow_old_escapes_out_noescape
#print axioms concrete_utf8_decode_rune_bits
#print axioms concrete_gc_str_concat_bits

end GantryRtContractEscapeProofs

open GantryRtContractEscapeProofs
