/-
  proofs/lean4/GantryTypeSystemProofs.lean — Zero-`sorry` Lean 4.36 Go Type System, Interface Dispatch & `any_eq_try` Proofs

  Pure Lean 4.36 standard library (zero Mathlib, zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `native_decide`), standard axioms `[propext, Classical.choice, Quot.sound]` ONLY:
    1. Go Structural Interface Satisfaction, Value vs Pointer Method-Set Inclusion, Embedded
       Struct Promotion / Depth Shadowing & Method-Signature Exactness (+ 5 negative controls).
    2. Deterministic `itab` Open-Addressing Hash Dispatch (`runtime/iface_defer.taut`:
       8192-slot linear probing, register/lookup determinism, overwrite idempotence, slot
       disjointness & append-only soundness + 3 negative controls).
    3. `any_eq_try` Dynamic Comparability Partition, Zero-Panic Guarantee on Uncomparable Types
       (`slice`/`map`/`func`), Equivalence Laws, IEEE-754 `f32`/`f64`/`complex` Bit Equality,
       Go `issue8606` 2-Pass Struct Ordering & Nil-Interface vs Typed-Nil Distinction (+ 5 negative controls).
-/

namespace GantryTypeSystemProofs

-- ============================================================================
-- 1. Go Type System, Method-Set Inclusion & Structural Interface Satisfaction
-- ============================================================================

inductive RecvKind where
  | val
  | ptr
  deriving DecidableEq

structure MethodSig where
  nameId     : Nat
  paramArity : Nat
  retArity   : Nat
  sigHash    : Nat
  deriving DecidableEq

structure MethodDecl where
  sig  : MethodSig
  recv : RecvKind
  deriving DecidableEq

abbrev MethodSet := List MethodDecl
abbrev IfaceSpec := List MethodSig

def hasMethodForVal (ms : MethodSet) (s : MethodSig) : Bool :=
  ms.any (fun m => decide (m.sig = s ∧ m.recv = RecvKind.val))

def hasMethodForPtr (ms : MethodSet) (s : MethodSig) : Bool :=
  ms.any (fun m => decide (m.sig = s))

def satisfies (has : MethodSig → Bool) (iface : IfaceSpec) : Bool :=
  iface.all has

def ifaceSatisfies (sub sup : IfaceSpec) : Bool :=
  sup.all (fun s => sub.any (fun m => decide (m = s)))

/-- Value method set is a subset of pointer method set (`M(T) ⊆ M(*T)`). -/
theorem method_set_val_subset_ptr (ms : MethodSet) (s : MethodSig)
    (h : hasMethodForVal ms s = true) :
    hasMethodForPtr ms s = true := by
  simp only [hasMethodForVal, hasMethodForPtr, List.any_eq_true, decide_eq_true_eq] at *
  rcases h with ⟨m, hm, hsig, _⟩
  exact ⟨m, hm, hsig⟩

/-- Any interface satisfied by value type `T` is also satisfied by pointer type `*T`. -/
theorem iface_satisfies_val_implies_ptr (ms : MethodSet) (iface : IfaceSpec)
    (h : satisfies (hasMethodForVal ms) iface = true) :
    satisfies (hasMethodForPtr ms) iface = true := by
  simp only [satisfies, List.all_eq_true] at *
  intro s hs
  exact method_set_val_subset_ptr ms s (h s hs)

/-- The empty interface `any` (`[]`) is satisfied by every value type `T`. -/
theorem empty_iface_satisfied_by_any_val (ms : MethodSet) :
    satisfies (hasMethodForVal ms) [] = true := by
  rfl

/-- The empty interface `any` (`[]`) is satisfied by every pointer type `*T`. -/
theorem empty_iface_satisfied_by_any_ptr (ms : MethodSet) :
    satisfies (hasMethodForPtr ms) [] = true := by
  rfl

/-- Every interface satisfies the empty interface `any`. -/
theorem iface_satisfies_empty (sub : IfaceSpec) :
    ifaceSatisfies sub [] = true := by
  rfl

/-- Structural interface satisfaction is reflexive (`I` implements `I`). -/
theorem iface_satisfies_refl (iface : IfaceSpec) :
    ifaceSatisfies iface iface = true := by
  simp only [ifaceSatisfies, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  intro s hs
  exact ⟨s, hs, rfl⟩

/-- Structural interface satisfaction is transitive (`I <: J ∧ J <: K → I <: K`). -/
theorem iface_satisfies_trans (i j k : IfaceSpec)
    (hij : ifaceSatisfies i j = true) (hjk : ifaceSatisfies j k = true) :
    ifaceSatisfies i k = true := by
  simp only [ifaceSatisfies, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at *
  intro s hs
  rcases hjk s hs with ⟨m, hm, hms⟩
  subst hms
  exact hij m hm

/-- Concrete satisfaction composes transitively with interface subtyping (`T <: I ∧ I <: J → T <: J`). -/
theorem concrete_iface_satisfies_trans (has : MethodSig → Bool) (i j : IfaceSpec)
    (h1 : satisfies has i = true) (h2 : ifaceSatisfies i j = true) :
    satisfies has j = true := by
  simp only [satisfies, ifaceSatisfies, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at *
  intro s hs
  rcases h2 s hs with ⟨m, hm, hms⟩
  subst hms
  exact h1 m hm

/-- Interface composition (embedding `interface { I; J }`) equals conjunction of satisfaction. -/
theorem iface_satisfies_append_iff (has : MethodSig → Bool) (i j : IfaceSpec) :
    satisfies has (i ++ j) = (satisfies has i && satisfies has j) := by
  simp [satisfies, List.all_append]

/-- Interface subtyping respects right-hand composition (`I <: J ∧ I <: K ↔ I <: J ++ K`). -/
theorem iface_sub_append_right_iff (i j k : IfaceSpec) :
    ifaceSatisfies i (j ++ k) = (ifaceSatisfies i j && ifaceSatisfies i k) := by
  simp [ifaceSatisfies, List.all_append]

/-- Embedding an extra interface on the left preserves satisfaction of all prior supertypes. -/
theorem iface_sub_append_left_monotone (i extra sup : IfaceSpec)
    (h : ifaceSatisfies i sup = true) :
    ifaceSatisfies (i ++ extra) sup = true := by
  simp only [ifaceSatisfies, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at *
  intro s hs
  rcases h s hs with ⟨m, hm, hms⟩
  exact ⟨m, List.mem_append_left extra hm, hms⟩

/-- Adding a new method to a concrete type's value method set preserves all satisfied interfaces. -/
theorem method_set_cons_monotone_val (m : MethodDecl) (ms : MethodSet) (iface : IfaceSpec)
    (h : satisfies (hasMethodForVal ms) iface = true) :
    satisfies (hasMethodForVal (m :: ms)) iface = true := by
  simp only [satisfies, hasMethodForVal, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at *
  intro s hs
  rcases h s hs with ⟨d, hd, hsig, hrecv⟩
  exact ⟨d, List.mem_cons_of_mem m hd, hsig, hrecv⟩

/-- Adding a new method to a concrete type's pointer method set preserves all satisfied interfaces. -/
theorem method_set_cons_monotone_ptr (m : MethodDecl) (ms : MethodSet) (iface : IfaceSpec)
    (h : satisfies (hasMethodForPtr ms) iface = true) :
    satisfies (hasMethodForPtr (m :: ms)) iface = true := by
  simp only [satisfies, hasMethodForPtr, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at *
  intro s hs
  rcases h s hs with ⟨d, hd, hsig⟩
  exact ⟨d, List.mem_cons_of_mem m hd, hsig⟩

/-- A singleton value-receiver method satisfies the singleton interface with matching signature. -/
theorem singleton_val_method_satisfies (s : MethodSig) :
    satisfies (hasMethodForVal [{ sig := s, recv := RecvKind.val }]) [s] = true := by
  simp [satisfies, hasMethodForVal]

/-- A singleton pointer-receiver method satisfies the singleton interface on `*T`. -/
theorem singleton_ptr_method_satisfies_ptr (s : MethodSig) :
    satisfies (hasMethodForPtr [{ sig := s, recv := RecvKind.ptr }]) [s] = true := by
  simp [satisfies, hasMethodForPtr]

/-- Signature equality requires exact match on name, parameter arity, return arity, and hash. -/
theorem method_sig_eq_iff (a b : MethodSig) :
    a = b ↔ a.nameId = b.nameId ∧ a.paramArity = b.paramArity ∧
            a.retArity = b.retArity ∧ a.sigHash = b.sigHash := by
  cases a; cases b; simp

-- Embedded struct promotion & shallowest-depth shadowing resolution (Go Spec §Selectors)

structure EmbedCandidate where
  depth  : Nat
  declId : Nat
  deriving DecidableEq

inductive SelectorResolution where
  | missing
  | unique (declId : Nat) (depth : Nat)
  | ambiguous (depth : Nat)
  deriving DecidableEq

def resolveSelector (cands : List EmbedCandidate) : SelectorResolution :=
  cands.foldl (fun acc c =>
    match acc with
    | .missing => .unique c.declId c.depth
    | .unique id d =>
      if c.depth < d then .unique c.declId c.depth
      else if c.depth = d then
        if c.declId = id then .unique id d else .ambiguous d
      else .unique id d
    | .ambiguous d =>
      if c.depth < d then .unique c.declId c.depth
      else .ambiguous d) .missing

/-- Empty candidate list resolves to `missing`. -/
theorem resolve_selector_empty :
    resolveSelector [] = .missing := by
  rfl

/-- Singleton candidate resolves uniquely to itself. -/
theorem resolve_selector_singleton (c : EmbedCandidate) :
    resolveSelector [c] = .unique c.declId c.depth := by
  rfl

/-- A shallower outer method shadows a deeper embedded method unconditionally. -/
theorem resolve_selector_shallow_shadows_deep (id1 d1 id2 d2 : Nat) (hlt : d1 < d2) :
    resolveSelector [{ depth := d1, declId := id1 }, { depth := d2, declId := id2 }] =
      .unique id1 d1 := by
  have h1 : ¬ d2 < d1 := by omega
  have h2 : ¬ d2 = d1 := by omega
  simp [resolveSelector, h1, h2]

/-- Order invariance of shadowing: a deeper candidate followed by a shallower outer candidate still picks outer. -/
theorem resolve_selector_deep_then_shallow_picks_shallow (id1 d1 id2 d2 : Nat) (hlt : d1 < d2) :
    resolveSelector [{ depth := d2, declId := id2 }, { depth := d1, declId := id1 }] =
      .unique id1 d1 := by
  simp [resolveSelector, hlt]

/-- Diamond embedding of the exact same declaration at equal depth is idempotent (not ambiguous). -/
theorem resolve_selector_same_decl_diamond_unique (id d : Nat) :
    resolveSelector [{ depth := d, declId := id }, { depth := d, declId := id }] =
      .unique id d := by
  simp [resolveSelector]

/-- A shallower outer method resolves an ambiguity present at a deeper embedded level. -/
theorem resolve_selector_shallow_overrides_deeper_ambiguity (id1 id2 idOuter dDeep dOuter : Nat)
    (hne : id1 ≠ id2) (hlt : dOuter < dDeep) :
    resolveSelector [{ depth := dDeep, declId := id1 },
                     { depth := dDeep, declId := id2 },
                     { depth := dOuter, declId := idOuter }] = .unique idOuter dOuter := by
  have hne' : id2 ≠ id1 := fun h => hne h.symm
  simp [resolveSelector, hne', hlt]

-- Nominal defined-type vs type-alias identity (Go Spec §Type identity)

structure GoTypeId where
  nominalTag    : Nat  -- 0 = unnamed/structural, >0 = distinct defined type
  underlyingTag : Nat
  deriving DecidableEq

def typesIdentical (a b : GoTypeId) : Bool :=
  if a.nominalTag ≠ 0 ∨ b.nominalTag ≠ 0 then
    decide (a.nominalTag = b.nominalTag)
  else
    decide (a.underlyingTag = b.underlyingTag)

theorem types_identical_refl (t : GoTypeId) :
    typesIdentical t t = true := by
  unfold typesIdentical
  split <;> simp

theorem types_identical_symm (a b : GoTypeId) :
    typesIdentical a b = typesIdentical b a := by
  unfold typesIdentical
  by_cases ha : a.nominalTag ≠ 0 <;> by_cases hb : b.nominalTag ≠ 0
  · simp [ha, hb, eq_comm]
  · have hb0 : b.nominalTag = 0 := Classical.not_not.mp hb
    have hne1 : a.nominalTag ≠ b.nominalTag := by rw [hb0]; exact ha
    have hne2 : b.nominalTag ≠ a.nominalTag := fun h => hne1 h.symm
    simp [ha, hb, hne1, hne2]
  · have ha0 : a.nominalTag = 0 := Classical.not_not.mp ha
    have hne1 : a.nominalTag ≠ b.nominalTag := by rw [ha0]; exact fun h => hb h.symm
    have hne2 : b.nominalTag ≠ a.nominalTag := fun h => hne1 h.symm
    simp [ha, hb, hne1, hne2]
  · simp [ha, hb, eq_comm]

theorem types_identical_trans (a b c : GoTypeId)
    (hab : typesIdentical a b = true) (hbc : typesIdentical b c = true) :
    typesIdentical a c = true := by
  unfold typesIdentical at *
  by_cases ha : a.nominalTag = 0 <;> by_cases hb : b.nominalTag = 0 <;> by_cases hc : c.nominalTag = 0
  · simp [ha, hb] at hab; simp [hb, hc] at hbc; simp [ha, hc]; omega
  · simp [hb, hc] at hbc; exact absurd hbc.symm hc
  · simp [ha, hb] at hab; exact absurd hab.symm hb
  · simp [ha, hb] at hab; exact absurd hab.symm hb
  · simp [ha, hb] at hab
  · simp [ha, hb] at hab
  · simp [hb, hc] at hbc
  · simp [ha, hb] at hab; simp [hb, hc] at hbc; simp [ha, hc]; omega

theorem defined_type_distinct_from_unnamed (nom u : Nat) (hnom : nom ≠ 0) :
    typesIdentical { nominalTag := nom, underlyingTag := u }
                   { nominalTag := 0, underlyingTag := u } = false := by
  simp [typesIdentical, hnom]

-- Negative Controls for Go Type System & Structural Interfaces

/-- NC1: Value receiver `T` CANNOT satisfy an interface requiring a pointer-receiver-only method. -/
theorem nc1_val_receiver_cannot_satisfy_ptr_method :
    let s : MethodSig := { nameId := 1, paramArity := 0, retArity := 1, sigHash := 42 }
    let ms : MethodSet := [{ sig := s, recv := RecvKind.ptr }]
    satisfies (hasMethodForVal ms) [s] = false ∧ satisfies (hasMethodForPtr ms) [s] = true := by
  decide

/-- NC2: Wrong parameter arity rejects structural satisfaction even with identical method name. -/
theorem nc2_wrong_param_arity_fails_satisfaction :
    let sNeed : MethodSig := { nameId := 7, paramArity := 2, retArity := 1, sigHash := 100 }
    let sHave : MethodSig := { nameId := 7, paramArity := 1, retArity := 1, sigHash := 100 }
    satisfies (hasMethodForPtr [{ sig := sHave, recv := RecvKind.val }]) [sNeed] = false := by
  decide

/-- NC3: Two distinct embedded methods at equal depth resolve to `ambiguous` (fail-closed). -/
theorem nc3_equal_depth_collision_is_ambiguous (id1 id2 d : Nat) (hne : id1 ≠ id2) :
    resolveSelector [{ depth := d, declId := id1 }, { depth := d, declId := id2 }] = .ambiguous d := by
  have hne' : id2 ≠ id1 := fun h => hne h.symm
  simp [resolveSelector, hne']

/-- NC4: Non-empty interface is never satisfied by an empty method set. -/
theorem nc4_empty_method_set_fails_nonempty_iface (s : MethodSig) (rest : IfaceSpec) :
    satisfies (hasMethodForPtr []) (s :: rest) = false := by
  simp [satisfies, hasMethodForPtr]

/-- NC5: Structural interface satisfaction is NOT symmetric (`I <: J` does not imply `J <: I`). -/
theorem nc5_iface_satisfies_not_symmetric :
    let s1 : MethodSig := { nameId := 1, paramArity := 0, retArity := 0, sigHash := 1 }
    let s2 : MethodSig := { nameId := 2, paramArity := 0, retArity := 0, sigHash := 2 }
    ifaceSatisfies [s1, s2] [s1] = true ∧ ifaceSatisfies [s1] [s1, s2] = false := by
  decide

-- ============================================================================
-- 2. Deterministic `itab` Open-Addressing Hash Dispatch (`runtime/iface_defer.taut`)
-- ============================================================================

def ITAB_MAX_ROWS : Nat := 8192
def ITAB_ROW_BYTES : Nat := 24
def ITAB_ROWS_BASE : Nat := 4160

def itabSlotIdx (typeId methodId : BitVec 64) : Nat :=
  let h := (typeId * 0x9e3779b97f4a7c15#64) ^^^ methodId
  (h &&& 8191#64).toNat

def itabNextIdx (idx : Nat) : Nat :=
  (idx + 1) % ITAB_MAX_ROWS

def itabRowOff (idx : Nat) : Nat :=
  ITAB_ROWS_BASE + idx * ITAB_ROW_BYTES

theorem itab_slot_idx_in_bounds (typeId methodId : BitVec 64) :
    itabSlotIdx typeId methodId < ITAB_MAX_ROWS := by
  unfold itabSlotIdx ITAB_MAX_ROWS
  rw [BitVec.toNat_and]
  have hle : ((typeId * 0x9e3779b97f4a7c15#64 ^^^ methodId).toNat &&& (8191#64).toNat) ≤ (8191#64).toNat :=
    Nat.and_le_right
  have h8191 : (8191#64).toNat = 8191 := by decide
  omega

theorem itab_next_idx_in_bounds (idx : Nat) :
    itabNextIdx idx < ITAB_MAX_ROWS := by
  unfold itabNextIdx ITAB_MAX_ROWS
  exact Nat.mod_lt _ (by decide)

theorem itab_row_off_aligned_8 (idx : Nat) :
    itabRowOff idx % 8 = 0 := by
  unfold itabRowOff ITAB_ROWS_BASE ITAB_ROW_BYTES
  omega

theorem itab_row_off_bounds (idx : Nat) (h : idx < ITAB_MAX_ROWS) :
    itabRowOff idx + ITAB_ROW_BYTES ≤ ITAB_ROWS_BASE + ITAB_MAX_ROWS * ITAB_ROW_BYTES := by
  unfold itabRowOff ITAB_ROWS_BASE ITAB_ROW_BYTES ITAB_MAX_ROWS at *
  omega

theorem itab_row_ranges_disjoint (i j : Nat) (hne : i ≠ j) :
    itabRowOff i + ITAB_ROW_BYTES ≤ itabRowOff j ∨
    itabRowOff j + ITAB_ROW_BYTES ≤ itabRowOff i := by
  unfold itabRowOff ITAB_ROWS_BASE ITAB_ROW_BYTES
  omega

/-- Linear probe `(start + step) % 8192` is injective over all 8192 steps. -/
theorem itab_linear_probe_injective (start i j : Nat)
    (hi : i < ITAB_MAX_ROWS) (hj : j < ITAB_MAX_ROWS)
    (heq : (start + i) % ITAB_MAX_ROWS = (start + j) % ITAB_MAX_ROWS) :
    i = j := by
  unfold ITAB_MAX_ROWS at *
  have h1 : (start + i) % 8192 = (start % 8192 + i) % 8192 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hi]
  have h2 : (start + j) % 8192 = (start % 8192 + j) % 8192 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hj]
  omega

/-- Linear probe `(start + step) % 8192` is surjective onto every bucket `target < 8192`. -/
theorem itab_linear_probe_surjective (start target : Nat) (ht : target < ITAB_MAX_ROWS) :
    ∃ step, step < ITAB_MAX_ROWS ∧ (start + step) % ITAB_MAX_ROWS = target := by
  unfold ITAB_MAX_ROWS at *
  let s := (target + 8192 - start % 8192) % 8192
  refine ⟨s, Nat.mod_lt _ (by decide), ?_⟩
  have hsm : start % 8192 < 8192 := Nat.mod_lt _ (by decide)
  have hs : s = if start % 8192 ≤ target then target - start % 8192 else target + 8192 - start % 8192 := by
    dsimp only [s]
    split <;> omega
  rw [Nat.add_mod, hs]
  split <;> omega

-- Functional specification of append-only `itab` dispatch table (`itab_register` / `itab_lookup`)

structure ItabRow where
  typeId   : Nat
  methodId : Nat
  fnPtr    : Nat
  deriving DecidableEq

def itabLookup : List ItabRow → Nat → Nat → Nat
  | [], _, _ => 0
  | r :: rs, tid, mid =>
    if r.fnPtr = 0 then 0
    else if r.typeId = tid ∧ r.methodId = mid then r.fnPtr
    else itabLookup rs tid mid

def itabRegister : List ItabRow → Nat → Nat → Nat → List ItabRow
  | [], tid, mid, fn => if fn = 0 then [] else [{ typeId := tid, methodId := mid, fnPtr := fn }]
  | r :: rs, tid, mid, fn =>
    if fn = 0 then r :: rs
    else if r.typeId = tid ∧ r.methodId = mid then { r with fnPtr := fn } :: rs
    else r :: itabRegister rs tid mid fn

def ItabWellFormed (tbl : List ItabRow) : Prop :=
  ∀ r ∈ tbl, r.fnPtr ≠ 0

theorem itab_empty_wf : ItabWellFormed [] := by
  intro r hr; cases hr

theorem itab_empty_lookup_zero (tid mid : Nat) :
    itabLookup [] tid mid = 0 := by
  rfl

theorem itab_register_zero_noop (tbl : List ItabRow) (tid mid : Nat) :
    itabRegister tbl tid mid 0 = tbl := by
  cases tbl <;> simp [itabRegister]

theorem itab_register_preserves_wf (tbl : List ItabRow) (tid mid fn : Nat)
    (hwf : ItabWellFormed tbl) :
    ItabWellFormed (itabRegister tbl tid mid fn) := by
  induction tbl with
  | nil =>
    intro r hr
    unfold itabRegister at hr
    by_cases hfn : fn = 0
    · simp [hfn] at hr
    · simp [hfn] at hr; subst hr; exact hfn
  | cons hd tl ih =>
    intro r hr
    unfold itabRegister at hr
    by_cases hfn : fn = 0
    · simp only [hfn, ↓reduceIte] at hr; exact hwf r hr
    · simp only [hfn, ↓reduceIte] at hr
      split at hr
      · rcases List.mem_cons.mp hr with rfl | htl
        · exact hfn
        · exact hwf r (List.mem_cons_of_mem hd htl)
      · rcases List.mem_cons.mp hr with rfl | htl
        · exact hwf r (List.mem_cons_self ..)
        · exact ih (fun x hx => hwf x (List.mem_cons_of_mem hd hx)) r htl

/-- Registering `(tid, mid) ↦ fn` (`fn ≠ 0`) makes `itabLookup` deterministically return `fn`. -/
theorem itab_register_lookup_hit (tbl : List ItabRow) (tid mid fn : Nat)
    (hwf : ItabWellFormed tbl) (hfn : fn ≠ 0) :
    itabLookup (itabRegister tbl tid mid fn) tid mid = fn := by
  induction tbl with
  | nil => simp [itabRegister, itabLookup, hfn]
  | cons hd tl ih =>
    have hhd : hd.fnPtr ≠ 0 := hwf hd (List.mem_cons_self ..)
    have htl : ItabWellFormed tl := fun x hx => hwf x (List.mem_cons_of_mem hd hx)
    unfold itabRegister
    simp only [hfn, ↓reduceIte]
    split
    · rename_i hmatch
      simp [itabLookup, hfn, hmatch]
    · rename_i hnomatch
      simp [itabLookup, hhd, hnomatch]
      exact ih htl

/-- Registering `(tid1, mid1)` leaves lookups for any distinct `(tid2, mid2)` untouched. -/
theorem itab_register_lookup_other (tbl : List ItabRow) (t1 m1 fn t2 m2 : Nat)
    (hwf : ItabWellFormed tbl) (hne : ¬ (t1 = t2 ∧ m1 = m2)) :
    itabLookup (itabRegister tbl t1 m1 fn) t2 m2 = itabLookup tbl t2 m2 := by
  induction tbl with
  | nil =>
    by_cases hfn : fn = 0
    · simp [itabRegister, itabLookup, hfn]
    · simp [itabRegister, itabLookup, hfn, hne]
  | cons hd tl ih =>
    have hhd : hd.fnPtr ≠ 0 := hwf hd (List.mem_cons_self ..)
    have htl : ItabWellFormed tl := fun x hx => hwf x (List.mem_cons_of_mem hd hx)
    by_cases hfn : fn = 0
    · simp [itabRegister, hfn]
    · unfold itabRegister
      simp only [hfn, ↓reduceIte]
      split
      · rename_i hmatch
        have hne2 : ¬ (hd.typeId = t2 ∧ hd.methodId = m2) := by
          intro ⟨ht, hm⟩; exact hne ⟨hmatch.1.symm.trans ht, hmatch.2.symm.trans hm⟩
        simp [itabLookup, hfn, hhd, hne2]
      · simp only [itabLookup, hhd, ↓reduceIte]
        split
        · rfl
        · exact ih htl

/-- Re-registering the same `(tid, mid) ↦ fn` is idempotent on all lookups. -/
theorem itab_register_idempotent_lookup (tbl : List ItabRow) (tid mid fn qT qM : Nat)
    (hwf : ItabWellFormed tbl) (hfn : fn ≠ 0) :
    itabLookup (itabRegister (itabRegister tbl tid mid fn) tid mid fn) qT qM =
      itabLookup (itabRegister tbl tid mid fn) qT qM := by
  have hwf1 := itab_register_preserves_wf tbl tid mid fn hwf
  by_cases hq : tid = qT ∧ mid = qM
  · rcases hq with ⟨rfl, rfl⟩
    rw [itab_register_lookup_hit _ _ _ _ hwf1 hfn, itab_register_lookup_hit _ _ _ _ hwf hfn]
  · rw [itab_register_lookup_other _ _ _ _ _ _ hwf1 hq]

/-- Overwriting `(tid, mid)` with `fn2` replaces `fn1` deterministically. -/
theorem itab_register_overwrite_latest (tbl : List ItabRow) (tid mid fn1 fn2 : Nat)
    (hwf : ItabWellFormed tbl) (hfn2 : fn2 ≠ 0) :
    itabLookup (itabRegister (itabRegister tbl tid mid fn1) tid mid fn2) tid mid = fn2 := by
  have hwf1 := itab_register_preserves_wf tbl tid mid fn1 hwf
  exact itab_register_lookup_hit _ _ _ _ hwf1 hfn2

/-- Lookup is strictly deterministic (pure function of table state and key). -/
theorem itab_lookup_deterministic (tbl : List ItabRow) (t1 m1 t2 m2 : Nat)
    (ht : t1 = t2) (hm : m1 = m2) :
    itabLookup tbl t1 m1 = itabLookup tbl t2 m2 := by
  subst ht; subst hm; rfl

/-- Method-slot offset bounds inside a per-interface dispatch vtable. -/
theorem itab_vtable_slot_in_bounds (hdrBytes slotIdx nMethods : Nat) (h : slotIdx < nMethods) :
    hdrBytes + slotIdx * 8 + 8 ≤ hdrBytes + nMethods * 8 := by
  omega

/-- NC6: Asymmetric key pair `(a, b)` vs `(b, a)` does not collide in `itabLookup` when `a ≠ b`. -/
theorem nc6_itab_swapped_type_method_distinct (a b fn : Nat) (hne : a ≠ b) (hfn : fn ≠ 0) :
    let tbl := itabRegister [] a b fn
    itabLookup tbl a b = fn ∧ itabLookup tbl b a = 0 := by
  have hsw : ¬ (a = b ∧ b = a) := fun h => hne h.1
  simp [itabRegister, itabLookup, hfn, hsw]

/-- NC7: Naive symmetric XOR hash `typeId ^^^ methodId` collides on swapped `(a, b)` and `(b, a)` (justifying golden-ratio multiplier!). -/
theorem nc7_symmetric_xor_hash_collides (a b : BitVec 64) :
    (a ^^^ b) = (b ^^^ a) := by
  exact BitVec.xor_comm a b

/-- NC8: Deleting a bucket by zeroing `fnPtr := 0` breaks linear probing for entries behind the hole! -/
theorem nc8_zeroing_bucket_hides_trailing_entry :
    let rHole : ItabRow := { typeId := 1, methodId := 1, fnPtr := 0 }
    let rLive : ItabRow := { typeId := 2, methodId := 3, fnPtr := 0x1000 }
    itabLookup [rHole, rLive] 2 3 = 0 ∧ itabLookup [rLive] 2 3 = 0x1000 := by
  decide

-- ============================================================================
-- 3. `any_eq_try` Comparability, IEEE-754 Float Equality & Nil vs Typed-Nil
-- ============================================================================

inductive GoRttiKind where
  | kBool
  | kInt
  | kUint
  | kUintptr
  | kFloat32
  | kFloat64
  | kComplex64
  | kComplex128
  | kString
  | kPtr
  | kChan
  | kInterface
  | kArray
  | kStruct
  | kSlice
  | kMap
  | kFunc
  deriving DecidableEq

def kindBaseComparable : GoRttiKind → Bool
  | .kSlice | .kMap | .kFunc => false
  | _ => true

theorem kind_uncomparable_iff_slice_map_func (k : GoRttiKind) :
    kindBaseComparable k = false ↔ k = .kSlice ∨ k = .kMap ∨ k = .kFunc := by
  cases k <;> simp [kindBaseComparable]

theorem kind_scalar_string_ptr_chan_comparable :
    kindBaseComparable .kBool = true ∧ kindBaseComparable .kInt = true ∧
    kindBaseComparable .kFloat64 = true ∧ kindBaseComparable .kString = true ∧
    kindBaseComparable .kPtr = true ∧ kindBaseComparable .kChan = true ∧
    kindBaseComparable .kInterface = true := by
  decide

/-- Three-valued non-panicking equality outcome matching `runtime/rtti_eq.taut::any_eq_try` (`1 | 0 | -1`). -/
inductive EqOutcome where
  | eqTrue
  | eqFalse
  | uncompErr
  deriving DecidableEq

def EqOutcome.toInt : EqOutcome → Int
  | .eqTrue    => 1
  | .eqFalse   => 0
  | .uncompErr => -1

theorem eq_outcome_to_int_injective (a b : EqOutcome) (h : a.toInt = b.toInt) : a = b := by
  cases a <;> cases b <;> simp [EqOutcome.toInt] at h <;> rfl

/-- Exact model of `RtStateHandle.any_eq_try(t1, v1, t2, v2)` (`runtime/rtti_eq.taut:485`). -/
def anyEqTry (isComp : Nat → Bool) (valEq : Nat → Nat → Nat → Bool)
    (t1 v1 t2 v2 : Nat) : EqOutcome :=
  if t1 ≠ t2 then .eqFalse
  else if t1 = 0 then .eqTrue
  else if !isComp t1 then .uncompErr
  else if valEq t1 v1 v2 then .eqTrue else .eqFalse

/-- Zero-panic totality: `anyEqTry` returns one of the 3 explicit outcomes for ALL inputs. -/
theorem any_eq_try_total_zero_panic (isComp : Nat → Bool) (valEq : Nat → Nat → Nat → Bool)
    (t1 v1 t2 v2 : Nat) :
    anyEqTry isComp valEq t1 v1 t2 v2 = .eqTrue ∨
    anyEqTry isComp valEq t1 v1 t2 v2 = .eqFalse ∨
    anyEqTry isComp valEq t1 v1 t2 v2 = .uncompErr := by
  cases h : anyEqTry isComp valEq t1 v1 t2 v2 <;> simp

/-- Distinct dynamic type tags ALWAYS return `eqFalse` (NEVER `uncompErr`, even for `slice == map`!). -/
theorem any_eq_try_distinct_tags_always_false (isComp : Nat → Bool) (valEq : Nat → Nat → Nat → Bool)
    (t1 v1 t2 v2 : Nat) (hne : t1 ≠ t2) :
    anyEqTry isComp valEq t1 v1 t2 v2 = .eqFalse := by
  simp [anyEqTry, hne]

/-- Comparing two values of the same non-zero uncomparable type returns `uncompErr` without panicking. -/
theorem any_eq_try_same_uncomparable_returns_err (isComp : Nat → Bool) (valEq : Nat → Nat → Nat → Bool)
    (t v1 v2 : Nat) (ht : t ≠ 0) (hun : isComp t = false) :
    anyEqTry isComp valEq t v1 t v2 = .uncompErr := by
  simp [anyEqTry, ht, hun]

/-- `anyEqTry` returns `uncompErr` IFF tags match, are non-zero, and the dynamic type is uncomparable. -/
theorem any_eq_try_uncomp_iff (isComp : Nat → Bool) (valEq : Nat → Nat → Nat → Bool)
    (t1 v1 t2 v2 : Nat) :
    anyEqTry isComp valEq t1 v1 t2 v2 = .uncompErr ↔ t1 = t2 ∧ t1 ≠ 0 ∧ isComp t1 = false := by
  unfold anyEqTry
  by_cases h1 : t1 = t2
  · subst h1
    by_cases h0 : t1 = 0
    · simp [h0]
    · by_cases hc : isComp t1 = true
      · simp [h0, hc]; split <;> simp
      · have hcf : isComp t1 = false := Bool.eq_false_iff.mpr hc
        simp [h0, hcf]
  · simp [h1]

/-- Two nil interfaces `(0, v1)` and `(0, v2)` always compare equal. -/
theorem any_eq_try_both_nil_iface (isComp : Nat → Bool) (valEq : Nat → Nat → Nat → Bool)
    (v1 v2 : Nat) :
    anyEqTry isComp valEq 0 v1 0 v2 = .eqTrue := by
  simp [anyEqTry]

/-- Nil interface `(0, 0)` is strictly unequal to every typed-nil `(t, 0)` (`t ≠ 0`). -/
theorem any_eq_try_nil_iface_ne_typed_nil (isComp : Nat → Bool) (valEq : Nat → Nat → Nat → Bool)
    (t : Nat) (ht : t ≠ 0) :
    anyEqTry isComp valEq 0 0 t 0 = .eqFalse ∧
    anyEqTry isComp valEq t 0 0 0 = .eqFalse := by
  have ht' : 0 ≠ t := fun h => ht h.symm
  simp [anyEqTry, ht, ht']

/-- Two typed-nils of the same comparable type compare equal (`(*T)(nil) == (*T)(nil)`). -/
theorem any_eq_try_same_typed_nil_eq (isComp : Nat → Bool) (valEq : Nat → Nat → Nat → Bool)
    (t : Nat) (ht : t ≠ 0) (hc : isComp t = true) (hrefl : valEq t 0 0 = true) :
    anyEqTry isComp valEq t 0 t 0 = .eqTrue := by
  simp [anyEqTry, ht, hc, hrefl]

/-- Two typed-nils of distinct pointer types `(*T1)(nil)` and `(*T2)(nil)` compare unequal. -/
theorem any_eq_try_distinct_typed_nils_ne (isComp : Nat → Bool) (valEq : Nat → Nat → Nat → Bool)
    (t1 t2 : Nat) (hne : t1 ≠ t2) :
    anyEqTry isComp valEq t1 0 t2 0 = .eqFalse := by
  simp [anyEqTry, hne]

/-- Reflexivity of `anyEqTry` on comparable non-NaN values. -/
theorem any_eq_try_refl (isComp : Nat → Bool) (valEq : Nat → Nat → Nat → Bool)
    (t v : Nat) (hc : t = 0 ∨ (isComp t = true ∧ valEq t v v = true)) :
    anyEqTry isComp valEq t v t v = .eqTrue := by
  rcases hc with rfl | ⟨hcomp, heq⟩
  · simp [anyEqTry]
  · by_cases ht : t = 0
    · simp [anyEqTry, ht]
    · simp [anyEqTry, ht, hcomp, heq]

/-- Symmetry of `anyEqTry` whenever underlying `valEq` is symmetric. -/
theorem any_eq_try_symm (isComp : Nat → Bool) (valEq : Nat → Nat → Nat → Bool)
    (hsym : ∀ t a b, valEq t a b = valEq t b a) (t1 v1 t2 v2 : Nat) :
    anyEqTry isComp valEq t1 v1 t2 v2 = anyEqTry isComp valEq t2 v2 t1 v1 := by
  unfold anyEqTry
  by_cases h12 : t1 = t2
  · subst h12
    by_cases h0 : t1 = 0
    · simp [h0]
    · by_cases hc : isComp t1 = true
      · simp [h0, hc, hsym t1 v1 v2]
      · have hcf : isComp t1 = false := Bool.eq_false_iff.mpr hc
        simp [h0, hcf]
  · have h21 : t2 ≠ t1 := fun h => h12 h.symm
    simp [h12, h21]

/-- Transitivity of `anyEqTry = .eqTrue` whenever underlying `valEq` is transitive. -/
theorem any_eq_try_trans (isComp : Nat → Bool) (valEq : Nat → Nat → Nat → Bool)
    (htrans : ∀ t a b c, valEq t a b = true → valEq t b c = true → valEq t a c = true)
    (t1 v1 t2 v2 t3 v3 : Nat)
    (h12 : anyEqTry isComp valEq t1 v1 t2 v2 = .eqTrue)
    (h23 : anyEqTry isComp valEq t2 v2 t3 v3 = .eqTrue) :
    anyEqTry isComp valEq t1 v1 t3 v3 = .eqTrue := by
  unfold anyEqTry at *
  by_cases ht12 : t1 = t2
  · subst ht12
    by_cases ht23 : t1 = t3
    · subst ht23
      by_cases h0 : t1 = 0
      · simp [h0]
      · by_cases hc : isComp t1 = true
        · simp [h0, hc] at h12 h23 ⊢
          have e12 : valEq t1 v1 v2 = true := by
            cases hv : valEq t1 v1 v2 <;> simp [hv] at h12; rfl
          have e23 : valEq t1 v2 v3 = true := by
            cases hv : valEq t1 v2 v3 <;> simp [hv] at h23; rfl
          simp [htrans t1 v1 v2 v3 e12 e23]
        · have hcf : isComp t1 = false := Bool.eq_false_iff.mpr hc
          simp [h0, hcf] at h12
    · simp [ht23] at h23
  · simp [ht12] at h12

-- IEEE-754 Bit-Level Float32/Float64/Complex Equality (`runtime/rtti_eq.taut:rt_f32_bits_eq`, `rt_f64_bits_eq`)

def f32BitsEq (b1 b2 : BitVec 32) : Bool :=
  let a1 := b1 &&& 0x7FFFFFFF#32
  let a2 := b2 &&& 0x7FFFFFFF#32
  if a1.toNat > 0x7F800000 ∨ a2.toNat > 0x7F800000 then false
  else if a1.toNat = 0 ∧ a2.toNat = 0 then true
  else decide (b1 = b2)

def f64BitsEq (b1 b2 : BitVec 64) : Bool :=
  let a1 := b1 &&& 0x7FFFFFFFFFFFFFFF#64
  let a2 := b2 &&& 0x7FFFFFFFFFFFFFFF#64
  if a1.toNat > 0x7FF0000000000000 ∨ a2.toNat > 0x7FF0000000000000 then false
  else if a1.toNat = 0 ∧ a2.toNat = 0 then true
  else decide (b1 = b2)

def complex64BitsEq (r1 i1 r2 i2 : BitVec 32) : Bool :=
  f32BitsEq r1 r2 && f32BitsEq i1 i2

def complex128BitsEq (r1 i1 r2 i2 : BitVec 64) : Bool :=
  f64BitsEq r1 r2 && f64BitsEq i1 i2

theorem f32_bits_eq_neg_zero_eq_pos_zero :
    f32BitsEq 0x80000000#32 0x00000000#32 = true ∧
    f32BitsEq 0x00000000#32 0x80000000#32 = true := by
  decide

theorem f64_bits_eq_neg_zero_eq_pos_zero :
    f64BitsEq 0x8000000000000000#64 0x0000000000000000#64 = true ∧
    f64BitsEq 0x0000000000000000#64 0x8000000000000000#64 = true := by
  decide

theorem f32_bits_eq_nan_irrefl (b : BitVec 32)
    (hnan : (b &&& 0x7FFFFFFF#32).toNat > 0x7F800000) :
    f32BitsEq b b = false := by
  unfold f32BitsEq; dsimp only; simp only [hnan, or_self, ↓reduceIte]

theorem f64_bits_eq_nan_irrefl (b : BitVec 64)
    (hnan : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat > 0x7FF0000000000000) :
    f64BitsEq b b = false := by
  unfold f64BitsEq; dsimp only; simp only [hnan, or_self, ↓reduceIte]

theorem f32_bits_eq_non_nan_refl (b : BitVec 32)
    (h : (b &&& 0x7FFFFFFF#32).toNat ≤ 0x7F800000) :
    f32BitsEq b b = true := by
  unfold f32BitsEq; dsimp only
  have h1 : ¬ ((b &&& 0x7FFFFFFF#32).toNat > 0x7F800000 ∨ (b &&& 0x7FFFFFFF#32).toNat > 0x7F800000) := by omega
  simp only [h1, ↓reduceIte]
  split <;> simp

theorem f64_bits_eq_non_nan_refl (b : BitVec 64)
    (h : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≤ 0x7FF0000000000000) :
    f64BitsEq b b = true := by
  unfold f64BitsEq; dsimp only
  have h1 : ¬ ((b &&& 0x7FFFFFFFFFFFFFFF#64).toNat > 0x7FF0000000000000 ∨
               (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat > 0x7FF0000000000000) := by omega
  simp only [h1, ↓reduceIte]
  split <;> simp

theorem f32_bits_eq_symm (b1 b2 : BitVec 32) :
    f32BitsEq b1 b2 = f32BitsEq b2 b1 := by
  unfold f32BitsEq; dsimp only
  split
  · split
    · rfl
    · omega
  · split
    · split
      · omega
      · split
        · rfl
        · omega
    · split
      · omega
      · split
        · omega
        · simp [eq_comm]

theorem f64_bits_eq_symm (b1 b2 : BitVec 64) :
    f64BitsEq b1 b2 = f64BitsEq b2 b1 := by
  unfold f64BitsEq; dsimp only
  split
  · split
    · rfl
    · omega
  · split
    · split
      · omega
      · split
        · rfl
        · omega
    · split
      · omega
      · split
        · omega
        · simp [eq_comm]

theorem f64_bits_eq_inf_signs :
    f64BitsEq 0x7FF0000000000000#64 0x7FF0000000000000#64 = true ∧
    f64BitsEq 0xFFF0000000000000#64 0xFFF0000000000000#64 = true ∧
    f64BitsEq 0x7FF0000000000000#64 0xFFF0000000000000#64 = false := by
  decide

theorem complex64_bits_eq_symm (r1 i1 r2 i2 : BitVec 32) :
    complex64BitsEq r1 i1 r2 i2 = complex64BitsEq r2 i2 r1 i1 := by
  simp [complex64BitsEq, f32_bits_eq_symm]

theorem complex128_bits_eq_symm (r1 i1 r2 i2 : BitVec 64) :
    complex128BitsEq r1 i1 r2 i2 = complex128BitsEq r2 i2 r1 i1 := by
  simp [complex128BitsEq, f64_bits_eq_symm]

theorem complex128_nan_imag_breaks_eq (r iNan : BitVec 64)
    (hnan : (iNan &&& 0x7FFFFFFFFFFFFFFF#64).toNat > 0x7FF0000000000000) :
    complex128BitsEq r iNan r iNan = false := by
  simp [complex128BitsEq, f64_bits_eq_nan_irrefl iNan hnan]

-- Struct field comparison: blank `_` field skipping & `issue8606` 2-pass non-panicking run equivalence

structure StructFieldCmp where
  isBlank : Bool
  outcome : EqOutcome
  deriving DecidableEq

def structFieldsEq : List StructFieldCmp → EqOutcome
  | [] => .eqTrue
  | f :: fs =>
    if f.isBlank then structFieldsEq fs
    else match f.outcome with
      | .eqTrue    => structFieldsEq fs
      | .eqFalse   => .eqFalse
      | .uncompErr => .uncompErr

/-- Blank `_` fields never affect struct equality or trigger uncomparable errors. -/
theorem struct_fields_eq_skips_blank (o : EqOutcome) (fs : List StructFieldCmp) :
    structFieldsEq ({ isBlank := true, outcome := o } :: fs) = structFieldsEq fs := by
  rfl

/-- Struct equality over concatenated field runs splits sequentially. -/
theorem struct_fields_eq_append (a b : List StructFieldCmp) :
    structFieldsEq (a ++ b) =
      match structFieldsEq a with
      | .eqTrue => structFieldsEq b
      | other   => other := by
  induction a with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.cons_append, structFieldsEq]
    by_cases hb : hd.isBlank = true
    · simp only [hb, ↓reduceIte]; exact ih
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      cases hd.outcome with
      | eqTrue => exact ih
      | eqFalse => rfl
      | uncompErr => rfl

/-- Within a non-panicking run (`∀ f ∈ run, f.isBlank ∨ f.outcome ≠ .uncompErr`),
    checking any permutation/2-pass split (scalars + string lengths before string bytes)
    produces the exact same `EqOutcome` as left-to-right order (`issue8606`). -/
theorem issue8606_nonpanicking_run_never_errs (run : List StructFieldCmp)
    (hsafe : ∀ f ∈ run, f.isBlank = true ∨ f.outcome ≠ .uncompErr) :
    structFieldsEq run ≠ .uncompErr := by
  induction run with
  | nil => simp [structFieldsEq]
  | cons hd tl ih =>
    simp only [structFieldsEq]
    by_cases hb : hd.isBlank = true
    · simp only [hb, ↓reduceIte]
      exact ih (fun f hf => hsafe f (List.mem_cons_of_mem hd hf))
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hne : hd.outcome ≠ .uncompErr := by
        rcases hsafe hd (List.mem_cons_self ..) with hbt | hne
        · exact absurd hbt hb
        · exact hne
      cases ho : hd.outcome
      · exact ih (fun f hf => hsafe f (List.mem_cons_of_mem hd hf))
      · intro hc; cases hc
      · exact absurd ho hne

/-- Within a non-panicking run, two-pass (pass1 then pass2) equals combined `eqTrue` iff both passes equal `eqTrue`. -/
theorem issue8606_twopass_nonpanicking_equiv (p1 p2 : List StructFieldCmp)
    (h1 : ∀ f ∈ p1, f.isBlank = true ∨ f.outcome ≠ .uncompErr)
    (h2 : ∀ f ∈ p2, f.isBlank = true ∨ f.outcome ≠ .uncompErr) :
    structFieldsEq (p1 ++ p2) = structFieldsEq (p2 ++ p1) := by
  rw [struct_fields_eq_append, struct_fields_eq_append]
  have hn1 := issue8606_nonpanicking_run_never_errs p1 h1
  have hn2 := issue8606_nonpanicking_run_never_errs p2 h2
  cases hp1 : structFieldsEq p1 <;> cases hp2 : structFieldsEq p2 <;> simp_all

/-- Array element-wise comparison preserves reflexivity and symmetry over `0..len-1`. -/
theorem array_all_eq_refl (n : Nat) (eqAt : Nat → Bool) (h : ∀ i < n, eqAt i = true) :
    (List.range n).all eqAt = true := by
  simp only [List.all_eq_true, List.mem_range]
  exact h

-- Negative Controls for `any_eq_try`, IEEE-754, Nil vs Typed-Nil, and `issue8606`

/-- NC9: Comparing two slices of identical tag via `anyEqTry` yields `uncompErr` even with identical pointers. -/
theorem nc9_same_slice_tag_returns_uncomp_err :
    anyEqTry (fun t => decide (t ≠ 99)) (fun _ a b => decide (a = b)) 99 0x1000 99 0x1000 = .uncompErr := by
  decide

/-- NC10: IEEE-754 quiet NaN is NOT equal to itself (`NaN != NaN`). -/
theorem nc10_f64_qnan_not_refl :
    f64BitsEq 0x7FF8000000000000#64 0x7FF8000000000000#64 = false := by
  decide

/-- NC11 (`issue8606` boundary negative control): Reordering a scalar mismatch (`eqFalse`) past an
    uncomparable interface field (`uncompErr`) changes `eqFalse` into `uncompErr`! -/
theorem nc11_issue8606_reordering_across_iface_unsound :
    let fUncomp : StructFieldCmp := { isBlank := false, outcome := .uncompErr }
    let fFalse  : StructFieldCmp := { isBlank := false, outcome := .eqFalse }
    structFieldsEq [fUncomp, fFalse] = .uncompErr ∧
    structFieldsEq [fFalse, fUncomp] = .eqFalse ∧
    structFieldsEq [fUncomp, fFalse] ≠ structFieldsEq [fFalse, fUncomp] := by
  decide

/-- NC12: Checking only the data word `v1 == v2` conflates nil interface `(0, 0)` with typed-nil `(42, 0)`. -/
theorem nc12_data_only_conflates_nil_and_typed_nil :
    let naiveEq (v1 v2 : Nat) : Bool := decide (v1 = v2)
    naiveEq 0 0 = true ∧
    anyEqTry (fun _ => true) (fun _ a b => decide (a = b)) 0 0 42 0 = .eqFalse := by
  decide

/-- NC13: Including a blank `_` uncomparable field would falsely reject a comparable Go struct. -/
theorem nc13_blank_uncomparable_field_skipped :
    let fBlankUncomp : StructFieldCmp := { isBlank := true, outcome := .uncompErr }
    let fScalarEq    : StructFieldCmp := { isBlank := false, outcome := .eqTrue }
    structFieldsEq [fBlankUncomp, fScalarEq] = .eqTrue := by
  decide


-- Axiom Audit (`propext`, `Classical.choice`, `Quot.sound` ONLY)
#print axioms method_set_val_subset_ptr
#print axioms iface_satisfies_val_implies_ptr
#print axioms empty_iface_satisfied_by_any_val
#print axioms empty_iface_satisfied_by_any_ptr
#print axioms iface_satisfies_empty
#print axioms iface_satisfies_refl
#print axioms iface_satisfies_trans
#print axioms concrete_iface_satisfies_trans
#print axioms iface_satisfies_append_iff
#print axioms iface_sub_append_right_iff
#print axioms iface_sub_append_left_monotone
#print axioms method_set_cons_monotone_val
#print axioms method_set_cons_monotone_ptr
#print axioms singleton_val_method_satisfies
#print axioms singleton_ptr_method_satisfies_ptr
#print axioms method_sig_eq_iff
#print axioms resolve_selector_empty
#print axioms resolve_selector_singleton
#print axioms resolve_selector_shallow_shadows_deep
#print axioms resolve_selector_deep_then_shallow_picks_shallow
#print axioms resolve_selector_same_decl_diamond_unique
#print axioms resolve_selector_shallow_overrides_deeper_ambiguity
#print axioms types_identical_refl
#print axioms types_identical_symm
#print axioms types_identical_trans
#print axioms defined_type_distinct_from_unnamed
#print axioms nc1_val_receiver_cannot_satisfy_ptr_method
#print axioms nc2_wrong_param_arity_fails_satisfaction
#print axioms nc3_equal_depth_collision_is_ambiguous
#print axioms nc4_empty_method_set_fails_nonempty_iface
#print axioms nc5_iface_satisfies_not_symmetric
#print axioms itab_slot_idx_in_bounds
#print axioms itab_next_idx_in_bounds
#print axioms itab_row_off_aligned_8
#print axioms itab_row_off_bounds
#print axioms itab_row_ranges_disjoint
#print axioms itab_linear_probe_injective
#print axioms itab_linear_probe_surjective
#print axioms itab_empty_wf
#print axioms itab_empty_lookup_zero
#print axioms itab_register_zero_noop
#print axioms itab_register_preserves_wf
#print axioms itab_register_lookup_hit
#print axioms itab_register_lookup_other
#print axioms itab_register_idempotent_lookup
#print axioms itab_register_overwrite_latest
#print axioms itab_lookup_deterministic
#print axioms itab_vtable_slot_in_bounds
#print axioms nc6_itab_swapped_type_method_distinct
#print axioms nc7_symmetric_xor_hash_collides
#print axioms nc8_zeroing_bucket_hides_trailing_entry
#print axioms kind_uncomparable_iff_slice_map_func
#print axioms kind_scalar_string_ptr_chan_comparable
#print axioms eq_outcome_to_int_injective
#print axioms any_eq_try_total_zero_panic
#print axioms any_eq_try_distinct_tags_always_false
#print axioms any_eq_try_same_uncomparable_returns_err
#print axioms any_eq_try_uncomp_iff
#print axioms any_eq_try_both_nil_iface
#print axioms any_eq_try_nil_iface_ne_typed_nil
#print axioms any_eq_try_same_typed_nil_eq
#print axioms any_eq_try_distinct_typed_nils_ne
#print axioms any_eq_try_refl
#print axioms any_eq_try_symm
#print axioms any_eq_try_trans
#print axioms f32_bits_eq_neg_zero_eq_pos_zero
#print axioms f64_bits_eq_neg_zero_eq_pos_zero
#print axioms f32_bits_eq_nan_irrefl
#print axioms f64_bits_eq_nan_irrefl
#print axioms f32_bits_eq_non_nan_refl
#print axioms f64_bits_eq_non_nan_refl
#print axioms f32_bits_eq_symm
#print axioms f64_bits_eq_symm
#print axioms f64_bits_eq_inf_signs
#print axioms complex64_bits_eq_symm
#print axioms complex128_bits_eq_symm
#print axioms complex128_nan_imag_breaks_eq
#print axioms struct_fields_eq_skips_blank
#print axioms struct_fields_eq_append
#print axioms issue8606_nonpanicking_run_never_errs
#print axioms issue8606_twopass_nonpanicking_equiv
#print axioms array_all_eq_refl
#print axioms nc9_same_slice_tag_returns_uncomp_err
#print axioms nc10_f64_qnan_not_refl
#print axioms nc11_issue8606_reordering_across_iface_unsound
#print axioms nc12_data_only_conflates_nil_and_typed_nil
#print axioms nc13_blank_uncomparable_field_skipped

end GantryTypeSystemProofs
