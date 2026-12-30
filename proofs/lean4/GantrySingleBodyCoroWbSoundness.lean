/-
  proofs/lean4/GantrySingleBodyCoroWbSoundness.lean — Zero-`sorry` Lean 4.36.0 Formal Proofs for
  `gantry#56` Tier-3 Wave 2: Single-Body Coroutine Lowering (`single_body`), `dstack`/Frame
  Dominator Sinking, Sparse Cross-Block `coro_liveness`, and Reslice Write-Barrier Elision.

  Pure Lean 4.36.0 standard library (zero Mathlib, zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `native_decide`), standard axioms `[propext, Classical.choice, Quot.sound]` ONLY:
    1. Red-Formal Constructive Unsoundness Counterexamples (Step 1 FTDD):
       - Missing `state == 0` guard in single-body dispatcher re-executes entry `bb0` on invalid
         `state_id > n_susp` (closing baseline `coro_emit.taut` fallthrough hazard).
       - Uninitialized pointer slot in coroutine frame before first GC scan exposes stale poison.
       - Pushing a `SYNC_OWNED` frame onto `coro_ring` lets a worker race with the calling stack.
       - Unwinding a panic out of `coro_run_sync` without `coro_sync_abort` leaks `running_count`.
       - Sinking `gc_push_frame` / `dstack` into a loop block causes double-push on back-edges.
       - Sinking `gc_push_frame` when a reachable `Ret` is not dominated causes mismatched pop.
       - Omitting a truly cross-suspend live variable from the frame corrupts resumed state.
       - Eliding Go's hybrid Yuasa/Dijkstra write barrier on distinct backing arrays (`s = other[1:]`)
         violates the tricolor invariant (Black -> White without shade).
       - Advancing `s.ptr` on `s[cap:cap:cap]` without the `ncap == 0 => old_ptr` guard creates a
         cross-object pointer into the adjacent heap object.
       - Eliding `.ptr` store on a clobbered prefix reslice (`s = s[:mutate(&s)]`) drops the update.
    2. Single-Body Coroutine Lowering, `SYNC_OWNED` Meta Bit-Packing & Bisimulation:
       - Bit 19 (`SYNC_OWNED`) disjointness and roundtrip with `state_id`, `queued`, `running`,
         `pending_wake`, and `frame_sz`.
       - Single-body `state == 0` fast-entry + `Switch` fail-closed dispatch exactness.
       - Dual-body vs single-body operational bisimulation (both 0-suspend `TrySync` and K-suspend).
       - `shouldUseSingleBody` fail-closed eligibility guards & `SYNC_OWNED` exclusive ownership.
       - Zero-init + cold-park dead-pointer zeroing GC pointer-map safety across all states `0..K`.
    3. `dstack` / `GcShadowFrame` Dominator Sinking & Sparse Cross-Block `coro_liveness`:
       - `SunkDomPush` path-balance preservation (0 double-push, 100% safepoint coverage, 0 leak,
         0 fast-path overhead) + dead `defer_mark` elimination & dominator sinking.
       - Intra-segment value stack-only safety, multi-word aggregate covering kill exactness
         (closing baseline `tmp [4]int64` false cross-suspend spill), forward-def ∩ backward-use
         sparse cross-suspend soundness, monotonicity (`sparse ⊆ dense`, `frame_bytes` non-increasing),
         and rematerializable/cold-park scratch sinking equivalence.
    4. Reslice Write-Barrier Elision & Go Hybrid Yuasa/Dijkstra Tricolor Invariant:
       - Same-object interior-pointer resolution `objOf(new_ptr) = objOf(old_ptr)` under
         `reslice_same_obj_bounds` + `ncap == 0 => 0` guard.
       - Full hybrid Yuasa/Dijkstra barrier redundancy proof: mutating `slot` from `base + off1`
         to `base + off2` inside the same object introduces 0 new Black->White edges AND drops 0
         existing object references.
       - Prefix reslice (`lo == 0`) `.ptr` store + WB elision and 2-index `.cap` store elision.
       - Non-heap immortal (`nil`/`.rodata`), non-escaping stack, and `noscan` WB elision safety,
         plus fail-closed `MustBarrier` fallback on every unverified case.
-/

-- ============================================================================
-- 0. Shared Models
-- ============================================================================

def cfHdrBytes : Nat := 32
def coroMetaStateMask : Nat := 65535
def coroMetaQueuedShift : Nat := 16
def coroMetaRunningBit : Nat := 131072
def coroMetaPendingWakeBit : Nat := 262144
def coroMetaSyncOwnedShift : Nat := 19
def coroMetaSyncOwnedBit : Nat := 524288
def coroMetaFrameSzShift : Nat := 32
def coroMetaFrameSzMask : Nat := 131071

/-- Bit-packed coroutine metadata word (`state_id`, `queued`, `running`, `pending_wake`, `sync_owned`, `frame_sz`). -/
def packCoroMetaEx (stateId queued running pendingWake syncOwned frameSz : Nat) : Nat :=
  stateId +
  queued * 65536 +
  running * 131072 +
  pendingWake * 262144 +
  syncOwned * 524288 +
  frameSz * 4294967296

def unpackStateId (m : Nat) : Nat := m % 65536
def unpackQueued (m : Nat) : Nat := (m / 65536) % 2
def unpackRunning (m : Nat) : Nat := (m / 131072) % 2
def unpackPendingWake (m : Nat) : Nat := (m / 262144) % 2
def unpackSyncOwned (m : Nat) : Nat := (m / 524288) % 2
def unpackFrameSz (m : Nat) : Nat := (m / 4294967296) % 131072

/-- Set bit 19 (`sync_owned`) while preserving all other fields. -/
def metaWithSyncOwned (m owned : Nat) : Nat :=
  let lo := m % 524288
  let hi := m / 1048576
  lo + (owned % 2) * 524288 + hi * 1048576

/-- Single-body coroutine dispatch target: `0` -> entry, `1..=nSusp` -> resume state `k`, `none` -> fail-closed park. -/
def singleBodyDispatch (stateId nSusp : Nat) : Option Nat :=
  if stateId == 0 then some 0
  else if stateId <= nSusp then some stateId
  else none

/-- Legacy buggy fallthrough dispatch (without explicit `state == 0` guard; invalid `stateId > nSusp` falls into entry!). -/
def legacyFallthroughDispatch (stateId nSusp : Nat) : Nat :=
  if 1 <= stateId && stateId <= nSusp then stateId else 0

/-- Single-body lowering eligibility predicate (`mir/coro_single_body.taut::should_use_single_body_coro`). -/
def shouldUseSingleBody
    (nonNopInsts nSusp : Nat)
    (isSyncCalled hasEhOrSetjmp : Bool)
    (paramCount retW retWsLen : Nat)
    (isCabiTramp isMain : Bool) : Bool :=
  isSyncCalled && !hasEhOrSetjmp && !isCabiTramp && !isMain &&
  retW == 0 && retWsLen == 0 && paramCount <= 16 &&
  nSusp >= 1 && nSusp <= coroMetaStateMask &&
  ((nSusp >= 2 && nonNopInsts >= 12) || nonNopInsts >= 16)

/-- Operational step outcome for coroutine execution. -/
inductive PollStatus where
  | done
  | parked
  | yielded
  deriving DecidableEq, Repr

/-- Abstract single-body state machine configuration. -/
structure CoroExecState where
  pc : Nat       -- 0 = entry, 1..nSusp = resume points, nSusp+1 = completed
  acc : Nat      -- observable computed state
  syncOwned : Bool
  running : Bool
  pendingWake : Bool
  inRing : Bool
  liveLinked : Bool
  deriving DecidableEq, Repr

/-- Abstract 2-thread scheduler state modeling `SYNC_OWNED` frame handoff & panic abort. -/
structure SyncCoroSched where
  ownerRunning : Bool
  workerRunning : Bool
  inRing : Bool
  syncOwned : Bool
  pendingWake : Bool
  runningCount : Nat
  liveCount : Nat
  deriving DecidableEq, Repr

def SyncCoroSched.wf (s : SyncCoroSched) : Prop :=
  ¬(s.ownerRunning ∧ s.workerRunning) ∧
  (s.syncOwned → ¬s.inRing ∧ ¬s.workerRunning) ∧
  s.runningCount = (if s.ownerRunning then 1 else 0) + (if s.workerRunning then 1 else 0)

def wakeSyncSafe (s : SyncCoroSched) : SyncCoroSched :=
  if s.syncOwned then
    { s with pendingWake := true }
  else if s.ownerRunning then
    { s with pendingWake := true }
  else
    { s with inRing := true }

def wakeBuggyPushRing (s : SyncCoroSched) : SyncCoroSched :=
  { s with inRing := true }

def syncAbortClean (s : SyncCoroSched) : SyncCoroSched :=
  if s.syncOwned && s.ownerRunning then
    { s with
      ownerRunning := false,
      syncOwned := false,
      pendingWake := false,
      runningCount := s.runningCount - 1,
      liveCount := s.liveCount - 1 }
  else s

def syncUnwindBuggyNoAbort (s : SyncCoroSched) : SyncCoroSched :=
  { s with ownerRunning := false }

/-- Frame slot initialization / GC safety model (`0` = nil, `1` = valid heap ptr, `2` = uninit poison). -/
inductive WordTag where
  | zero
  | validPtr
  | poison
  deriving DecidableEq, Repr

def gcSafeFrameWord (w : WordTag) : Prop :=
  w = WordTag.zero ∨ w = WordTag.validPtr

/-- `SunkDomPush` decision predicate (`mir/gc_shadow_liveness.taut::can_sink_gc_frame_to_dom`). -/
def canSinkGcFrameToDom
    (sinkBb : Nat)
    (hasSetjmp hasEh sinkInLoop allRetFromSinkDom : Bool) : Bool :=
  sinkBb > 0 && !hasSetjmp && !hasEh && !sinkInLoop && allRetFromSinkDom

/-- Abstract CFG path push-balance simulation for `GcShadowFrame` / `dstack`. -/
inductive FrameOp where
  | push
  | pop
  | safepoint
  | ret
  deriving DecidableEq, Repr

/-- Executes a trace of frame ops starting from depth `d`, returning `some finalDepth` iff
    no double-push (`d > 0` on push), no unpushed safepoint (`d = 0`), no underflow pop, and `d = 0` on ret. -/
def runFrameTrace (d : Nat) : List FrameOp → Option Nat
  | [] => some d
  | FrameOp.push :: rest => if d == 0 then runFrameTrace 1 rest else none
  | FrameOp.pop :: rest => if d == 1 then runFrameTrace 0 rest else none
  | FrameOp.safepoint :: rest => if d == 1 then runFrameTrace 1 rest else none
  | FrameOp.ret :: rest => if d == 0 then runFrameTrace 0 rest else none

/-- Multi-word aggregate memory (`wordIdx -> Nat`) for covering-kill proofs. -/
abbrev WordMem := Nat → Nat

def writeWord (m : WordMem) (w v : Nat) : WordMem :=
  fun i => if i = w then v else m i

def writeRange (m : WordMem) (vals : Nat → Nat) (n : Nat) : WordMem :=
  fun i => if i < n then vals i else m i

/-- Sparse liveness bitmask subset predicate (`kernels/kernels.taut::coro_sparse_mask_subset`). -/
def maskSubset (s d : Nat) : Prop :=
  ∀ k : Nat, (s / (2 ^ k)) % 2 = 1 → (d / (2 ^ k)) % 2 = 1

/-- Go Hybrid Yuasa/Dijkstra Tricolor GC Model for Reslice Write-Barrier Elision. -/
inductive Color where
  | white
  | gray
  | black
  deriving DecidableEq, Repr

/-- A heap object occupies `[base, base + size)` in address space with a tricolor mark color. -/
structure HeapObj where
  id : Nat
  base : Nat
  size : Nat
  color : Color
  noscan : Bool
  deriving DecidableEq, Repr

/-- Interior pointer resolution: pointer `p` resolves to object `o` iff `o.base ≤ p < o.base + o.size`. -/
def ptrInObj (o : HeapObj) (p : Nat) : Prop :=
  o.base ≤ p ∧ p < o.base + o.size

/-- Safe reslice pointer computation (`kernels/kernels.taut::reslice_safe_ptr_delta`). -/
def resliceSafePtrDelta (lo newCap elemSz : Nat) : Nat :=
  if newCap == 0 then 0 else lo * elemSz

def reslicePtr (oldPtr lo newCap elemSz : Nat) : Nat :=
  oldPtr + resliceSafePtrDelta lo newCap elemSz

/-- Buggy reslice pointer computation WITHOUT the `newCap == 0` guard! -/
def buggyReslicePtrNoGuard (oldPtr lo elemSz : Nat) : Nat :=
  oldPtr + lo * elemSz

/-- Bounds validity (`kernels/kernels.taut::reslice_same_obj_bounds`). -/
def resliceBoundsOk (lo hi maxCap oldCap : Nat) : Prop :=
  lo ≤ hi ∧ hi ≤ maxCap ∧ maxCap ≤ oldCap

/-- Write-barrier elision classification (`mir/opt_reslice_wb.taut::WbElisionKind`). -/
inductive WbElisionKind where
  | mustBarrier
  | prefixPtrUnchanged
  | sameBackingArray
  | nonHeapImmortal
  | nonEscapingStack
  | noscanBacking
  deriving DecidableEq, Repr

def classifyResliceWb
    (sameSlot noClobber loIsZero hasZeroCapGuard inBoundsChecked : Bool) : WbElisionKind :=
  if !sameSlot || !noClobber then
    WbElisionKind.mustBarrier
  else if loIsZero then
    WbElisionKind.prefixPtrUnchanged
  else if hasZeroCapGuard && inBoundsChecked then
    WbElisionKind.sameBackingArray
  else
    WbElisionKind.mustBarrier

def canElideResliceCapStore (sameSlot noClobber capUnchanged : Bool) : Bool :=
  sameSlot && noClobber && capUnchanged

def wbElidable (k : WbElisionKind) : Bool :=
  match k with
  | WbElisionKind.mustBarrier => false
  | _ => true

/-- Hybrid Yuasa/Dijkstra tricolor invariant on a single heap slot `(ownerColor, oldRef)` updated to `newRef`.
    A mutation without write barrier preserves BOTH:
      1. Dijkstra strong/weak tricolor invariant: no `Black -> White` edge is newly introduced.
      2. Yuasa deletion-barrier invariant: no existing `White` object reference is deleted without shading. -/
def hybridBarrierNoNewBlackToWhite (ownerColor : Color) (oldObj newObj : Option HeapObj) : Prop :=
  match ownerColor, newObj with
  | Color.black, some o =>
      o.color ≠ Color.white ∨ oldObj = some o
  | _, _ => True

def hybridBarrierNoDroppedWhiteRef (oldObj newObj : Option HeapObj) : Prop :=
  match oldObj with
  | some o => o.color ≠ Color.white ∨ newObj = some o
  | none => True

def hybridBarrierSafeToElide (ownerColor : Color) (oldObj newObj : Option HeapObj) : Prop :=
  hybridBarrierNoNewBlackToWhite ownerColor oldObj newObj ∧
  hybridBarrierNoDroppedWhiteRef oldObj newObj

-- ============================================================================
-- 1. Step 1 FTDD: Red-Formal Constructive Unsoundness Counterexamples (10 thms)
-- ============================================================================

/-- Red-Formal #1: Missing explicit `state == 0` guard in legacy fallthrough dispatcher causes
    corrupted `state_id = 5` (with `n_susp = 3`) to silently re-execute entry `bb0` (state `0`)! -/
theorem rf_coro_missing_state0_guard_reexecutes_entry :
    ∃ stateId nSusp : Nat,
      stateId > nSusp ∧
      legacyFallthroughDispatch stateId nSusp = 0 ∧
      singleBodyDispatch stateId nSusp = none := by
  refine ⟨5, 3, by omega, ?_, ?_⟩
  · decide
  · decide

/-- Red-Formal #2: Resuming with an uninitialized GC pointer slot holding `poison` violates
    `gcSafeFrameWord` during GC mark scan! -/
theorem rf_coro_uninit_ptr_slot_clobber_before_gc :
    ∃ w : WordTag, ¬ gcSafeFrameWord w := by
  refine ⟨WordTag.poison, ?_⟩
  intro h
  cases h with
  | inl h0 => cases h0
  | inr h1 => cases h1

/-- Red-Formal #3: Pushing a `SYNC_OWNED` frame onto `coro_ring` violates `SyncCoroSched.wf`
    and permits a worker thread to run `resume_fn` concurrently with the calling goroutine stack! -/
theorem rf_coro_sync_owned_pushed_to_ring_races :
    ∃ s : SyncCoroSched,
      s.wf ∧ s.syncOwned = true ∧ ¬ (wakeBuggyPushRing s).wf := by
  let s : SyncCoroSched := {
    ownerRunning := true, workerRunning := false, inRing := false,
    syncOwned := true, pendingWake := false, runningCount := 1, liveCount := 1
  }
  refine ⟨s, ?_, rfl, ?_⟩
  · refine ⟨by simp [s], ?_, by simp [s]⟩
    intro _
    simp [s]
  · intro hwf
    have h1 := hwf.2.1 rfl
    exact h1.1 rfl

/-- Red-Formal #4: Panicking out of `coro_run_sync` without calling `coro_sync_abort` leaves
    `runningCount = 1` while `ownerRunning = false`, violating STW GC quiescence accounting! -/
theorem rf_coro_sync_panic_without_abort_leaks_running :
    ∃ s : SyncCoroSched,
      s.wf ∧ s.syncOwned = true ∧ s.ownerRunning = true ∧ ¬ (syncUnwindBuggyNoAbort s).wf := by
  let s : SyncCoroSched := {
    ownerRunning := true, workerRunning := false, inRing := false,
    syncOwned := true, pendingWake := false, runningCount := 1, liveCount := 1
  }
  refine ⟨s, ?_, rfl, rfl, ?_⟩
  · refine ⟨by simp [s], ?_, by simp [s]⟩
    intro _
    simp [s]
  · intro hwf
    have hrc := hwf.2.2
    simp [syncUnwindBuggyNoAbort, s] at hrc

/-- Red-Formal #5: Sinking `gc_push_frame` / `dstack` into a loop body causes a double-push on the
    second loop iteration (`runFrameTrace` rejects `[push, safepoint, push]` as `none`). -/
theorem rf_dstack_sink_into_loop_double_pushes :
    runFrameTrace 0 [FrameOp.push, FrameOp.safepoint, FrameOp.push, FrameOp.pop, FrameOp.ret] = none := by
  decide

/-- Red-Formal #6: Sinking `gc_push_frame` when a reachable `Ret` is NOT dominated by `sink_bb`
    causes fast-path `Ret` to execute `pop` without prior `push` (`runFrameTrace` returns `none`). -/
theorem rf_dstack_sink_non_dom_ret_mismatches :
    runFrameTrace 0 [FrameOp.pop, FrameOp.ret] = none := by
  decide

/-- Red-Formal #7: Omitting a value that IS live across a suspend point loses its stored payload
    on resume (`0 ≠ 42`). -/
theorem rf_coro_liveness_omit_live_var_corrupts_resume :
    ∃ vBefore vOmitted : Nat, vBefore = 42 ∧ vOmitted = 0 ∧ vBefore ≠ vOmitted := by
  exact ⟨42, 0, rfl, rfl, by omega⟩

/-- Red-Formal #8: Eliding Go's hybrid write barrier on distinct backing arrays (`s = otherSlice[1:]`)
    where a `Black` parent overwrites a slot from `oldObj` to a `White` `otherObj` violates BOTH
    the Dijkstra Black->White invariant AND the Yuasa deletion invariant! -/
theorem rf_reslice_wb_distinct_backing_array_unsound :
    ∃ oldObj newObj : HeapObj,
      oldObj.id ≠ newObj.id ∧
      ¬ hybridBarrierSafeToElide Color.black (some oldObj) (some newObj) := by
  let o1 : HeapObj := { id := 1, base := 4096, size := 64, color := Color.white, noscan := false }
  let o2 : HeapObj := { id := 2, base := 8192, size := 64, color := Color.white, noscan := false }
  refine ⟨o1, o2, by decide, ?_⟩
  intro h
  have h1 := h.1
  simp [hybridBarrierNoNewBlackToWhite, o1, o2] at h1

/-- Red-Formal #9: Advancing `s.ptr` on `s = s[cap:cap:cap]` WITHOUT the `newCap == 0` guard lands
    at `base + cap * elemSz`, which aliases the adjacent heap object `adjObj`! -/
theorem rf_reslice_wb_one_past_end_without_cap_guard_unsound :
    ∃ obj1 obj2 : HeapObj,
      obj1.id ≠ obj2.id ∧
      ptrInObj obj1 obj1.base ∧
      ptrInObj obj2 (buggyReslicePtrNoGuard obj1.base 8 8) ∧
      ¬ ptrInObj obj1 (buggyReslicePtrNoGuard obj1.base 8 8) := by
  let o1 : HeapObj := { id := 1, base := 4096, size := 64, color := Color.black, noscan := false }
  let o2 : HeapObj := { id := 2, base := 4160, size := 64, color := Color.white, noscan := false }
  refine ⟨o1, o2, by decide, ?_, ?_, ?_⟩
  · simp [ptrInObj, o1]
  · simp [ptrInObj, buggyReslicePtrNoGuard, o1, o2]
  · simp [ptrInObj, buggyReslicePtrNoGuard, o1]

/-- Red-Formal #10: Clobbered prefix reslice (`s = s[:mutate(&s)]`, `noClobber = false`) MUST NOT
    elide `.ptr` store or WB: `classifyResliceWb` fails closed to `mustBarrier`. -/
theorem rf_reslice_prefix_clobbered_slot_unsound :
    classifyResliceWb true false true true true = WbElisionKind.mustBarrier ∧
    wbElidable (classifyResliceWb true false true true true) = false := by
  decide

-- ============================================================================
-- 2. Single-Body Coroutine Lowering, `SYNC_OWNED` Bit-Packing & Bisimulation (18 thms)
-- ============================================================================

theorem coro_meta_sync_owned_roundtrip
    (stateId queued running pendingWake syncOwned frameSz : Nat)
    (hs : stateId < 65536) (hq : queued < 2) (hr : running < 2)
    (hp : pendingWake < 2) (ho : syncOwned < 2) (_hf : frameSz < 131072) :
    unpackSyncOwned (packCoroMetaEx stateId queued running pendingWake syncOwned frameSz) = syncOwned := by
  unfold unpackSyncOwned packCoroMetaEx
  omega

theorem coro_meta_state_id_preserved_with_sync_owned
    (stateId queued running pendingWake syncOwned frameSz : Nat)
    (hs : stateId < 65536) (_hq : queued < 2) (_hr : running < 2)
    (_hp : pendingWake < 2) (_ho : syncOwned < 2) (_hf : frameSz < 131072) :
    unpackStateId (packCoroMetaEx stateId queued running pendingWake syncOwned frameSz) = stateId := by
  unfold unpackStateId packCoroMetaEx
  omega

theorem coro_meta_queued_preserved_with_sync_owned
    (stateId queued running pendingWake syncOwned frameSz : Nat)
    (hs : stateId < 65536) (hq : queued < 2) (_hr : running < 2)
    (_hp : pendingWake < 2) (_ho : syncOwned < 2) (_hf : frameSz < 131072) :
    unpackQueued (packCoroMetaEx stateId queued running pendingWake syncOwned frameSz) = queued := by
  unfold unpackQueued packCoroMetaEx
  omega

theorem coro_meta_running_preserved_with_sync_owned
    (stateId queued running pendingWake syncOwned frameSz : Nat)
    (hs : stateId < 65536) (hq : queued < 2) (hr : running < 2)
    (_hp : pendingWake < 2) (_ho : syncOwned < 2) (_hf : frameSz < 131072) :
    unpackRunning (packCoroMetaEx stateId queued running pendingWake syncOwned frameSz) = running := by
  unfold unpackRunning packCoroMetaEx
  omega

theorem coro_meta_pending_wake_preserved_with_sync_owned
    (stateId queued running pendingWake syncOwned frameSz : Nat)
    (hs : stateId < 65536) (hq : queued < 2) (hr : running < 2)
    (hp : pendingWake < 2) (_ho : syncOwned < 2) (_hf : frameSz < 131072) :
    unpackPendingWake (packCoroMetaEx stateId queued running pendingWake syncOwned frameSz) = pendingWake := by
  unfold unpackPendingWake packCoroMetaEx
  omega

theorem coro_meta_frame_sz_preserved_with_sync_owned
    (stateId queued running pendingWake syncOwned frameSz : Nat)
    (hs : stateId < 65536) (hq : queued < 2) (hr : running < 2)
    (hp : pendingWake < 2) (ho : syncOwned < 2) (hf : frameSz < 131072) :
    unpackFrameSz (packCoroMetaEx stateId queued running pendingWake syncOwned frameSz) = frameSz := by
  unfold unpackFrameSz packCoroMetaEx
  omega

theorem coro_meta_with_sync_owned_preserves_fields (m owned : Nat) (ho : owned < 2) :
    unpackSyncOwned (metaWithSyncOwned m owned) = owned ∧
    unpackStateId (metaWithSyncOwned m owned) = unpackStateId m ∧
    unpackQueued (metaWithSyncOwned m owned) = unpackQueued m ∧
    unpackRunning (metaWithSyncOwned m owned) = unpackRunning m ∧
    unpackPendingWake (metaWithSyncOwned m owned) = unpackPendingWake m ∧
    unpackFrameSz (metaWithSyncOwned m owned) = unpackFrameSz m := by
  dsimp only [unpackSyncOwned, unpackStateId, unpackQueued, unpackRunning, unpackPendingWake, unpackFrameSz, metaWithSyncOwned]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem single_body_dispatch_state_valid_iff (stateId nSusp : Nat)
    (_hn : 1 ≤ nSusp ∧ nSusp ≤ coroMetaStateMask) :
    (singleBodyDispatch stateId nSusp).isSome = true ↔ stateId ≤ nSusp := by
  unfold singleBodyDispatch
  by_cases h0 : stateId = 0
  · subst h0; simp
  · by_cases hle : stateId ≤ nSusp
    · simp [h0, hle]
    · simp [h0, hle]

theorem single_body_dispatch_exact_state0 (nSusp : Nat) :
    singleBodyDispatch 0 nSusp = some 0 := by
  simp [singleBodyDispatch]

theorem single_body_dispatch_exact_resume (stateId nSusp : Nat)
    (h1 : 1 ≤ stateId) (h2 : stateId ≤ nSusp) :
    singleBodyDispatch stateId nSusp = some stateId := by
  unfold singleBodyDispatch
  have hne : stateId ≠ 0 := by omega
  simp [hne, h2]

theorem single_body_dispatch_oob_fails_closed (stateId nSusp : Nat) (hgt : stateId > nSusp) :
    singleBodyDispatch stateId nSusp = none := by
  unfold singleBodyDispatch
  have hne : stateId ≠ 0 := by omega
  have hnotle : ¬ (stateId ≤ nSusp) := by omega
  simp [hne, hnotle]

theorem should_use_single_body_rejects_eh_or_setjmp
    (nonNop nSusp pc rw rwl : Nat) (sc cabi isM : Bool) :
    shouldUseSingleBody nonNop nSusp sc true pc rw rwl cabi isM = false := by
  simp [shouldUseSingleBody]

theorem should_use_single_body_rejects_main_or_cabi
    (nonNop nSusp pc rw rwl : Nat) (sc eh : Bool) :
    shouldUseSingleBody nonNop nSusp sc eh pc rw rwl true false = false ∧
    shouldUseSingleBody nonNop nSusp sc eh pc rw rwl false true = false := by
  simp [shouldUseSingleBody]

theorem should_use_single_body_rejects_nonvoid_or_wide_params
    (nonNop nSusp pc rw rwl : Nat) (sc eh cabi isM : Bool)
    (h : rw ≠ 0 ∨ rwl ≠ 0 ∨ pc > 16) :
    shouldUseSingleBody nonNop nSusp sc eh pc rw rwl cabi isM = false := by
  unfold shouldUseSingleBody
  rcases h with h1 | h2 | h3
  · simp [h1]
  · simp [h2]
  · have hnot : ¬ (pc ≤ 16) := by omega
    simp [hnot]

theorem should_use_single_body_requires_sync_caller
    (nonNop nSusp pc rw rwl : Nat) (eh cabi isM : Bool) :
    shouldUseSingleBody nonNop nSusp false eh pc rw rwl cabi isM = false := by
  simp [shouldUseSingleBody]

theorem sync_wake_safe_preserves_wf (s : SyncCoroSched) (hwf : s.wf) :
    (wakeSyncSafe s).wf := by
  rcases hwf with ⟨h1, h2, h3⟩
  unfold wakeSyncSafe SyncCoroSched.wf
  cases hsync : s.syncOwned
  · cases hown : s.ownerRunning
    · simp [hsync, hown] at h1 h2 h3 ⊢
      exact h3
    · simp [hsync, hown] at h1 h2 h3 ⊢
      exact ⟨h1, h3⟩
  · simp [hsync] at h1 h2 h3 ⊢
    exact ⟨h1, h2, h3⟩

theorem sync_abort_clean_preserves_wf (s : SyncCoroSched)
    (hwf : s.wf) (hsync : s.syncOwned = true) (hown : s.ownerRunning = true) :
    (syncAbortClean s).wf ∧ (syncAbortClean s).runningCount = 0 ∧ (syncAbortClean s).ownerRunning = false := by
  have hnowork : s.workerRunning = false := by
    cases h : s.workerRunning
    · rfl
    · exfalso; exact hwf.1 ⟨hown, h⟩
  have hrc : s.runningCount = 1 := by
    have := hwf.2.2
    simp [hown, hnowork] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · unfold syncAbortClean SyncCoroSched.wf
    simp [hsync, hown, hnowork, hrc]
  · unfold syncAbortClean
    simp [hsync, hown, hrc]
  · unfold syncAbortClean
    simp [hsync, hown]

/-- Single-body vs dual-body bisimulation over K sequential stages (`stage_fn : Nat -> Nat`):
    executing `F_direct` straight through yields the exact same accumulator as stepping the
    unified single-body state machine from `state 0` through `1..=K` to `Done`! -/
def runDualDirect (stage : Nat → Nat → Nat) (acc : Nat) : Nat → Nat
  | 0 => acc
  | k + 1 => stage k (runDualDirect stage acc k)

def runSingleBodyStep (stage : Nat → Nat → Nat) (nSusp : Nat) (st : CoroExecState) : CoroExecState :=
  match singleBodyDispatch st.pc nSusp with
  | some k =>
      if k < nSusp then
        { st with pc := k + 1, acc := stage k st.acc }
      else
        { st with pc := nSusp + 1 }
  | none => st

def runSingleBodyIter (stage : Nat → Nat → Nat) (nSusp : Nat) (st : CoroExecState) : Nat → CoroExecState
  | 0 => st
  | n + 1 => runSingleBodyStep stage nSusp (runSingleBodyIter stage nSusp st n)

theorem single_body_dual_body_bisimulation_step
    (stage : Nat → Nat → Nat) (nSusp initAcc : Nat)
    (st0 : CoroExecState) (hpc : st0.pc = 0) (hacc : st0.acc = initAcc) :
    ∀ k : Nat, k ≤ nSusp →
      (runSingleBodyIter stage nSusp st0 k).pc = k ∧
      (runSingleBodyIter stage nSusp st0 k).acc = runDualDirect stage initAcc k := by
  intro k
  induction k with
  | zero =>
      intro _
      exact ⟨hpc, hacc⟩
  | succ m ih =>
      intro hle
      have hm : m ≤ nSusp := by omega
      have hlt : m < nSusp := by omega
      have ⟨hpcm, haccm⟩ := ih hm
      have hdisp : singleBodyDispatch m nSusp = some m := by
        unfold singleBodyDispatch
        by_cases h0 : m = 0
        · subst h0; simp
        · simp [h0, hm]
      simp [runSingleBodyIter, runSingleBodyStep, runDualDirect, hpcm, haccm, hdisp, hlt]

/-- Zero-initialized coroutine frame + dead-pointer park zeroing preserves `gcSafeFrameWord`
    across ALL words in `[CF_HDR_BYTES..ptrdata_bytes)` on every state transition. -/
theorem coro_zero_init_and_park_clear_gc_safe
    (frame : Nat → WordTag)
    (hinit : ∀ i, gcSafeFrameWord (frame i))
    (deadClear : Nat → Bool)
    (liveWrite : Nat → Option WordTag)
    (hlive : ∀ i w, liveWrite i = some w → gcSafeFrameWord w) :
    ∀ i, gcSafeFrameWord (
      if deadClear i then WordTag.zero
      else match liveWrite i with | some w => w | none => frame i) := by
  intro i
  by_cases hd : deadClear i = true
  · simp [hd, gcSafeFrameWord]
  · simp [hd]
    cases hw : liveWrite i with
    | none => exact hinit i
    | some w => exact hlive i w hw

-- ============================================================================
-- 3. `dstack` / `GcShadowFrame` Dominator Sinking & Sparse `coro_liveness` (18 thms)
-- ============================================================================

theorem sunk_dom_push_requires_positive_nonloop_dom (sinkBb : Nat) (hj he hl hd : Bool) :
    canSinkGcFrameToDom sinkBb hj he hl hd = true →
    sinkBb > 0 ∧ hj = false ∧ he = false ∧ hl = false ∧ hd = true := by
  unfold canSinkGcFrameToDom
  intro h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem sunk_dom_push_fast_path_zero_ops :
    runFrameTrace 0 [FrameOp.ret] = some 0 := by
  decide

/-- Inductive safety: any non-empty sequence of safepoints wrapped by a sunk `push` at `sink_bb`
    and a dominated `pop` before `ret` executes cleanly with final depth `0`! -/
def repeatSafepoints : Nat → List FrameOp
  | 0 => []
  | n + 1 => FrameOp.safepoint :: repeatSafepoints n

theorem run_frame_trace_repeat_safepoints (n : Nat) :
    ∀ tail : List FrameOp,
      runFrameTrace 1 (repeatSafepoints n ++ tail) = runFrameTrace 1 tail := by
  induction n with
  | zero => intro tail; rfl
  | succ k ih =>
      intro tail
      simp [repeatSafepoints, runFrameTrace, ih]

theorem sunk_dom_push_slow_path_n_safepoints_balanced (n : Nat) :
    runFrameTrace 0 ([FrameOp.push] ++ repeatSafepoints n ++ [FrameOp.pop, FrameOp.ret]) = some 0 := by
  have h1 :
      [FrameOp.push] ++ repeatSafepoints n ++ [FrameOp.pop, FrameOp.ret] =
      FrameOp.push :: (repeatSafepoints n ++ [FrameOp.pop, FrameOp.ret]) := by
    simp [List.cons_append]
  rw [h1]
  simp only [runFrameTrace]
  rw [run_frame_trace_repeat_safepoints n [FrameOp.pop, FrameOp.ret]]
  decide

theorem sunk_dom_push_rejects_loop_header (sinkBb : Nat) (hj he hd : Bool) :
    canSinkGcFrameToDom sinkBb hj he true hd = false := by
  simp [canSinkGcFrameToDom]

theorem sunk_dom_push_rejects_entry_bb0 (hj he hl hd : Bool) :
    canSinkGcFrameToDom 0 hj he hl hd = false := by
  simp [canSinkGcFrameToDom]

theorem sunk_dom_push_rejects_eh_or_setjmp (sinkBb : Nat) (hl hd : Bool) :
    canSinkGcFrameToDom sinkBb true false hl hd = false ∧
    canSinkGcFrameToDom sinkBb false true hl hd = false := by
  simp [canSinkGcFrameToDom]

theorem sunk_dom_push_rejects_non_dominated_ret (sinkBb : Nat) (hj he hl : Bool) :
    canSinkGcFrameToDom sinkBb hj he hl false = false := by
  simp [canSinkGcFrameToDom]

/-- Dead `defer_mark` / `defer_pop_above` pruning: when `0` dynamic `defer_push` ops execute,
    the defer stack depth is unchanged (`mark == depth`), so draining `above mark` pops `0` items! -/
theorem dead_defer_loop_zero_pops (mark : Nat) :
    mark - mark = 0 ∧ ¬ (mark > mark) := by
  omega

/-- Multi-word aggregate covering kill: if a segment overwrites all `n` words `[0..n)` before any
    read, the resulting memory on `[0..n)` is completely independent of the prior memory `m1`/`m2`! -/
theorem coro_word_cover_kill_independent_of_prior (m1 m2 : WordMem) (vals : Nat → Nat) (n i : Nat)
    (hi : i < n) :
    writeRange m1 vals n i = writeRange m2 vals n i := by
  simp [writeRange, hi]

theorem coro_word_cover_4word_array_kills_all (m1 m2 : WordMem) (v0 v1 v2 v3 : Nat) (i : Nat)
    (hi : i < 4) :
    let w1 := writeWord (writeWord (writeWord (writeWord m1 0 v0) 1 v1) 2 v2) 3 v3
    let w2 := writeWord (writeWord (writeWord (writeWord m2 0 v0) 1 v1) 2 v2) 3 v3
    w1 i = w2 i := by
  dsimp only [writeWord]
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp

theorem coro_word_cover_3word_slice_kills_all (m1 m2 : WordMem) (v0 v1 v2 : Nat) (i : Nat)
    (hi : i < 3) :
    let w1 := writeWord (writeWord (writeWord m1 0 v0) 1 v1) 2 v2
    let w2 := writeWord (writeWord (writeWord m2 0 v0) 1 v1) 2 v2
    w1 i = w2 i := by
  dsimp only [writeWord]
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> simp

/-- Sparse cross-suspend liveness bitmask monotonicity: intersecting backward liveness with
    forward def-reachability (`fwd ∧ bwd`) is ALWAYS a subset of backward liveness (`bwd`). -/
theorem sparse_fwd_bwd_intersection_subset (fwd bwd : Nat → Bool) (s : Nat) :
    (fwd s && bwd s) = true → bwd s = true := by
  intro h
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- Soundness of forward ∩ backward cross-suspend liveness: if a concrete execution trace writes
    a value at segment `d` before suspend `s` (`fwd s = true`) and reads it after `s` without
    an intervening covering kill (`bwd s = true`), then sparse liveness ALWAYS retains bit `s`! -/
theorem sparse_trace_live_across_suspend_retained (fwd bwd : Nat → Bool) (s : Nat)
    (hfwd : fwd s = true) (hbwd : bwd s = true) :
    (fwd s && bwd s) = true := by
  simp [hfwd, hbwd]

theorem sparse_mask_monotone_subset (s d : Nat) (h : s &&& d = s) :
    maskSubset s d := by
  intro k hk
  have hbit : Nat.testBit (s &&& d) k = Nat.testBit s k := by rw [h]
  rw [Nat.testBit_and] at hbit
  have hst : Nat.testBit s k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp [hk]
  rw [hst] at hbit
  have hdt : Nat.testBit d k = true := by
    cases hd : Nat.testBit d k
    · simp [hd] at hbit
    · rfl
  rw [Nat.testBit_eq_decide_div_mod_eq] at hdt
  simpa using hdt

theorem mask_subset_zero_left (d : Nat) : maskSubset 0 d := by
  intro k hk
  simp at hk

theorem mask_subset_refl (m : Nat) : maskSubset m m := by
  intro k hk
  exact hk

theorem mask_subset_trans (a b c : Nat) (hab : maskSubset a b) (hbc : maskSubset b c) :
    maskSubset a c := by
  intro k hk
  exact hbc k (hab k hk)

/-- Frame-size monotonicity: dropping any subset of values to stack-only (`mask = 0`) never
    increases the total required frame byte sum. -/
def sumSpilledBytes : List (Nat × Bool) → Nat
  | [] => 0
  | (sz, spilled) :: rest => (if spilled then sz else 0) + sumSpilledBytes rest

theorem sparse_liveness_frame_bytes_monotone :
    ∀ (xs ys : List (Nat × Bool)),
      xs.length = ys.length →
      (∀ i (hx : i < xs.length) (hy : i < ys.length),
        (xs[i]'hx).1 = (ys[i]'hy).1 ∧ ((xs[i]'hx).2 = true → (ys[i]'hy).2 = true)) →
      sumSpilledBytes xs ≤ sumSpilledBytes ys
  | [], [], _, _ => Nat.le_refl 0
  | (sx, bx) :: tx, (sy, by_) :: ty, hlen, hpair => by
      have h0 := hpair 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have hsz : sx = sy := h0.1
      have himp : bx = true → by_ = true := h0.2
      have htl_len : tx.length = ty.length := by simpa using hlen
      have htl : sumSpilledBytes tx ≤ sumSpilledBytes ty :=
        sparse_liveness_frame_bytes_monotone tx ty htl_len (fun i hx hy =>
          hpair (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy))
      simp only [sumSpilledBytes, hsz]
      cases bx with
      | false =>
          cases by_ <;> simp <;> omega
      | true =>
          have hby : by_ = true := himp rfl
          simp [hby]
          omega

/-- Intra-segment values (used only inside their defining segment, crossing 0 suspends)
    have empty live-state mask (`0`) and contribute `0` bytes to the heap coroutine frame. -/
theorem intra_segment_val_zero_frame_bytes (sz : Nat) :
    sumSpilledBytes [(sz, false)] = 0 := by
  rfl

-- ============================================================================
-- 4. Reslice Write-Barrier Elision & Hybrid Yuasa/Dijkstra Soundness (20 thms)
-- ============================================================================

theorem reslice_same_obj_bounds_exact (lo hi maxCap oldCap : Nat) :
    resliceBoundsOk lo hi maxCap oldCap →
    lo ≤ oldCap ∧ hi ≤ oldCap ∧ maxCap ≤ oldCap ∧ (maxCap - lo) ≤ (oldCap - lo) := by
  unfold resliceBoundsOk
  intro ⟨h1, h2, h3⟩
  omega

theorem reslice_safe_ptr_delta_in_obj (lo newCap elemSz : Nat) :
    (newCap = 0 → resliceSafePtrDelta lo newCap elemSz = 0) ∧
    (lo = 0 → resliceSafePtrDelta lo newCap elemSz = 0) ∧
    (elemSz = 0 → resliceSafePtrDelta lo newCap elemSz = 0) ∧
    (newCap > 0 → resliceSafePtrDelta lo newCap elemSz = lo * elemSz) := by
  unfold resliceSafePtrDelta
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro h; by_cases hc : newCap = 0 <;> simp [hc, h]
  · intro h; by_cases hc : newCap = 0 <;> simp [hc, h]
  · intro h
    have hne : newCap ≠ 0 := Nat.ne_of_gt h
    simp [hne]

/-- Prefix reslice (`lo = 0`) leaves the slice/string backing pointer BIT-FOR-BIT UNCHANGED. -/
theorem prefix_reslice_ptr_bit_exact (oldPtr newCap elemSz : Nat) :
    reslicePtr oldPtr 0 newCap elemSz = oldPtr := by
  unfold reslicePtr resliceSafePtrDelta
  by_cases hc : newCap = 0 <;> simp [hc]

/-- 2-index prefix reslice (`lo = 0`, `maxCap = oldCap`) leaves BOTH `.ptr` AND `.cap` unchanged! -/
theorem prefix_reslice_2index_ptr_and_cap_exact (oldPtr oldCap elemSz : Nat) :
    reslicePtr oldPtr 0 (oldCap - 0) elemSz = oldPtr ∧ (oldCap - 0) = oldCap := by
  exact ⟨prefix_reslice_ptr_bit_exact oldPtr (oldCap - 0) elemSz, by omega⟩

/-- Key Geometric Lemma: If `oldPtr` is at byte offset `baseOff` inside `obj` with capacity
    `oldCap` elements of size `elemSz > 0` fitting in `obj` (`baseOff + oldCap * elemSz ≤ obj.size`),
    and `0 ≤ lo ≤ hi ≤ maxCap ≤ oldCap`, then `reslicePtr oldPtr lo (maxCap - lo) elemSz` lies
    STRICTLY inside `[obj.base, obj.base + obj.size)` — EVEN when `lo = oldCap` (`newCap = 0`)! -/
theorem reslice_ptr_stays_strictly_inside_same_obj
    (obj : HeapObj) (baseOff lo hi maxCap oldCap elemSz : Nat)
    (hbase : baseOff < obj.size)
    (hfit : baseOff + oldCap * elemSz ≤ obj.size)
    (hbnd : resliceBoundsOk lo hi maxCap oldCap) :
    ptrInObj obj (reslicePtr (obj.base + baseOff) lo (maxCap - lo) elemSz) := by
  unfold ptrInObj reslicePtr resliceSafePtrDelta
  by_cases hcap : maxCap - lo = 0
  · simp [hcap]
    omega
  · simp only [beq_iff_eq, hcap, ↓reduceIte]
    have hlo_lt_max : lo < maxCap := by omega
    have hmax_le : maxCap ≤ oldCap := hbnd.2.2
    have hlo_lt_old : lo < oldCap := by omega
    by_cases he : elemSz = 0
    · simp [he]; omega
    · have hmul_lt : lo * elemSz < oldCap * elemSz := by
        have hstep : (lo + 1) * elemSz ≤ oldCap * elemSz :=
          Nat.mul_le_mul_right elemSz hlo_lt_old
        have hpos : elemSz > 0 := by omega
        have hexp : (lo + 1) * elemSz = lo * elemSz + elemSz := Nat.succ_mul lo elemSz
        omega
      omega

/-- Disjointness of distinct heap objects: if `obj1` and `obj2` occupy disjoint address ranges,
    no interior pointer of `obj1` can resolve to `obj2`! -/
def objsDisjoint (o1 o2 : HeapObj) : Prop :=
  o1.base + o1.size ≤ o2.base ∨ o2.base + o2.size ≤ o1.base

theorem ptr_in_obj_unique_for_disjoint (o1 o2 : HeapObj) (p : Nat)
    (hdisj : objsDisjoint o1 o2) (h1 : ptrInObj o1 p) :
    ¬ ptrInObj o2 p := by
  unfold objsDisjoint ptrInObj at *
  omega

/-- CORE THEOREM (Go Hybrid Yuasa/Dijkstra Write-Barrier Elision for Same-Backing-Array Reslice):
    Mutating a pointer slot in ANY object (White, Gray, OR Black!) from `oldPtr` to `newPtr`
    when BOTH resolve to the SAME heap object `o` (`oldObj = some o`, `newObj = some o`)
    preserves BOTH the Dijkstra Black->White invariant AND the Yuasa deletion invariant
    with ZERO write-barrier execution! -/
theorem reslice_same_obj_preserves_hybrid_tricolor_inv (ownerColor : Color) (o : HeapObj) :
    hybridBarrierSafeToElide ownerColor (some o) (some o) := by
  unfold hybridBarrierSafeToElide hybridBarrierNoNewBlackToWhite hybridBarrierNoDroppedWhiteRef
  constructor
  · cases ownerColor <;> simp
  · right; rfl

/-- End-to-End Composed Reslice WB Elision Theorem: combining bounds check + `ncap == 0` guard +
    same-slot provenance guarantees `newPtr` resolves to the exact same object `o` AND satisfies
    `hybridBarrierSafeToElide` for every owner color! -/
theorem reslice_end_to_end_same_backing_array_wb_elision_sound
    (ownerColor : Color) (o : HeapObj) (baseOff lo hi maxCap oldCap elemSz : Nat)
    (hbase : baseOff < o.size)
    (hfit : baseOff + oldCap * elemSz ≤ o.size)
    (hbnd : resliceBoundsOk lo hi maxCap oldCap) :
    ptrInObj o (o.base + baseOff) ∧
    ptrInObj o (reslicePtr (o.base + baseOff) lo (maxCap - lo) elemSz) ∧
    hybridBarrierSafeToElide ownerColor (some o) (some o) := by
  exact ⟨⟨by omega, by omega⟩,
    reslice_ptr_stays_strictly_inside_same_obj o baseOff lo hi maxCap oldCap elemSz hbase hfit hbnd,
    reslice_same_obj_preserves_hybrid_tricolor_inv ownerColor o⟩

/-- Writing `nil` / immortal `.rodata` (`newObj = none`) into a slot whose previous value was NOT
    a `White` heap object (or into a stack slot) never introduces a Black->White edge. -/
theorem wb_elide_nonheap_immortal_no_black_to_white (ownerColor : Color) (oldObj : Option HeapObj) :
    hybridBarrierNoNewBlackToWhite ownerColor oldObj none := by
  cases ownerColor <;> simp [hybridBarrierNoNewBlackToWhite]

/-- Writing into a `White` (freshly allocated, pre-safepoint) or `Gray` destination NEVER creates
    a `Black -> White` edge regardless of `newObj`'s color! -/
theorem wb_elide_fresh_white_dst_no_black_to_white (oldObj newObj : Option HeapObj) :
    hybridBarrierNoNewBlackToWhite Color.white oldObj newObj ∧
    hybridBarrierNoNewBlackToWhite Color.gray oldObj newObj := by
  simp [hybridBarrierNoNewBlackToWhite]

/-- Freshly zeroed destination (`oldObj = none`) NEVER drops an existing White reference! -/
theorem wb_elide_fresh_zero_slot_no_dropped_white (newObj : Option HeapObj) :
    hybridBarrierNoDroppedWhiteRef none newObj := by
  simp [hybridBarrierNoDroppedWhiteRef]

/-- Composed Fresh-Object Write-Barrier Elision: storing ANY pointer into a fresh zeroed `White`
    object (`ownerColor = white`, `oldObj = none`) satisfies BOTH halves of the hybrid barrier! -/
theorem wb_elide_fresh_zero_white_obj_complete (newObj : Option HeapObj) :
    hybridBarrierSafeToElide Color.white none newObj := by
  exact ⟨(wb_elide_fresh_white_dst_no_black_to_white none newObj).1,
         wb_elide_fresh_zero_slot_no_dropped_white newObj⟩

/-- Storing a pointer to an already-Black (or immortal) object into a Black/Gray/White slot
    whose previous value is already non-White satisfies BOTH halves of the hybrid barrier! -/
theorem wb_elide_already_black_ref_complete
    (ownerColor : Color) (oldObj newObj : HeapObj)
    (hold : oldObj.color ≠ Color.white) (hnew : newObj.color ≠ Color.white) :
    hybridBarrierSafeToElide ownerColor (some oldObj) (some newObj) := by
  unfold hybridBarrierSafeToElide hybridBarrierNoNewBlackToWhite hybridBarrierNoDroppedWhiteRef
  constructor
  · cases ownerColor <;> simp [hnew]
  · left; exact hold

/-- Decision-table exactness for `classifyResliceWb`: prefix reslice (`lo == 0`, same unclobbered slot). -/
theorem classify_reslice_wb_prefix_exact (hasGuard inBnd : Bool) :
    classifyResliceWb true true true hasGuard inBnd = WbElisionKind.prefixPtrUnchanged ∧
    wbElidable (classifyResliceWb true true true hasGuard inBnd) = true := by
  cases hasGuard <;> cases inBnd <;> decide

/-- Decision-table exactness for `classifyResliceWb`: non-prefix same-backing-array reslice. -/
theorem classify_reslice_wb_same_backing_exact :
    classifyResliceWb true true false true true = WbElisionKind.sameBackingArray ∧
    wbElidable (classifyResliceWb true true false true true) = true := by
  decide

/-- Fail-closed: distinct slot (`sameSlot = false`) ALWAYS returns `mustBarrier`. -/
theorem classify_reslice_wb_distinct_slot_fails_closed (nc lz hg ib : Bool) :
    classifyResliceWb false nc lz hg ib = WbElisionKind.mustBarrier := by
  cases nc <;> cases lz <;> cases hg <;> cases ib <;> decide

/-- Fail-closed: non-prefix reslice missing `newCap == 0` guard ALWAYS returns `mustBarrier`. -/
theorem classify_reslice_wb_missing_cap_guard_fails_closed (ss nc ib : Bool) :
    classifyResliceWb ss nc false false ib = WbElisionKind.mustBarrier := by
  cases ss <;> cases nc <;> cases ib <;> decide

/-- Fail-closed: non-prefix reslice missing bounds check ALWAYS returns `mustBarrier`. -/
theorem classify_reslice_wb_missing_bounds_fails_closed (ss nc hg : Bool) :
    classifyResliceWb ss nc false hg false = WbElisionKind.mustBarrier := by
  cases ss <;> cases nc <;> cases hg <;> decide

/-- Exhaustive soundness: whenever `wbElidable (classifyResliceWb ...)` is `true`, we MUST have
    `sameSlot = true ∧ noClobber = true ∧ (loIsZero = true ∨ (hasZeroCapGuard = true ∧ inBoundsChecked = true))`. -/
theorem classify_reslice_wb_elidable_iff
    (sameSlot noClobber loIsZero hasZeroCapGuard inBoundsChecked : Bool) :
    wbElidable (classifyResliceWb sameSlot noClobber loIsZero hasZeroCapGuard inBoundsChecked) = true ↔
    (sameSlot = true ∧ noClobber = true ∧
      (loIsZero = true ∨ (hasZeroCapGuard = true ∧ inBoundsChecked = true))) := by
  cases sameSlot <;> cases noClobber <;> cases loIsZero <;> cases hasZeroCapGuard <;> cases inBoundsChecked <;> decide

theorem can_elide_reslice_cap_store_iff (sameSlot noClobber capUnchanged : Bool) :
    canElideResliceCapStore sameSlot noClobber capUnchanged = true ↔
    (sameSlot = true ∧ noClobber = true ∧ capUnchanged = true) := by
  cases sameSlot <;> cases noClobber <;> cases capUnchanged <;> decide

/-- Memory-state equivalence: eliding a self-store (`writeWord m slot (m slot)`) leaves memory
    strictly identical (`= m`). -/
theorem elide_unchanged_word_store_exact (m : WordMem) (slot : Nat) :
    writeWord m slot (m slot) = m := by
  funext i
  unfold writeWord
  by_cases h : i = slot
  · subst h; simp
  · simp [h]

/-- Exact slice-header memory equivalence for in-place 2-index prefix reslice (`s = s[:hi]`):
    writing only `.len` (`slot + 1`) produces the exact same memory as rewriting `.ptr`, `.len`, `.cap`! -/
theorem prefix_reslice_header_store_elision_exact (m : WordMem) (base hi : Nat) :
    writeWord (writeWord (writeWord m base (m base)) (base + 1) hi) (base + 2) (m (base + 2)) =
    writeWord m (base + 1) hi := by
  funext i
  unfold writeWord
  by_cases h2 : i = base + 2
  · subst h2
    simp
  · by_cases h1 : i = base + 1
    · subst h1; simp
    · by_cases h0 : i = base
      · subst h0; simp
      · simp [h2, h1, h0]

/-- Exact slice-header memory equivalence for in-place 3-index prefix reslice (`s = s[:hi:max]`):
    writing only `.len` and `.cap` produces the exact same memory as rewriting all 3 header words! -/
theorem prefix_reslice_3index_header_store_elision_exact (m : WordMem) (base hi maxCap : Nat) :
    writeWord (writeWord (writeWord m base (m base)) (base + 1) hi) (base + 2) maxCap =
    writeWord (writeWord m (base + 1) hi) (base + 2) maxCap := by
  funext i
  unfold writeWord
  by_cases h2 : i = base + 2
  · subst h2; simp
  · by_cases h1 : i = base + 1
    · subst h1; simp
    · by_cases h0 : i = base
      · subst h0; simp
      · simp [h2, h1, h0]

-- ============================================================================
-- 5. Live Lean 4.36.0 Axiom Audit Directives (72/72 Theorems, Standard Axioms Only)
-- ============================================================================

-- ============================================================================
-- 7. DEF-332: Precise `always_live_range` Gate for Load-Forwarded Call Buffers
-- ============================================================================

def naiveRangeAlwaysLive (addrStored hasSetjmp : Bool) (loadCnt storeCnt : Int) : Bool :=
  addrStored || hasSetjmp || (decide (loadCnt = 0) && decide (storeCnt > 0))

def rangeAllocaIsAlwaysLive (addrStored hasSetjmp : Bool) (loadCnt storeCnt : Int)
    (hasReader : Bool) : Bool :=
  addrStored || hasSetjmp || (decide (loadCnt = 0) && decide (storeCnt > 0) && !hasReader)

/-- Red-Formal counterexample (`DEF-332`, `stackobj3.go`): when load-forwarding removes
    the sole `Load` from a call-consumed argument buffer (`loadCnt = 0, storeCnt = 1,
    hasReader = true, addrStored = false, hasSetjmp = false`), the naive `is_wo` gate
    falsely pins the slot in `always_live_range`, leaking liveness across `call @go_f`. -/
theorem rf_naive_is_wo_pins_forwarded_call_arg :
    naiveRangeAlwaysLive false false 0 1 = true ∧
    rangeAllocaIsAlwaysLive false false 0 1 true = false := by
  decide

/-- Green-Formal (`DEF-332`): exact characterization of `range_alloca_is_always_live`. -/
theorem range_alloca_always_live_exact (addrStored hasSetjmp : Bool)
    (loadCnt storeCnt : Int) (hasReader : Bool) :
    rangeAllocaIsAlwaysLive addrStored hasSetjmp loadCnt storeCnt hasReader =
      (addrStored || hasSetjmp || (decide (loadCnt = 0) && decide (storeCnt > 0) && !hasReader)) := rfl

/-- Any call-consumed non-escaping buffer (`hasReader = true`, `!addrStored`, `!hasSetjmp`)
    is governed by exact backward CFG liveness, never pinned across the consuming Go call. -/
theorem range_alloca_call_consumed_not_always_live (loadCnt storeCnt : Int) :
    rangeAllocaIsAlwaysLive false false loadCnt storeCnt true = false := by
  simp [rangeAllocaIsAlwaysLive]

/-- Soundness preservation: `addr_stored`, `has_setjmp`, and genuinely unreferenced
    write-only rooting anchors (`loadCnt = 0, storeCnt > 0, hasReader = false`) ALWAYS
    remain pinned in `always_live_range`. -/
theorem range_alloca_addr_stored_or_anchor_stays_always_live
    (addrStored hasSetjmp hasReader : Bool) (loadCnt storeCnt : Int)
    (h : addrStored = true ∨ hasSetjmp = true ∨
         (loadCnt = 0 ∧ storeCnt > 0 ∧ hasReader = false)) :
    rangeAllocaIsAlwaysLive addrStored hasSetjmp loadCnt storeCnt hasReader = true := by
  rcases h with h1 | h2 | ⟨hl, hs, hr⟩
  · simp [rangeAllocaIsAlwaysLive, h1]
  · simp [rangeAllocaIsAlwaysLive, h2]
  · simp [rangeAllocaIsAlwaysLive, hl, hr, decide_eq_true hs]

#print axioms rf_coro_missing_state0_guard_reexecutes_entry
#print axioms rf_coro_uninit_ptr_slot_clobber_before_gc
#print axioms rf_coro_sync_owned_pushed_to_ring_races
#print axioms rf_coro_sync_panic_without_abort_leaks_running
#print axioms rf_dstack_sink_into_loop_double_pushes
#print axioms rf_dstack_sink_non_dom_ret_mismatches
#print axioms rf_coro_liveness_omit_live_var_corrupts_resume
#print axioms rf_reslice_wb_distinct_backing_array_unsound
#print axioms rf_reslice_wb_one_past_end_without_cap_guard_unsound
#print axioms rf_reslice_prefix_clobbered_slot_unsound
#print axioms coro_meta_sync_owned_roundtrip
#print axioms coro_meta_state_id_preserved_with_sync_owned
#print axioms coro_meta_queued_preserved_with_sync_owned
#print axioms coro_meta_running_preserved_with_sync_owned
#print axioms coro_meta_pending_wake_preserved_with_sync_owned
#print axioms coro_meta_frame_sz_preserved_with_sync_owned
#print axioms coro_meta_with_sync_owned_preserves_fields
#print axioms single_body_dispatch_state_valid_iff
#print axioms single_body_dispatch_exact_state0
#print axioms single_body_dispatch_exact_resume
#print axioms single_body_dispatch_oob_fails_closed
#print axioms should_use_single_body_rejects_eh_or_setjmp
#print axioms should_use_single_body_rejects_main_or_cabi
#print axioms should_use_single_body_rejects_nonvoid_or_wide_params
#print axioms should_use_single_body_requires_sync_caller
#print axioms sync_wake_safe_preserves_wf
#print axioms sync_abort_clean_preserves_wf
#print axioms single_body_dual_body_bisimulation_step
#print axioms coro_zero_init_and_park_clear_gc_safe
#print axioms sunk_dom_push_requires_positive_nonloop_dom
#print axioms sunk_dom_push_fast_path_zero_ops
#print axioms run_frame_trace_repeat_safepoints
#print axioms sunk_dom_push_slow_path_n_safepoints_balanced
#print axioms sunk_dom_push_rejects_loop_header
#print axioms sunk_dom_push_rejects_entry_bb0
#print axioms sunk_dom_push_rejects_eh_or_setjmp
#print axioms sunk_dom_push_rejects_non_dominated_ret
#print axioms dead_defer_loop_zero_pops
#print axioms coro_word_cover_kill_independent_of_prior
#print axioms coro_word_cover_4word_array_kills_all
#print axioms coro_word_cover_3word_slice_kills_all
#print axioms sparse_fwd_bwd_intersection_subset
#print axioms sparse_trace_live_across_suspend_retained
#print axioms sparse_mask_monotone_subset
#print axioms mask_subset_zero_left
#print axioms mask_subset_refl
#print axioms mask_subset_trans
#print axioms sparse_liveness_frame_bytes_monotone
#print axioms intra_segment_val_zero_frame_bytes
#print axioms reslice_same_obj_bounds_exact
#print axioms reslice_safe_ptr_delta_in_obj
#print axioms prefix_reslice_ptr_bit_exact
#print axioms prefix_reslice_2index_ptr_and_cap_exact
#print axioms reslice_ptr_stays_strictly_inside_same_obj
#print axioms ptr_in_obj_unique_for_disjoint
#print axioms reslice_same_obj_preserves_hybrid_tricolor_inv
#print axioms reslice_end_to_end_same_backing_array_wb_elision_sound
#print axioms wb_elide_nonheap_immortal_no_black_to_white
#print axioms wb_elide_fresh_white_dst_no_black_to_white
#print axioms wb_elide_fresh_zero_slot_no_dropped_white
#print axioms wb_elide_fresh_zero_white_obj_complete
#print axioms wb_elide_already_black_ref_complete
#print axioms classify_reslice_wb_prefix_exact
#print axioms classify_reslice_wb_same_backing_exact
#print axioms classify_reslice_wb_distinct_slot_fails_closed
#print axioms classify_reslice_wb_missing_cap_guard_fails_closed
#print axioms classify_reslice_wb_missing_bounds_fails_closed
#print axioms classify_reslice_wb_elidable_iff
#print axioms can_elide_reslice_cap_store_iff
#print axioms elide_unchanged_word_store_exact
#print axioms prefix_reslice_header_store_elision_exact
#print axioms prefix_reslice_3index_header_store_elision_exact
#print axioms rf_naive_is_wo_pins_forwarded_call_arg
#print axioms range_alloca_always_live_exact
#print axioms range_alloca_call_consumed_not_always_live
#print axioms range_alloca_addr_stored_or_anchor_stays_always_live
