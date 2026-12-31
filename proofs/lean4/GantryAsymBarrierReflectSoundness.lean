/-
  proofs/lean4/GantryAsymBarrierReflectSoundness.lean — Zero-`sorry` Lean 4.36.0 Formal Proofs for
  Gantry Tier-3 Wave 3 (`gantry#56`):
    1. Asymmetric C-Call Barriers (`SYS_membarrier(MEMBARRIER_CMD_PRIVATE_EXPEDITED)` on Linux,
       `FlushProcessWriteBuffers()` on Windows, Dekker `Release`+`SeqCst` fallback on macOS/restricted
       kernels) + Single-Word `StwSlotLayout.cgo_state` (`DEF-333` split-read race closure).
    2. Closed-World Reflection Method-Table Pruning (`DEF-334` exported-only concrete methods,
       `method_obs_tags` reachability closure, fail-closed `method_names_open` & constant `MethodByName`).
    3. Static `fmt.Sprintf`/`Fprintf`/`Println` & Concrete-Type `encoding/json.Marshal` Type-Dispatch
       Specialization (custom `Stringer`/`Error`/`Marshaler`/`TextMarshaler` guards, verb/tag parity,
       code-size budgets, `nil`-slice vs empty-slice & `cap == len` NoZero safety, fail-closed fallback).

  Pure Lean 4.36.0 standard library (zero Mathlib, zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `native_decide`), standard axioms `[propext, Classical.choice, Quot.sound]` ONLY.
  Follows strict FTDD 4R (Red-Formal counterexamples FIRST -> Green-Formal safety theorems).
-/

-- ============================================================================
-- Section 1: Asymmetric Barrier Capability Probe & Platform Parity
-- ============================================================================

def ASYM_MODE_DEKKER_FALLBACK      : Nat := 0
def ASYM_MODE_LINUX_MEMBARRIER     : Nat := 1
def ASYM_MODE_WIN_FLUSH_BUFFERS    : Nat := 2

def MEMBARRIER_CMD_QUERY                  : Nat := 0
def MEMBARRIER_CMD_PRIVATE_EXPEDITED      : Nat := 8
def MEMBARRIER_CMD_REGISTER_PRIVATE_EXPED : Nat := 16
def LINUX_SYS_MEMBARRIER_X86_64           : Nat := 324
def LINUX_SYS_MEMBARRIER_AARCH64          : Nat := 283

def OS_MACOS   : Nat := 0
def OS_LINUX   : Nat := 1
def OS_WINDOWS : Nat := 2

/-- Pure kernel model of `runtime/stw_cboundary.taut::asym_barrier_probe_mode`. -/
def asymBarrierProbeMode (osKind : Nat) (queryMask : Int) (regRc : Int) : Nat :=
  if osKind = OS_LINUX then
    if queryMask ≥ 0 ∧
       (queryMask.toNat &&& MEMBARRIER_CMD_PRIVATE_EXPEDITED) ≠ 0 ∧
       (queryMask.toNat &&& MEMBARRIER_CMD_REGISTER_PRIVATE_EXPED) ≠ 0 ∧
       regRc = 0 then
      ASYM_MODE_LINUX_MEMBARRIER
    else
      ASYM_MODE_DEKKER_FALLBACK
  else if osKind = OS_WINDOWS then
    ASYM_MODE_WIN_FLUSH_BUFFERS
  else
    ASYM_MODE_DEKKER_FALLBACK

def asymBarrierIsEnabled (mode : Nat) : Bool :=
  mode == ASYM_MODE_LINUX_MEMBARRIER || mode == ASYM_MODE_WIN_FLUSH_BUFFERS

theorem asym_mode_bounds (osKind : Nat) (qMask regRc : Int) :
    asymBarrierProbeMode osKind qMask regRc ≤ 2 := by
  unfold asymBarrierProbeMode ASYM_MODE_DEKKER_FALLBACK ASYM_MODE_LINUX_MEMBARRIER
    ASYM_MODE_WIN_FLUSH_BUFFERS
  split <;> try split
  all_goals omega

theorem asym_probe_macos_always_dekker_fallback (qMask regRc : Int) :
    asymBarrierProbeMode OS_MACOS qMask regRc = ASYM_MODE_DEKKER_FALLBACK ∧
    asymBarrierIsEnabled (asymBarrierProbeMode OS_MACOS qMask regRc) = false := by
  simp [asymBarrierProbeMode, asymBarrierIsEnabled, OS_MACOS, OS_LINUX, OS_WINDOWS,
        ASYM_MODE_DEKKER_FALLBACK, ASYM_MODE_LINUX_MEMBARRIER, ASYM_MODE_WIN_FLUSH_BUFFERS]

theorem asym_probe_windows_always_enabled (qMask regRc : Int) :
    asymBarrierProbeMode OS_WINDOWS qMask regRc = ASYM_MODE_WIN_FLUSH_BUFFERS ∧
    asymBarrierIsEnabled (asymBarrierProbeMode OS_WINDOWS qMask regRc) = true := by
  simp [asymBarrierProbeMode, asymBarrierIsEnabled, OS_LINUX, OS_WINDOWS,
        ASYM_MODE_LINUX_MEMBARRIER, ASYM_MODE_WIN_FLUSH_BUFFERS]

theorem asym_probe_linux_enosys_fails_closed (regRc : Int) :
    asymBarrierProbeMode OS_LINUX (-38) regRc = ASYM_MODE_DEKKER_FALLBACK := by
  simp [asymBarrierProbeMode, OS_LINUX, ASYM_MODE_DEKKER_FALLBACK]

theorem asym_probe_linux_neg_query_fails_closed (qMask regRc : Int) (hq : qMask < 0) :
    asymBarrierProbeMode OS_LINUX qMask regRc = ASYM_MODE_DEKKER_FALLBACK := by
  unfold asymBarrierProbeMode OS_LINUX ASYM_MODE_DEKKER_FALLBACK
  simp only [↓reduceIte]
  split
  · rename_i h; omega
  · rfl

theorem asym_probe_linux_reg_eperm_fails_closed :
    asymBarrierProbeMode OS_LINUX 24 (-1) = ASYM_MODE_DEKKER_FALLBACK := by
  decide

theorem asym_probe_linux_missing_expedited_bit_fails_closed :
    asymBarrierProbeMode OS_LINUX 16 0 = ASYM_MODE_DEKKER_FALLBACK := by
  decide

theorem asym_probe_linux_missing_register_bit_fails_closed :
    asymBarrierProbeMode OS_LINUX 8 0 = ASYM_MODE_DEKKER_FALLBACK := by
  decide

theorem asym_probe_linux_full_support_enables :
    asymBarrierProbeMode OS_LINUX 24 0 = ASYM_MODE_LINUX_MEMBARRIER ∧
    asymBarrierIsEnabled (asymBarrierProbeMode OS_LINUX 24 0) = true := by
  decide

theorem asym_probe_linux_enabled_requires_registered (qMask regRc : Int)
    (h : asymBarrierIsEnabled (asymBarrierProbeMode OS_LINUX qMask regRc) = true) :
    qMask ≥ 0 ∧ regRc = 0 := by
  unfold asymBarrierProbeMode asymBarrierIsEnabled at h
  simp only [OS_LINUX, ↓reduceIte, ASYM_MODE_LINUX_MEMBARRIER, ASYM_MODE_WIN_FLUSH_BUFFERS,
             ASYM_MODE_DEKKER_FALLBACK] at h
  split at h
  · rename_i hcond
    exact ⟨hcond.1, hcond.2.2.2⟩
  · simp at h

theorem asym_probe_unknown_os_fails_closed (osKind : Nat) (qMask regRc : Int)
    (hne1 : osKind ≠ OS_LINUX) (hne2 : osKind ≠ OS_WINDOWS) :
    asymBarrierProbeMode osKind qMask regRc = ASYM_MODE_DEKKER_FALLBACK := by
  unfold asymBarrierProbeMode
  simp [hne1, hne2]

theorem asym_enabled_iff_nonzero_valid (mode : Nat) (hb : mode ≤ 2) :
    asymBarrierIsEnabled mode = true ↔ mode = 1 ∨ mode = 2 := by
  unfold asymBarrierIsEnabled ASYM_MODE_LINUX_MEMBARRIER ASYM_MODE_WIN_FLUSH_BUFFERS
  cases mode with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ m2 =>
      cases m2 with
      | zero => simp
      | succ _ => omega

theorem asym_enabled_out_of_range_fails_closed (mode : Nat) (h : mode ≥ 3) :
    asymBarrierIsEnabled mode = false := by
  unfold asymBarrierIsEnabled ASYM_MODE_LINUX_MEMBARRIER ASYM_MODE_WIN_FLUSH_BUFFERS
  have h1 : (mode == 1) = false := beq_false_of_ne (by omega)
  have h2 : (mode == 2) = false := beq_false_of_ne (by omega)
  simp [h1, h2]

theorem asym_linux_syscall_numbers_distinct :
    LINUX_SYS_MEMBARRIER_X86_64 = 324 ∧ LINUX_SYS_MEMBARRIER_AARCH64 = 283 ∧
    LINUX_SYS_MEMBARRIER_X86_64 ≠ LINUX_SYS_MEMBARRIER_AARCH64 := by
  decide

theorem asym_linux_cmd_bits_disjoint :
    (MEMBARRIER_CMD_PRIVATE_EXPEDITED &&& MEMBARRIER_CMD_REGISTER_PRIVATE_EXPED) = 0 ∧
    (MEMBARRIER_CMD_PRIVATE_EXPEDITED ||| MEMBARRIER_CMD_REGISTER_PRIVATE_EXPED) = 24 := by
  decide

-- ============================================================================
-- Section 2: Single-Word `StwSlotLayout.cgo_state` ABI & `DEF-333` Split-Read Closure
-- ============================================================================

def STW_TBL_HDR        : Nat := 16
def STW_SLOT_DEPTH     : Nat := 8
def STW_SLOT_VALID     : Nat := 16
def STW_SLOT_CGO_STATE : Nat := 72
def STW_SLOT_JB        : Nat := 80
def STW_SLOT_BYTES     : Nat := 752
def RT_OFF_ASYM_MODE   : Nat := 227152

def CGO_RUNNING         : Nat := 0
def CGO_SYSCALL_EXACT   : Nat := 3
def CGO_EXITING_SYSCALL : Nat := 4

theorem stw_slot_cgo_state_abi_aligned :
    STW_SLOT_CGO_STATE = 72 ∧
    STW_SLOT_CGO_STATE % 8 = 0 ∧
    STW_SLOT_CGO_STATE + 8 = STW_SLOT_JB ∧
    STW_SLOT_JB = 80 ∧
    STW_SLOT_JB % 16 = 0 ∧
    STW_SLOT_BYTES = 752 ∧
    STW_SLOT_BYTES % 16 = 0 ∧
    RT_OFF_ASYM_MODE % 8 = 0 := by
  decide

theorem stw_slot_chunk_cgo_state_8byte_aligned (base idx : Nat) (h8 : base % 8 = 0) :
    (base + STW_TBL_HDR + idx * STW_SLOT_BYTES + STW_SLOT_CGO_STATE) % 8 = 0 := by
  unfold STW_TBL_HDR STW_SLOT_BYTES STW_SLOT_CGO_STATE
  omega

theorem rt_off_asym_mode_disjoint_from_neighbors :
    227144 + 8 ≤ RT_OFF_ASYM_MODE ∧ RT_OFF_ASYM_MODE + 8 ≤ 227200 := by
  decide

/-- Single-word `cgo_state` quiescence verdict (`runtime/stw_cboundary.taut::stw_cgo_state_quiesce_verdict`). -/
def stwCgoStateQuiesceVerdict (cs : Nat) : Int :=
  if cs = CGO_SYSCALL_EXACT then 1
  else if cs = CGO_RUNNING ∨ cs = CGO_EXITING_SYSCALL then 0
  else -1

/-- `DEF-333` LiveFrame split-read recheck (`runtime/stw_park.taut::stw_slot_live_recheck_verdict`). -/
def stwSlotLiveRecheckVerdict (v : Nat) (boundsOk : Bool) (depthAfter : Nat) : Int :=
  if v = 3 then 1
  else if v = 1 ∧ boundsOk then 1
  else if v = 2 ∨ v = 4 then 0
  else if v = 0 ∧ depthAfter = 0 then 0
  else -1

def legacyTwoWordVerdict (v : Nat) (boundsOk : Bool) : Int :=
  if v = 3 then 1
  else if v = 1 ∧ boundsOk then 1
  else if v = 2 ∨ v = 4 then 0
  else -1

/-- **RED-FORMAL COUNTEREXAMPLE (`DEF-333`)**: Legacy two-word verdict without depth recheck
    misclassifies a benign concurrent Dekker fast-unpark (`d_before = 1`, `v = 0`, `d_after = 0`)
    as `-1` (spurious fail-closed STW abort!). -/
theorem red_formal_def333_legacy_split_read_spurious_fail_closed :
    legacyTwoWordVerdict 0 false = -1 ∧
    stwSlotLiveRecheckVerdict 0 false 0 = 0 := by
  decide

theorem green_formal_def333_genuine_invalid_bounds_still_fails_closed (dAfter : Nat) (hd : dAfter > 0) :
    stwSlotLiveRecheckVerdict 0 false dAfter = -1 ∧
    stwSlotLiveRecheckVerdict 1 false dAfter = -1 := by
  have hne : dAfter ≠ 0 := by omega
  simp [stwSlotLiveRecheckVerdict, hne]

theorem green_formal_def333_live_recheck_agrees_on_valid (v : Nat) (b : Bool) (dAfter : Nat)
    (hv : v ≠ 0) :
    stwSlotLiveRecheckVerdict v b dAfter = legacyTwoWordVerdict v b := by
  simp [stwSlotLiveRecheckVerdict, legacyTwoWordVerdict, hv]

theorem green_formal_def333_single_word_cgo_state_never_splits (cs : Nat)
    (hvalid : cs = CGO_RUNNING ∨ cs = CGO_SYSCALL_EXACT ∨ cs = CGO_EXITING_SYSCALL) :
    stwCgoStateQuiesceVerdict cs ≥ 0 := by
  unfold stwCgoStateQuiesceVerdict CGO_RUNNING CGO_SYSCALL_EXACT CGO_EXITING_SYSCALL at *
  rcases hvalid with rfl | rfl | rfl <;> decide

theorem stw_cgo_state_verdict_range (cs : Nat) :
    stwCgoStateQuiesceVerdict cs = -1 ∨
    stwCgoStateQuiesceVerdict cs = 0 ∨
    stwCgoStateQuiesceVerdict cs = 1 := by
  unfold stwCgoStateQuiesceVerdict
  split
  · exact Or.inr (Or.inr rfl)
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

theorem stw_cgo_state_verdict_exact_cases :
    stwCgoStateQuiesceVerdict CGO_RUNNING = 0 ∧
    stwCgoStateQuiesceVerdict CGO_SYSCALL_EXACT = 1 ∧
    stwCgoStateQuiesceVerdict CGO_EXITING_SYSCALL = 0 ∧
    stwCgoStateQuiesceVerdict 1 = -1 ∧
    stwCgoStateQuiesceVerdict 2 = -1 ∧
    stwCgoStateQuiesceVerdict 5 = -1 := by
  decide

theorem stw_live_recheck_verdict_range (v : Nat) (b : Bool) (dAfter : Nat) :
    stwSlotLiveRecheckVerdict v b dAfter = -1 ∨
    stwSlotLiveRecheckVerdict v b dAfter = 0 ∨
    stwSlotLiveRecheckVerdict v b dAfter = 1 := by
  unfold stwSlotLiveRecheckVerdict
  split
  · exact Or.inr (Or.inr rfl)
  · split
    · exact Or.inr (Or.inr rfl)
    · split
      · exact Or.inr (Or.inl rfl)
      · split
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl

-- ============================================================================
-- Section 3: Weak-Memory Store-Buffer Litmus Machine & Asymmetric `membarrier` Proof
-- ============================================================================

structure WeakMemState where
  memCgo       : Nat
  bufCgo       : Option Nat
  memStwReq    : Bool
  mutSeesStw   : Bool
  frameDirty   : Bool
  frameVisible : Bool
  mutPhase     : Nat
  colPhase     : Nat
  asymEnabled  : Bool
  deriving DecidableEq, Repr

def WeakMemState.mutLocalCgo (s : WeakMemState) : Nat :=
  match s.bufCgo with
  | some v => v
  | none => s.memCgo

def WeakMemState.mutInGo (s : WeakMemState) : Bool :=
  s.mutPhase == 0

def WeakMemState.colInGc (s : WeakMemState) : Bool :=
  s.colPhase == 4

def invWeakMemMutex (s : WeakMemState) : Prop :=
  ¬ (s.mutInGo = true ∧ s.colInGc = true)

def invWeakMemRootVisible (s : WeakMemState) : Prop :=
  s.colInGc = true → (s.frameDirty = false ∨ s.frameVisible = true)

def initWeakMem (asym : Bool) : WeakMemState :=
  { memCgo := CGO_RUNNING
    bufCgo := none
    memStwReq := false
    mutSeesStw := false
    frameDirty := false
    frameVisible := true
    mutPhase := 0
    colPhase := 0
    asymEnabled := asym }

def redLitmusStart : WeakMemState :=
  { memCgo := CGO_SYSCALL_EXACT
    bufCgo := none
    memStwReq := false
    mutSeesStw := false
    frameDirty := false
    frameVisible := true
    mutPhase := 1
    colPhase := 0
    asymEnabled := true }

def redLitmusStep1_MutBufStore4 (s : WeakMemState) : WeakMemState :=
  { s with bufCgo := some CGO_EXITING_SYSCALL, mutPhase := 2 }

def redLitmusStep2_ColSetReq (s : WeakMemState) : WeakMemState :=
  { s with memStwReq := true, colPhase := 1 }

def redLitmusStep3_MutReadStaleReq0 (s : WeakMemState) : WeakMemState :=
  { s with mutPhase := 3 }

def redLitmusStep4_ColSkipMbReadStaleCgo3 (s : WeakMemState) : WeakMemState :=
  { s with colPhase := 4 }

def redLitmusStep5_MutFastReturnGo (s : WeakMemState) : WeakMemState :=
  { s with bufCgo := some CGO_RUNNING, mutPhase := 0 }

/-- **RED-FORMAL LITMUS COUNTEREXAMPLE 1 (Weak-Memory Reordering WITHOUT `membarrier`)**:
    Mutator executes relaxed `M1: store_buf(cgo := 4)` -> `M2: load(STW_REQ) == 0` while `bufCgo = some 4`
    is STILL buffered (`memCgo == 3`). Concurrently collector sets `STW_REQ := 1` and skips `membarrier`,
    reading stale `memCgo == 3` and entering `colInGc = true` while mutator returns to Go (`mutInGo = true`)! -/
theorem red_formal_weak_mem_litmus_without_membarrier_breaks_mutex :
    let s1 := redLitmusStep1_MutBufStore4 redLitmusStart
    let s2 := redLitmusStep2_ColSetReq s1
    let s3 := redLitmusStep3_MutReadStaleReq0 s2
    let s4 := redLitmusStep4_ColSkipMbReadStaleCgo3 s3
    let s5 := redLitmusStep5_MutFastReturnGo s4
    s2.memCgo = CGO_SYSCALL_EXACT ∧
    s3.mutSeesStw = false ∧
    s5.mutInGo = true ∧
    s5.colInGc = true ∧
    ¬ invWeakMemMutex s5 := by
  simp [redLitmusStart, redLitmusStep1_MutBufStore4, redLitmusStep2_ColSetReq,
        redLitmusStep3_MutReadStaleReq0, redLitmusStep4_ColSkipMbReadStaleCgo3,
        redLitmusStep5_MutFastReturnGo, invWeakMemMutex, WeakMemState.mutInGo,
        WeakMemState.colInGc]

def redRootVisBroken : WeakMemState :=
  { memCgo := CGO_SYSCALL_EXACT
    bufCgo := none
    memStwReq := true
    mutSeesStw := true
    frameDirty := true
    frameVisible := false
    mutPhase := 1
    colPhase := 4
    asymEnabled := true }

/-- **RED-FORMAL COUNTEREXAMPLE 2 (ARM64 Missing Post-Quiesce Barrier / Missing Release)**:
    Collector enters GC while mutator's pre-syscall `GcShadowFrame` store is not yet visible! -/
theorem red_formal_missing_post_quiesce_barrier_misses_gc_root :
    redRootVisBroken.colInGc = true ∧
    redRootVisBroken.frameDirty = true ∧
    redRootVisBroken.frameVisible = false ∧
    ¬ invWeakMemRootVisible redRootVisBroken := by
  simp [redRootVisBroken, invWeakMemRootVisible, WeakMemState.colInGc]

/-- **RED-FORMAL COUNTEREXAMPLE 3 (Relaxed Mutator on Fallback/macOS Kernel where `membarrier` is No-Op)**:
    Running relaxed mutator exit when `asymEnabled = false` reproduces the exact store-buffer race! -/
theorem red_formal_relaxed_mutator_on_fallback_breaks_mutex :
    let s0 := { redLitmusStart with asymEnabled := false }
    let s5 := redLitmusStep5_MutFastReturnGo
                (redLitmusStep4_ColSkipMbReadStaleCgo3
                  (redLitmusStep3_MutReadStaleReq0
                    (redLitmusStep2_ColSetReq
                      (redLitmusStep1_MutBufStore4 s0))))
    s5.asymEnabled = false ∧ ¬ invWeakMemMutex s5 := by
  simp [redLitmusStart, redLitmusStep1_MutBufStore4, redLitmusStep2_ColSetReq,
        redLitmusStep3_MutReadStaleReq0, redLitmusStep4_ColSkipMbReadStaleCgo3,
        redLitmusStep5_MutFastReturnGo, invWeakMemMutex, WeakMemState.mutInGo,
        WeakMemState.colInGc]

/-- **GREEN-FORMAL SOUND TRANSITION RELATION** for BOTH Asymmetric Mode (`asymEnabled = true`)
    AND Dekker Fallback Mode (`asymEnabled = false`). -/
inductive AsymStep : WeakMemState → WeakMemState → Prop where
  | mutWriteFrame {s : WeakMemState} (hgo : s.mutPhase = 0) :
      AsymStep s { s with frameDirty := true, frameVisible := false }
  | mutEnterSyscallAsym {s : WeakMemState} (ha : s.asymEnabled = true) (hgo : s.mutPhase = 0) :
      AsymStep s { s with bufCgo := some CGO_SYSCALL_EXACT, mutPhase := 1 }
  | mutEnterSyscallDekker {s : WeakMemState} (hd : s.asymEnabled = false) (hgo : s.mutPhase = 0) :
      AsymStep s { s with memCgo := CGO_SYSCALL_EXACT, bufCgo := none, frameVisible := true, mutPhase := 1 }
  | mutExitStore4Asym {s : WeakMemState} (ha : s.asymEnabled = true) (hsys : s.mutPhase = 1) :
      AsymStep s { s with bufCgo := some CGO_EXITING_SYSCALL, mutPhase := 2 }
  | mutExitStore4Dekker {s : WeakMemState} (hd : s.asymEnabled = false) (hsys : s.mutPhase = 1) :
      AsymStep s { s with
        memCgo := CGO_EXITING_SYSCALL
        bufCgo := none
        mutSeesStw := s.memStwReq
        mutPhase := 2 }
  | mutExitReadReq0 {s : WeakMemState} (hp : s.mutPhase = 2) (hreq : s.mutSeesStw = false) :
      AsymStep s { s with mutPhase := 3 }
  | mutExitReadReq1 {s : WeakMemState} (hp : s.mutPhase = 2) (hreq : s.mutSeesStw = true) :
      AsymStep s { s with mutPhase := 4 }
  | mutFastReturnGo {s : WeakMemState} (hp : s.mutPhase = 3) :
      AsymStep s { s with
        memCgo := if s.asymEnabled then s.memCgo else CGO_RUNNING
        bufCgo := if s.asymEnabled then some CGO_RUNNING else none
        mutPhase := 0 }
  | mutSlowRepark {s : WeakMemState} (hp : s.mutPhase = 4) :
      AsymStep s { s with
        memCgo := CGO_SYSCALL_EXACT
        bufCgo := none
        frameVisible := true
        mutPhase := 1 }
  | mutSafepointPark {s : WeakMemState} (hgo : s.mutPhase = 0) (hreq : s.memStwReq = true) :
      AsymStep s { s with
        memCgo := CGO_SYSCALL_EXACT
        bufCgo := none
        frameVisible := true
        mutSeesStw := true
        mutPhase := 1 }
  | bufDrain {s : WeakMemState} (v : Nat) (hb : s.bufCgo = some v) :
      AsymStep s { s with memCgo := v, bufCgo := none }
  | propStwReq {s : WeakMemState} (hr : s.memStwReq = true) :
      AsymStep s { s with mutSeesStw := true }
  | colSetReq {s : WeakMemState} (hc : s.colPhase = 0) :
      AsymStep s { s with memStwReq := true, colPhase := 1 }
  | colReqBarrierAsym {s : WeakMemState} (ha : s.asymEnabled = true) (hc : s.colPhase = 1) :
      AsymStep s { s with
        memCgo := s.mutLocalCgo
        bufCgo := none
        mutSeesStw := true
        frameVisible := true
        colPhase := 2 }
  | colReqBarrierDekker {s : WeakMemState} (hd : s.asymEnabled = false) (hc : s.colPhase = 1) :
      AsymStep s { s with colPhase := 2 }
  | colObserveQuiesced {s : WeakMemState} (hc : s.colPhase = 2)
      (hobs : s.memCgo = CGO_SYSCALL_EXACT) :
      AsymStep s { s with colPhase := 3 }
  | colPostQuiesceBeginGc {s : WeakMemState} (hc : s.colPhase = 3) :
      AsymStep s { s with
        frameVisible := if s.asymEnabled then true else s.frameVisible
        colPhase := 4 }
  | colEndStw {s : WeakMemState} (hc : s.colPhase = 4) :
      AsymStep s { s with memStwReq := false, mutSeesStw := false, colPhase := 0 }

inductive AsymReach : WeakMemState → WeakMemState → Prop where
  | refl (s : WeakMemState) : AsymReach s s
  | tail {s1 s2 s3 : WeakMemState} : AsymReach s1 s2 → AsymStep s2 s3 → AsymReach s1 s3

/-- Tight inductive invariant proving BOTH STW mutual exclusion AND ARM64 root visibility
    across ALL weak-memory interleavings in BOTH Asymmetric and Dekker Fallback modes! -/
def AsymStrongInv (s : WeakMemState) : Prop :=
  s.mutPhase ≤ 4 ∧
  s.colPhase ≤ 4 ∧
  (s.colPhase ≥ 1 ↔ s.memStwReq = true) ∧
  (s.mutSeesStw = true → s.memStwReq = true) ∧
  (s.asymEnabled = true → s.colPhase ≥ 2 → s.mutSeesStw = true) ∧
  (s.mutPhase = 0 → s.mutLocalCgo = CGO_RUNNING) ∧
  (s.mutPhase = 1 → s.mutLocalCgo = CGO_SYSCALL_EXACT) ∧
  (s.mutPhase = 2 → s.mutLocalCgo = CGO_EXITING_SYSCALL) ∧
  (s.mutPhase = 3 → s.mutLocalCgo = CGO_EXITING_SYSCALL) ∧
  (s.mutPhase = 4 → s.mutLocalCgo = CGO_EXITING_SYSCALL) ∧
  (s.asymEnabled = true → s.colPhase ≥ 2 → s.mutPhase = 0 → s.memCgo ≠ CGO_SYSCALL_EXACT) ∧
  (s.asymEnabled = true → s.colPhase ≥ 2 → s.mutPhase = 3 → s.memCgo ≠ CGO_SYSCALL_EXACT) ∧
  (s.asymEnabled = false → s.bufCgo = none) ∧
  (s.asymEnabled = false → s.mutPhase ≠ 0 → s.frameVisible = true) ∧
  (s.colPhase ≥ 3 → s.mutPhase = 1 ∨ s.mutPhase = 2 ∨ s.mutPhase = 4) ∧
  (s.colPhase ≥ 3 → s.mutPhase = 2 → s.mutSeesStw = true) ∧
  (s.colPhase = 4 → s.frameVisible = true)

theorem asym_strong_inv_init (asym : Bool) : AsymStrongInv (initWeakMem asym) := by
  simp [AsymStrongInv, initWeakMem, WeakMemState.mutLocalCgo, CGO_RUNNING]

theorem asym_strong_inv_implies_mutex (s : WeakMemState) (h : AsymStrongInv s) :
    invWeakMemMutex s := by
  unfold invWeakMemMutex WeakMemState.mutInGo WeakMemState.colInGc
  intro ⟨hm, hc⟩
  have hm0 : s.mutPhase = 0 := by simpa using hm
  have hc4 : s.colPhase = 4 := by simpa using hc
  have hq := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  omega

theorem asym_strong_inv_implies_root_visible (s : WeakMemState) (h : AsymStrongInv s) :
    invWeakMemRootVisible s := by
  unfold invWeakMemRootVisible WeakMemState.colInGc
  intro hc
  have hc4 : s.colPhase = 4 := by simpa using hc
  exact Or.inr (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hc4)

private theorem nat_lt3_of_not_ge3 {n : Nat} (h : ¬ (n ≥ 3)) : n < 3 := by omega

theorem asym_step_preserves_strong_inv {s s' : WeakMemState}
    (hinv : AsymStrongInv s) (hstep : AsymStep s s') :
    AsymStrongInv s' := by
  rcases hinv with
    ⟨hmp, hcp, hreqIff, hseesReq, hmbSees, hloc0, hloc1, hloc2, hloc3, hloc4,
     hasym0, hasym3, hdekBuf, hdekFrame, hqMut, hqSees2, hgcVis⟩
  unfold AsymStrongInv
  cases hstep with
  | mutWriteFrame hgo =>
    dsimp only
    have hnotgc : s.colPhase < 3 := nat_lt3_of_not_ge3 (fun hge => by have := hqMut hge; omega)
    exact ⟨hmp, hcp, hreqIff, hseesReq, hmbSees, hloc0, hloc1, hloc2, hloc3, hloc4,
            hasym0, hasym3, hdekBuf, fun _ hne => absurd hgo hne, hqMut, hqSees2, fun hc4 => (by omega)⟩
  | mutEnterSyscallAsym ha hgo =>
    dsimp only
    have hnotgc : s.colPhase < 3 := nat_lt3_of_not_ge3 (fun hge => by have := hqMut hge; omega)
    exact ⟨(by omega), hcp, hreqIff, hseesReq, hmbSees,
            fun h => (by omega),
            fun _ => rfl,
            fun h => (by omega),
            fun h => (by omega),
            fun h => (by omega),
            fun _ _ h => (by omega),
            fun _ _ h => (by omega),
            fun hd => (by rw [ha] at hd; cases hd),
            fun hd _ => (by rw [ha] at hd; cases hd),
            fun hc3 => (by omega),
            fun hc3 _ => (by omega),
            fun hc4 => (by omega)⟩
  | mutEnterSyscallDekker hd hgo =>
    dsimp only
    have hnotgc : s.colPhase < 3 := nat_lt3_of_not_ge3 (fun hge => by have := hqMut hge; omega)
    exact ⟨(by omega), hcp, hreqIff, hseesReq,
            fun ha _ => (by rw [hd] at ha; cases ha),
            fun h => (by omega),
            fun _ => rfl,
            fun h => (by omega),
            fun h => (by omega),
            fun h => (by omega),
            fun ha _ _ => (by rw [hd] at ha; cases ha),
            fun ha _ _ => (by rw [hd] at ha; cases ha),
            fun _ => rfl,
            fun _ _ => rfl,
            fun hc3 => (by omega),
            fun hc3 _ => (by omega),
            fun hc4 => (by omega)⟩
  | mutExitStore4Asym ha hsys =>
    dsimp only
    exact ⟨(by omega), hcp, hreqIff, hseesReq, hmbSees,
            fun h => (by omega),
            fun h => (by omega),
            fun _ => rfl,
            fun h => (by omega),
            fun h => (by omega),
            fun _ _ h => (by omega),
            fun _ _ h => (by omega),
            fun hd => (by rw [ha] at hd; cases hd),
            fun hd _ => (by rw [ha] at hd; cases hd),
            fun _ => Or.inr (Or.inl rfl),
            fun hc3 _ => hmbSees ha (by omega),
            hgcVis⟩
  | mutExitStore4Dekker hd hsys =>
    dsimp only
    exact ⟨(by omega), hcp, hreqIff,
            fun hm => hm,
            fun ha _ => (by rw [hd] at ha; cases ha),
            fun h => (by omega),
            fun h => (by omega),
            fun _ => rfl,
            fun h => (by omega),
            fun h => (by omega),
            fun ha _ _ => (by rw [hd] at ha; cases ha),
            fun ha _ _ => (by rw [hd] at ha; cases ha),
            fun _ => rfl,
            fun _ _ => hdekFrame hd (by omega),
            fun _ => Or.inr (Or.inl rfl),
            fun hc3 _ => hreqIff.mp (by omega),
            hgcVis⟩
  | mutExitReadReq0 hp hreq =>
    dsimp only
    have hnotgc : s.colPhase < 3 := nat_lt3_of_not_ge3 (fun hge => by
      have hsees := hqSees2 hge hp
      rw [hreq] at hsees; cases hsees)
    have hasymNot2 : s.asymEnabled = true → s.colPhase < 2 := by
      intro ha
      cases Nat.lt_or_ge s.colPhase 2 with
      | inl hlt => exact hlt
      | inr hge =>
        have hsees := hmbSees ha hge
        rw [hreq] at hsees; cases hsees
    exact ⟨(by omega), hcp, hreqIff, hseesReq, hmbSees,
            fun h => (by omega),
            fun h => (by omega),
            fun h => (by omega),
            fun _ => hloc2 hp,
            fun h => (by omega),
            fun _ _ h => (by omega),
            fun ha hc2 _ => (by have := hasymNot2 ha; omega),
            hdekBuf,
            fun hd _ => hdekFrame hd (by omega),
            fun hc3 => (by omega),
            fun hc3 _ => (by omega),
            fun hc4 => (by omega)⟩
  | mutExitReadReq1 hp _ =>
    dsimp only
    exact ⟨(by omega), hcp, hreqIff, hseesReq, hmbSees,
            fun h => (by omega),
            fun h => (by omega),
            fun h => (by omega),
            fun h => (by omega),
            fun _ => hloc2 hp,
            fun _ _ h => (by omega),
            fun _ _ h => (by omega),
            hdekBuf,
            fun hd _ => hdekFrame hd (by omega),
            fun _ => Or.inr (Or.inr rfl),
            fun _ h => (by omega),
            hgcVis⟩
  | mutFastReturnGo hp =>
    dsimp only
    have hnotgc : s.colPhase < 3 := nat_lt3_of_not_ge3 (fun hge => by have := hqMut hge; omega)
    exact ⟨(by omega), hcp, hreqIff, hseesReq, hmbSees,
            fun _ => (by unfold WeakMemState.mutLocalCgo; cases ha : s.asymEnabled <;> simp),
            fun h => (by omega),
            fun h => (by omega),
            fun h => (by omega),
            fun h => (by omega),
            fun ha hc2 _ => (by simp [ha]; exact hasym3 ha hc2 hp),
            fun _ _ h => (by omega),
            fun hd => (by simp [hd]),
            fun _ hne => absurd rfl hne,
            fun hc3 => (by omega),
            fun hc3 _ => (by omega),
            fun hc4 => (by omega)⟩
  | mutSlowRepark _ =>
    dsimp only
    exact ⟨(by omega), hcp, hreqIff, hseesReq, hmbSees,
            fun h => (by omega),
            fun _ => rfl,
            fun h => (by omega),
            fun h => (by omega),
            fun h => (by omega),
            fun _ _ h => (by omega),
            fun _ _ h => (by omega),
            fun _ => rfl,
            fun _ _ => rfl,
            fun _ => Or.inl rfl,
            fun _ h => (by omega),
            fun _ => rfl⟩
  | mutSafepointPark hgo hreq =>
    dsimp only
    have hnotgc : s.colPhase < 3 := nat_lt3_of_not_ge3 (fun hge => by have := hqMut hge; omega)
    exact ⟨(by omega), hcp, hreqIff,
            fun _ => hreq,
            fun _ _ => rfl,
            fun h => (by omega),
            fun _ => rfl,
            fun h => (by omega),
            fun h => (by omega),
            fun h => (by omega),
            fun _ _ h => (by omega),
            fun _ _ h => (by omega),
            fun _ => rfl,
            fun _ _ => rfl,
            fun hc3 => (by omega),
            fun hc3 _ => (by omega),
            fun hc4 => (by omega)⟩
  | bufDrain v hb =>
    dsimp only
    have hlocEq : s.mutLocalCgo = v := by simp [WeakMemState.mutLocalCgo, hb]
    exact ⟨hmp, hcp, hreqIff, hseesReq, hmbSees,
            fun h => (by unfold WeakMemState.mutLocalCgo; simp; rw [← hlocEq]; exact hloc0 h),
            fun h => (by unfold WeakMemState.mutLocalCgo; simp; rw [← hlocEq]; exact hloc1 h),
            fun h => (by unfold WeakMemState.mutLocalCgo; simp; rw [← hlocEq]; exact hloc2 h),
            fun h => (by unfold WeakMemState.mutLocalCgo; simp; rw [← hlocEq]; exact hloc3 h),
            fun h => (by unfold WeakMemState.mutLocalCgo; simp; rw [← hlocEq]; exact hloc4 h),
            fun _ _ h0 => (by simp; rw [← hlocEq, hloc0 h0]; decide),
            fun _ _ h3 => (by simp; rw [← hlocEq, hloc3 h3]; decide),
            fun _ => rfl,
            hdekFrame, hqMut, hqSees2, hgcVis⟩
  | propStwReq hr =>
    dsimp only
    exact ⟨hmp, hcp, hreqIff,
            fun _ => hr,
            fun _ _ => rfl,
            hloc0, hloc1, hloc2, hloc3, hloc4,
            hasym0, hasym3, hdekBuf, hdekFrame, hqMut,
            fun _ _ => rfl,
            hgcVis⟩
  | colSetReq hc =>
    dsimp only
    exact ⟨hmp, (by omega), (by simp),
            fun _ => rfl,
            fun _ hc2 => (by omega),
            hloc0, hloc1, hloc2, hloc3, hloc4,
            fun _ hc2 _ => (by omega),
            fun _ hc2 _ => (by omega),
            hdekBuf, hdekFrame,
            fun hc3 => (by omega),
            fun hc3 _ => (by omega),
            fun hc4 => (by omega)⟩
  | colReqBarrierAsym ha hc =>
    dsimp only
    have hreq : s.memStwReq = true := hreqIff.mp (by omega)
    exact ⟨hmp, (by omega), (by simp [hreq]),
            fun _ => hreq,
            fun _ _ => rfl,
            fun h => (by unfold WeakMemState.mutLocalCgo; simp; exact hloc0 h),
            fun h => (by unfold WeakMemState.mutLocalCgo; simp; exact hloc1 h),
            fun h => (by unfold WeakMemState.mutLocalCgo; simp; exact hloc2 h),
            fun h => (by unfold WeakMemState.mutLocalCgo; simp; exact hloc3 h),
            fun h => (by unfold WeakMemState.mutLocalCgo; simp; exact hloc4 h),
            fun _ _ h0 => (by simp [hloc0 h0, CGO_RUNNING, CGO_SYSCALL_EXACT]),
            fun _ _ h3 => (by simp [hloc3 h3, CGO_EXITING_SYSCALL, CGO_SYSCALL_EXACT]),
            fun _ => rfl,
            fun _ _ => rfl,
            fun hc3 => (by omega),
            fun hc3 _ => (by omega),
            fun hc4 => (by omega)⟩
  | colReqBarrierDekker hd hc =>
    dsimp only
    have hreq : s.memStwReq = true := hreqIff.mp (by omega)
    exact ⟨hmp, (by omega), (by simp [hreq]), hseesReq,
            fun ha _ => (by rw [hd] at ha; cases ha),
            hloc0, hloc1, hloc2, hloc3, hloc4,
            fun ha _ _ => (by rw [hd] at ha; cases ha),
            fun ha _ _ => (by rw [hd] at ha; cases ha),
            hdekBuf, hdekFrame,
            fun hc3 => (by omega),
            fun hc3 _ => (by omega),
            fun hc4 => (by omega)⟩
  | colObserveQuiesced hc hobs =>
    dsimp only
    have hreq : s.memStwReq = true := hreqIff.mp (by omega)
    have hmutQ : s.mutPhase = 1 ∨ s.mutPhase = 2 ∨ s.mutPhase = 4 := by
      cases ha : s.asymEnabled with
      | true =>
        have hne0 : s.mutPhase ≠ 0 := fun h0 => hasym0 ha (by omega) h0 hobs
        have hne3 : s.mutPhase ≠ 3 := fun h3 => hasym3 ha (by omega) h3 hobs
        omega
      | false =>
        have hnone := hdekBuf ha
        have hlocIsMem : s.mutLocalCgo = s.memCgo := by simp [WeakMemState.mutLocalCgo, hnone]
        have hne0 : s.mutPhase ≠ 0 := fun h0 => by
          have := hloc0 h0; rw [hlocIsMem, hobs] at this; exact absurd this (by decide)
        have hne2 : s.mutPhase ≠ 2 := fun h2 => by
          have := hloc2 h2; rw [hlocIsMem, hobs] at this; exact absurd this (by decide)
        have hne3 : s.mutPhase ≠ 3 := fun h3 => by
          have := hloc3 h3; rw [hlocIsMem, hobs] at this; exact absurd this (by decide)
        have hne4 : s.mutPhase ≠ 4 := fun h4 => by
          have := hloc4 h4; rw [hlocIsMem, hobs] at this; exact absurd this (by decide)
        omega
    have hsees2 : s.mutPhase = 2 → s.mutSeesStw = true := by
      intro h2
      cases ha : s.asymEnabled with
      | true => exact hmbSees ha (by omega)
      | false =>
        have hnone := hdekBuf ha
        have hlocIsMem : s.mutLocalCgo = s.memCgo := by simp [WeakMemState.mutLocalCgo, hnone]
        have := hloc2 h2; rw [hlocIsMem, hobs] at this; exact absurd this (by decide)
    exact ⟨hmp, (by omega), (by simp [hreq]), hseesReq,
            fun ha _ => hmbSees ha (by omega),
            hloc0, hloc1, hloc2, hloc3, hloc4,
            fun ha _ h0 => hasym0 ha (by omega) h0,
            fun ha _ h3 => hasym3 ha (by omega) h3,
            hdekBuf, hdekFrame,
            fun _ => hmutQ,
            fun _ h2 => hsees2 h2,
            fun hc4 => (by omega)⟩
  | colPostQuiesceBeginGc hc =>
    dsimp only
    have hreq : s.memStwReq = true := hreqIff.mp (by omega)
    have hq := hqMut (by omega)
    have hvisNext : (if s.asymEnabled then true else s.frameVisible) = true := by
      cases ha : s.asymEnabled with
      | true => rfl
      | false =>
        simp
        exact hdekFrame ha (by omega)
    exact ⟨hmp, (by omega), (by simp [hreq]), hseesReq,
            fun ha _ => hmbSees ha (by omega),
            hloc0, hloc1, hloc2, hloc3, hloc4,
            fun ha _ h0 => hasym0 ha (by omega) h0,
            fun ha _ h3 => hasym3 ha (by omega) h3,
            hdekBuf,
            fun hd _ => (by simp [hd]; exact hdekFrame hd (by omega)),
            fun _ => hq,
            fun _ h2 => hqSees2 (by omega) h2,
            fun _ => hvisNext⟩
  | colEndStw hc =>
    dsimp only
    exact ⟨hmp, (by omega), (by simp),
            fun h => (by cases h),
            fun _ hc2 => (by omega),
            hloc0, hloc1, hloc2, hloc3, hloc4,
            fun _ hc2 _ => (by omega),
            fun _ hc2 _ => (by omega),
            hdekBuf, hdekFrame,
            fun hc3 => (by omega),
            fun hc3 _ => (by omega),
            fun hc4 => (by omega)⟩

/-- **MAIN GREEN-FORMAL ASYMMETRIC BARRIER HAPPENS-BEFORE SAFETY THEOREM**:
    For EVERY finite weak-memory execution (in BOTH Asymmetric `membarrier`/
    `FlushProcessWriteBuffers` mode AND Dekker Fallback mode), STW mutual exclusion AND
    ARM64 `GcShadowFrame` root visibility hold unconditionally! -/
theorem green_formal_asym_barrier_all_traces_safe (asym : Bool) (s : WeakMemState)
    (hreach : AsymReach (initWeakMem asym) s) :
    invWeakMemMutex s ∧ invWeakMemRootVisible s := by
  have hinv : AsymStrongInv s := by
    induction hreach with
    | refl => exact asym_strong_inv_init asym
    | tail _ hstep ih => exact asym_step_preserves_strong_inv ih hstep
  exact ⟨asym_strong_inv_implies_mutex s hinv, asym_strong_inv_implies_root_visible s hinv⟩

theorem green_formal_asym_linux_windows_zero_mutator_fence_safe (s : WeakMemState)
    (hreach : AsymReach (initWeakMem true) s) :
    invWeakMemMutex s ∧ invWeakMemRootVisible s :=
  green_formal_asym_barrier_all_traces_safe true s hreach

theorem green_formal_dekker_fallback_macos_safe (s : WeakMemState)
    (hreach : AsymReach (initWeakMem false) s) :
    invWeakMemMutex s ∧ invWeakMemRootVisible s :=
  green_formal_asym_barrier_all_traces_safe false s hreach

/-- Multi-mutator composition: if each independent mutator `i` satisfies `invWeakMemMutex`
    and `invWeakMemRootVisible` against collector `C`, then all `N` mutators jointly satisfy
    STW mutual exclusion and root visibility! -/
theorem green_formal_asym_multi_mutator_composition {ι : Type}
    (states : ι → WeakMemState)
    (hAll : ∀ i, invWeakMemMutex (states i) ∧ invWeakMemRootVisible (states i)) :
    (∀ i, ¬ ((states i).mutInGo = true ∧ (states i).colInGc = true)) ∧
    (∀ i, (states i).colInGc = true → (states i).frameDirty = false ∨ (states i).frameVisible = true) :=
  ⟨fun i => (hAll i).1, fun i => (hAll i).2⟩

def syscallNestedEnter (sd : Nat) : Nat := sd + 1
def syscallNestedExit (sd : Nat) : Nat := if sd > 0 then sd - 1 else 0

theorem syscall_nested_enter_exit_roundtrip (sd : Nat) :
    syscallNestedExit (syscallNestedEnter sd) = sd := by
  simp [syscallNestedEnter, syscallNestedExit]

theorem syscall_outermost_transition_iff (sd : Nat) :
    (sd = 0 ↔ syscallNestedEnter sd = 1) ∧
    (sd = 1 ↔ syscallNestedExit sd = 0 ∧ sd > 0) := by
  unfold syscallNestedEnter syscallNestedExit
  cases sd with
  | zero => simp
  | succ k => simp

/-- Nested C-callback save/restore bijection for single-word `cgo_state` (`saved = pack(1, 3)`). -/
def cbSaveCgoState (cgo : Nat) : Nat := if cgo = CGO_SYSCALL_EXACT then 19 else 0
def cbRestoreCgoState (saved : Nat) : Nat := if saved % 16 = CGO_SYSCALL_EXACT then CGO_SYSCALL_EXACT else CGO_RUNNING

theorem cb_save_restore_cgo_state_roundtrip :
    cbRestoreCgoState (cbSaveCgoState CGO_SYSCALL_EXACT) = CGO_SYSCALL_EXACT ∧
    cbRestoreCgoState (cbSaveCgoState CGO_RUNNING) = CGO_RUNNING := by
  decide

-- ============================================================================
-- Section 4: Closed-World Reflection Method-Table Pruning (`DEF-334` + Monotonicity)
-- ============================================================================

def isExportedMethodByte (b0 : Nat) : Bool :=
  65 ≤ b0 && b0 ≤ 90

def rttiMethodShouldEmit (fullRtti isExported typeObs namesOpen nameMatched : Bool) : Bool :=
  isExported && (fullRtti || (typeObs && (namesOpen || nameMatched)))

def rttiMethodCountShouldEmit (fullRtti isExported typeObs : Bool) : Bool :=
  isExported && (fullRtti || typeObs)

def rttiMethodNamesOpen (fullRtti usesMethodByIdx usesNumMethod hasDynMbn usesReflectIface : Bool) : Bool :=
  fullRtti || usesMethodByIdx || usesNumMethod || hasDynMbn || usesReflectIface

def brokenPrunerIgnoresMbn (isExported typeObs namesOpen : Bool) : Bool :=
  isExported && typeObs && namesOpen

/-- **RED-FORMAL COUNTEREXAMPLE 4 (Unsound Pruning of `MethodByName`-Reachable Method)**:
    Dropping a method reachable via constant `MethodByName("Greet")` breaks reflection lookup! -/
theorem red_formal_unsound_prune_drops_method_by_name :
    brokenPrunerIgnoresMbn true true false = false ∧
    rttiMethodShouldEmit false true true false true = true := by
  decide

/-- **RED-FORMAL COUNTEREXAMPLE 5 (Unsound Pruning of `Method(i)` / Escaping Interface)**:
    When `Method(i)` is reachable, `rttiMethodNamesOpen` MUST stay `true` so ALL exported methods remain! -/
theorem red_formal_unsound_prune_drops_indexed_method :
    rttiMethodNamesOpen false true false false false = true ∧
    rttiMethodShouldEmit false true true (rttiMethodNamesOpen false true false false false) false = true := by
  decide

def legacyRttiMethodFilter (isMainPkg isExported : Bool) : Bool :=
  isMainPkg || isExported

/-- **RED-FORMAL COUNTEREXAMPLE 6 (`DEF-334`: Unexported Concrete Method Exposed in `reflect`)**:
    Legacy Gantry emitted unexported `main` methods (`isExported = false`), violating Go's
    `reflect.Type.NumMethod()` spec! -/
theorem red_formal_def334_legacy_leaks_unexported_concrete_method :
    legacyRttiMethodFilter true false = true ∧
    rttiMethodShouldEmit true false true true true = false ∧
    rttiMethodCountShouldEmit true false true = false := by
  decide

theorem green_formal_rtti_method_never_emits_unexported
    (fullRtti typeObs namesOpen nameMatched : Bool) :
    rttiMethodShouldEmit fullRtti false typeObs namesOpen nameMatched = false ∧
    rttiMethodCountShouldEmit fullRtti false typeObs = false := by
  simp [rttiMethodShouldEmit, rttiMethodCountShouldEmit]

theorem green_formal_rtti_method_by_name_complete (fullRtti namesOpen : Bool) :
    rttiMethodShouldEmit fullRtti true true namesOpen true = true := by
  cases fullRtti <;> cases namesOpen <;> decide

theorem green_formal_rtti_open_reflect_complete
    (fullRtti usesIdx usesNum hasDyn usesIface nameMatched : Bool)
    (hopen : fullRtti = true ∨ usesIdx = true ∨ usesNum = true ∨ hasDyn = true ∨ usesIface = true) :
    rttiMethodShouldEmit fullRtti true true
      (rttiMethodNamesOpen fullRtti usesIdx usesNum hasDyn usesIface) nameMatched = true := by
  rcases hopen with rfl | rfl | rfl | rfl | rfl <;>
    simp [rttiMethodShouldEmit, rttiMethodNamesOpen]

theorem green_formal_rtti_method_monotone
    (f1 f2 exp t1 t2 o1 o2 m1 m2 : Bool)
    (hf : f1 = true → f2 = true)
    (ht : t1 = true → t2 = true)
    (ho : o1 = true → o2 = true)
    (hm : m1 = true → m2 = true) :
    rttiMethodShouldEmit f1 exp t1 o1 m1 = true →
    rttiMethodShouldEmit f2 exp t2 o2 m2 = true := by
  cases f1 <;> cases f2 <;> cases exp <;> cases t1 <;> cases t2 <;>
  cases o1 <;> cases o2 <;> cases m1 <;> cases m2 <;> simp [rttiMethodShouldEmit] at *
  all_goals first | exact absurd rfl hf | exact absurd rfl ht | exact absurd rfl ho | exact absurd rfl hm

theorem green_formal_rtti_method_count_monotone
    (f1 f2 exp t1 t2 : Bool)
    (hf : f1 = true → f2 = true)
    (ht : t1 = true → t2 = true) :
    rttiMethodCountShouldEmit f1 exp t1 = true →
    rttiMethodCountShouldEmit f2 exp t2 = true := by
  cases f1 <;> cases f2 <;> cases exp <;> cases t1 <;> cases t2 <;>
    simp [rttiMethodCountShouldEmit] at *
  all_goals first | exact absurd rfl hf | exact absurd rfl ht

theorem green_formal_pruned_exported_method_unobservable
    (fullRtti typeObs namesOpen nameMatched : Bool)
    (hpruned : rttiMethodShouldEmit fullRtti true typeObs namesOpen nameMatched = false) :
    fullRtti = false ∧ (typeObs = false ∨ (namesOpen = false ∧ nameMatched = false)) := by
  cases fullRtti <;> cases typeObs <;> cases namesOpen <;> cases nameMatched <;>
    simp [rttiMethodShouldEmit] at hpruned ⊢

theorem green_formal_pruned_count_le_unpruned
    (fullRtti isExported typeObs namesOpen nameMatched : Bool) :
    (if rttiMethodShouldEmit fullRtti isExported typeObs namesOpen nameMatched then 1 else 0) ≤
    (if isExported then 1 else 0) := by
  cases fullRtti <;> cases isExported <;> cases typeObs <;> cases namesOpen <;> cases nameMatched <;> decide

theorem green_formal_rtti_names_open_closed_iff (f i n d r : Bool) :
    rttiMethodNamesOpen f i n d r = false ↔
    f = false ∧ i = false ∧ n = false ∧ d = false ∧ r = false := by
  cases f <;> cases i <;> cases n <;> cases d <;> cases r <;> decide

theorem exported_method_byte_bounds (b : Nat) :
    isExportedMethodByte b = true ↔ 65 ≤ b ∧ b ≤ 90 := by
  simp [isExportedMethodByte]

theorem exported_method_rejects_lowercase_and_underscore :
    isExportedMethodByte 97 = false ∧
    isExportedMethodByte 122 = false ∧
    isExportedMethodByte 95 = false ∧
    isExportedMethodByte 48 = false ∧
    isExportedMethodByte 65 = true ∧
    isExportedMethodByte 90 = true := by
  decide

/-- Pointer duality tag bijection (`baseTag <-> 100000 + baseTag`) for `method_obs_tags` closure. -/
def ptrTagOf (baseTag : Nat) : Nat := 100000 + baseTag
def baseTagOf (tag : Nat) : Nat := if tag > 100000 then tag - 100000 else tag

theorem rtti_ptr_tag_roundtrip (baseTag : Nat) (h1 : baseTag > 0) (h2 : baseTag ≤ 100000) :
    baseTagOf (ptrTagOf baseTag) = baseTag := by
  unfold ptrTagOf baseTagOf
  have hgt : 100000 + baseTag > 100000 := by omega
  simp [hgt]

-- ============================================================================
-- Section 5: Static `fmt` Type-Dispatch Specialization Soundness & Parity
-- ============================================================================

def FMT_ARG_STRING   : Nat := 0
def FMT_ARG_SIGNED   : Nat := 1
def FMT_ARG_UNSIGNED : Nat := 2
def FMT_ARG_BOOL     : Nat := 3
def FMT_ARG_OTHER    : Nat := 4

def FMT_SPEC_MAX_LEN  : Nat := 256
def FMT_SPEC_MAX_SEGS : Nat := 16
def FMT_SPEC_MAX_ARGS : Nat := 8

def VERB_S : Nat := 115
def VERB_D : Nat := 100
def VERB_x : Nat := 120
def VERB_X : Nat := 88
def VERB_T : Nat := 116
def VERB_V : Nat := 118

def fmtSpecVerbCompatible (verb argKind : Nat) (hasFlags hasCustomFmt : Bool) : Bool :=
  if hasFlags || hasCustomFmt then
    false
  else if verb = VERB_S then
    argKind == FMT_ARG_STRING
  else if verb = VERB_D then
    argKind == FMT_ARG_SIGNED || argKind == FMT_ARG_UNSIGNED
  else if verb = VERB_x || verb = VERB_X then
    argKind == FMT_ARG_SIGNED || argKind == FMT_ARG_UNSIGNED
  else if verb = VERB_T then
    argKind == FMT_ARG_BOOL
  else if verb = VERB_V then
    argKind == FMT_ARG_STRING || argKind == FMT_ARG_SIGNED ||
    argKind == FMT_ARG_UNSIGNED || argKind == FMT_ARG_BOOL
  else
    false

def fmtSpecBudgetOk (fmtLen segCount argCount verbCount : Nat) (hasDots : Bool) : Bool :=
  !hasDots &&
  fmtLen ≤ FMT_SPEC_MAX_LEN &&
  segCount ≤ FMT_SPEC_MAX_SEGS &&
  argCount ≤ FMT_SPEC_MAX_ARGS &&
  verbCount == argCount

/-- **RED-FORMAL COUNTEREXAMPLE 7 (Unsound `fmt` Specialization on Custom `fmt.Stringer`/`error`)**:
    `fmtSpecVerbCompatible` MUST reject `hasCustomFmt = true` for ALL verbs and argument kinds! -/
theorem red_formal_fmt_custom_stringer_rejected (verb argKind : Nat) (hasFlags : Bool) :
    fmtSpecVerbCompatible verb argKind hasFlags true = false := by
  simp [fmtSpecVerbCompatible]

/-- **RED-FORMAL COUNTEREXAMPLE 8 (Unsound `fmt` Specialization on Flags/Width/Malformed Verb)**:
    `%04d`, `%#x`, `%z`, `%q`, `%f`, `%T`, `%w`, and mismatched types MUST fail closed! -/
theorem red_formal_fmt_flags_and_unknown_verbs_rejected :
    fmtSpecVerbCompatible VERB_D FMT_ARG_SIGNED true false = false ∧
    fmtSpecVerbCompatible 122 FMT_ARG_SIGNED false false = false ∧
    fmtSpecVerbCompatible 113 FMT_ARG_STRING false false = false ∧
    fmtSpecVerbCompatible 102 FMT_ARG_SIGNED false false = false ∧
    fmtSpecVerbCompatible 84  FMT_ARG_STRING false false = false ∧
    fmtSpecVerbCompatible 119 FMT_ARG_STRING false false = false ∧
    fmtSpecVerbCompatible VERB_S FMT_ARG_SIGNED false false = false ∧
    fmtSpecVerbCompatible VERB_D FMT_ARG_STRING false false = false ∧
    fmtSpecVerbCompatible VERB_T FMT_ARG_SIGNED false false = false ∧
    fmtSpecVerbCompatible VERB_V FMT_ARG_OTHER false false = false := by
  decide

theorem red_formal_fmt_arity_mismatch_and_dots_rejected :
    fmtSpecBudgetOk 10 2 1 2 false = false ∧
    fmtSpecBudgetOk 10 2 2 1 false = false ∧
    fmtSpecBudgetOk 10 1 1 1 true = false ∧
    fmtSpecBudgetOk 300 1 1 1 false = false ∧
    fmtSpecBudgetOk 10 17 1 1 false = false ∧
    fmtSpecBudgetOk 10 9 9 9 false = false := by
  decide

theorem green_formal_fmt_verb_compatible_implies_safe (verb argKind : Nat) (hasFlags hasCustom : Bool)
    (hok : fmtSpecVerbCompatible verb argKind hasFlags hasCustom = true) :
    hasFlags = false ∧ hasCustom = false ∧ argKind ≤ 3 := by
  unfold fmtSpecVerbCompatible at hok
  cases hasFlags
  · cases hasCustom
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hok
      refine ⟨rfl, rfl, ?_⟩
      split at hok
      · simp [FMT_ARG_STRING] at hok; omega
      · split at hok
        · simp [FMT_ARG_SIGNED, FMT_ARG_UNSIGNED] at hok; omega
        · split at hok
          · simp [FMT_ARG_SIGNED, FMT_ARG_UNSIGNED] at hok; omega
          · split at hok
            · simp [FMT_ARG_BOOL] at hok; omega
            · split at hok
              · simp [FMT_ARG_STRING, FMT_ARG_SIGNED, FMT_ARG_UNSIGNED, FMT_ARG_BOOL] at hok; omega
              · simp at hok
    · simp at hok
  · simp at hok

def dynamicFmtSingle (verb argKind : Nat) (sVal : String) (bVal : Bool) : String :=
  if verb = VERB_S || (verb = VERB_V && argKind = FMT_ARG_STRING) then sVal
  else if verb = VERB_T || (verb = VERB_V && argKind = FMT_ARG_BOOL) then
    if bVal then "true" else "false"
  else ""

def staticFmtSingle (argKind : Nat) (sVal : String) (bVal : Bool) : String :=
  if argKind = FMT_ARG_STRING then sVal
  else if argKind = FMT_ARG_BOOL then
    if bVal then "true" else "false"
  else ""

theorem green_formal_fmt_static_string_bool_parity (verb argKind : Nat) (sVal : String) (bVal : Bool)
    (hkind : argKind = FMT_ARG_STRING ∨ argKind = FMT_ARG_BOOL)
    (hok : fmtSpecVerbCompatible verb argKind false false = true) :
    staticFmtSingle argKind sVal bVal = dynamicFmtSingle verb argKind sVal bVal := by
  rcases hkind with rfl | rfl
  · unfold fmtSpecVerbCompatible VERB_S VERB_D VERB_x VERB_X VERB_T VERB_V
      FMT_ARG_STRING FMT_ARG_SIGNED FMT_ARG_UNSIGNED FMT_ARG_BOOL at hok
    by_cases hs : verb = 115
    · subst hs; simp [staticFmtSingle, dynamicFmtSingle, VERB_S, FMT_ARG_STRING]
    · by_cases hv : verb = 118
      · subst hv; simp [staticFmtSingle, dynamicFmtSingle, VERB_S, VERB_V, FMT_ARG_STRING]
      · simp [hs, hv] at hok
  · unfold fmtSpecVerbCompatible VERB_S VERB_D VERB_x VERB_X VERB_T VERB_V
      FMT_ARG_STRING FMT_ARG_SIGNED FMT_ARG_UNSIGNED FMT_ARG_BOOL at hok
    by_cases ht : verb = 116
    · subst ht; simp [staticFmtSingle, dynamicFmtSingle, VERB_S, VERB_T, VERB_V, FMT_ARG_STRING, FMT_ARG_BOOL]
    · by_cases hv : verb = 118
      · subst hv; simp [staticFmtSingle, dynamicFmtSingle, VERB_S, VERB_T, VERB_V, FMT_ARG_STRING, FMT_ARG_BOOL]
      · simp [ht, hv] at hok

theorem green_formal_fmt_budget_implies_arity_exact (fl sc ac vc : Nat) (hd : Bool)
    (hok : fmtSpecBudgetOk fl sc ac vc hd = true) :
    hd = false ∧ fl ≤ 256 ∧ sc ≤ 16 ∧ ac ≤ 8 ∧ vc = ac := by
  unfold fmtSpecBudgetOk FMT_SPEC_MAX_LEN FMT_SPEC_MAX_SEGS FMT_SPEC_MAX_ARGS at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hok
  exact ⟨hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩

theorem green_formal_fmt_stack_digit_bound (nArgs : Nat) (h : nArgs ≤ FMT_SPEC_MAX_ARGS) :
    nArgs * 24 ≤ 192 := by
  unfold FMT_SPEC_MAX_ARGS at h
  omega

theorem green_formal_fmt_all_valid_verbs_accepted :
    fmtSpecVerbCompatible VERB_S FMT_ARG_STRING false false = true ∧
    fmtSpecVerbCompatible VERB_D FMT_ARG_SIGNED false false = true ∧
    fmtSpecVerbCompatible VERB_D FMT_ARG_UNSIGNED false false = true ∧
    fmtSpecVerbCompatible VERB_x FMT_ARG_SIGNED false false = true ∧
    fmtSpecVerbCompatible VERB_X FMT_ARG_UNSIGNED false false = true ∧
    fmtSpecVerbCompatible VERB_T FMT_ARG_BOOL false false = true ∧
    fmtSpecVerbCompatible VERB_V FMT_ARG_STRING false false = true ∧
    fmtSpecVerbCompatible VERB_V FMT_ARG_SIGNED false false = true ∧
    fmtSpecVerbCompatible VERB_V FMT_ARG_UNSIGNED false false = true ∧
    fmtSpecVerbCompatible VERB_V FMT_ARG_BOOL false false = true := by
  decide

theorem green_formal_fmt_literal_concat_assoc (a b c : String) :
    (a ++ b) ++ c = a ++ (b ++ c) := by
  simp [String.append_assoc]

-- ============================================================================
-- Section 6: Static Concrete-Type `encoding/json.Marshal` Specialization Soundness
-- ============================================================================

def JSON_KIND_BOOL     : Nat := 1
def JSON_KIND_SIGNED   : Nat := 2
def JSON_KIND_UNSIGNED : Nat := 3
def JSON_KIND_UINT8    : Nat := 4
def JSON_KIND_STRING   : Nat := 5
def JSON_KIND_STRUCT   : Nat := 6
def JSON_KIND_SLICE    : Nat := 7
def JSON_KIND_FLOAT    : Nat := 8
def JSON_KIND_OTHER    : Nat := 9

def JSON_SPEC_MAX_FIELDS : Nat := 16
def JSON_SPEC_MAX_DEPTH  : Nat := 2
def JSON_SPEC_MAX_TYPES  : Nat := 32

def jsonCustomGuardOk (hasMarshalJson hasMarshalText isJsonNumber isRawMsg : Bool) : Bool :=
  !hasMarshalJson && !hasMarshalText && !isJsonNumber && !isRawMsg

def jsonKeyByteClean (b : Nat) : Bool :=
  b ≥ 32 && b < 127 && b ≠ 34 && b ≠ 92 && b ≠ 60 && b ≠ 62 && b ≠ 38

def jsonTypeStaticEligible
    (kind elemKind depth nFields : Nat)
    (customOk hasEmbedded hasDupKey hasUnsupportedTagOpt : Bool) : Bool :=
  if !customOk || depth > JSON_SPEC_MAX_DEPTH then
    false
  else if kind = JSON_KIND_BOOL || kind = JSON_KIND_SIGNED ||
          kind = JSON_KIND_UNSIGNED || kind = JSON_KIND_UINT8 ||
          kind = JSON_KIND_STRING then
    true
  else if kind = JSON_KIND_SLICE then
    elemKind ≠ JSON_KIND_UINT8 && elemKind ≠ JSON_KIND_FLOAT && elemKind ≠ JSON_KIND_OTHER
  else if kind = JSON_KIND_STRUCT then
    nFields ≤ JSON_SPEC_MAX_FIELDS && !hasEmbedded && !hasDupKey && !hasUnsupportedTagOpt
  else
    false

def jsonSliceHeaderEncode (ptrNonNull : Bool) (len : Nat) : Nat :=
  if !ptrNonNull then 0
  else if len = 0 then 1
  else 2

def jsonOmitEmptyIsZero (kind : Nat) (scalarZero : Bool) (len : Nat) : Bool :=
  if kind = JSON_KIND_BOOL || kind = JSON_KIND_SIGNED ||
     kind = JSON_KIND_UNSIGNED || kind = JSON_KIND_UINT8 then
    scalarZero
  else if kind = JSON_KIND_STRING || kind = JSON_KIND_SLICE then
    len == 0
  else
    false

/-- **RED-FORMAL COUNTEREXAMPLE 9 (Custom `json.Marshaler` / `TextMarshaler` / `json.Number`)**:
    ANY custom marshaler MUST force `jsonCustomGuardOk = false` and `jsonTypeStaticEligible = false`! -/
theorem red_formal_json_custom_marshaler_rejected :
    jsonCustomGuardOk true false false false = false ∧
    jsonCustomGuardOk false true false false = false ∧
    jsonCustomGuardOk false false true false = false ∧
    jsonCustomGuardOk false false false true = false ∧
    jsonTypeStaticEligible JSON_KIND_STRUCT 0 0 3 false false false false = false := by
  decide

/-- **RED-FORMAL COUNTEREXAMPLE 10 (`[]byte` Base64, `float64` NaN/Inf, `,string` Tag, Embedded Struct)**:
    All 4 subtle `encoding/json` traps MUST fail closed to the dynamic RTTI marshaler! -/
theorem red_formal_json_traps_fail_closed :
    jsonTypeStaticEligible JSON_KIND_SLICE JSON_KIND_UINT8 0 0 true false false false = false ∧
    jsonTypeStaticEligible JSON_KIND_FLOAT 0 0 0 true false false false = false ∧
    jsonTypeStaticEligible JSON_KIND_SLICE JSON_KIND_FLOAT 0 0 true false false false = false ∧
    jsonTypeStaticEligible JSON_KIND_STRUCT 0 0 4 true true false false = false ∧
    jsonTypeStaticEligible JSON_KIND_STRUCT 0 0 4 true false true false = false ∧
    jsonTypeStaticEligible JSON_KIND_STRUCT 0 0 4 true false false true = false ∧
    jsonTypeStaticEligible JSON_KIND_STRUCT 0 0 17 true false false false = false ∧
    jsonTypeStaticEligible JSON_KIND_STRUCT 0 3 2 true false false false = false := by
  decide

/-- **RED-FORMAL COUNTEREXAMPLE 11 (HTML/Quote Key Escaping & `nil` vs Empty Slice)**:
    `<`, `>`, `&`, `"`, `\`, control bytes are rejected from clean pre-baked keys;
    `nil` slice (`ptrNonNull = false, len = 0`) encodes as `"null"`, NEVER `"[]"`! -/
theorem red_formal_json_key_and_nil_slice_traps :
    jsonKeyByteClean 34 = false ∧
    jsonKeyByteClean 92 = false ∧
    jsonKeyByteClean 60 = false ∧
    jsonKeyByteClean 62 = false ∧
    jsonKeyByteClean 38 = false ∧
    jsonKeyByteClean 10 = false ∧
    jsonSliceHeaderEncode false 0 = 0 ∧
    jsonSliceHeaderEncode true 0 = 1 ∧
    jsonSliceHeaderEncode false 0 ≠ jsonSliceHeaderEncode true 0 := by
  decide

theorem green_formal_json_eligible_implies_infallible
    (kind elemKind depth nFields : Nat)
    (customOk hasEmb hasDup hasBadTag : Bool)
    (hok : jsonTypeStaticEligible kind elemKind depth nFields customOk hasEmb hasDup hasBadTag = true) :
    customOk = true ∧ depth ≤ JSON_SPEC_MAX_DEPTH ∧
    kind ≠ JSON_KIND_FLOAT ∧ kind ≠ JSON_KIND_OTHER := by
  unfold jsonTypeStaticEligible JSON_SPEC_MAX_DEPTH JSON_KIND_BOOL JSON_KIND_SIGNED
    JSON_KIND_UNSIGNED JSON_KIND_UINT8 JSON_KIND_STRING JSON_KIND_SLICE
    JSON_KIND_STRUCT JSON_KIND_FLOAT JSON_KIND_OTHER at hok
  unfold JSON_SPEC_MAX_DEPTH JSON_KIND_FLOAT JSON_KIND_OTHER
  cases customOk
  · simp at hok
  · by_cases hd : depth > 2
    · simp [hd] at hok
    · simp only [Bool.not_true, Bool.false_or, hd, decide_false, Bool.false_eq_true, ↓reduceIte] at hok
      refine ⟨rfl, by omega, ?_, ?_⟩
      · intro hkf; subst hkf; simp at hok
      · intro hko; subst hko; simp at hok

theorem green_formal_json_eligible_slice_not_base64_or_float
    (elemKind depth : Nat)
    (hok : jsonTypeStaticEligible JSON_KIND_SLICE elemKind depth 0 true false false false = true) :
    elemKind ≠ JSON_KIND_UINT8 ∧ elemKind ≠ JSON_KIND_FLOAT ∧ elemKind ≠ JSON_KIND_OTHER := by
  unfold jsonTypeStaticEligible JSON_KIND_SLICE JSON_KIND_BOOL JSON_KIND_SIGNED
    JSON_KIND_UNSIGNED JSON_KIND_UINT8 JSON_KIND_STRING JSON_KIND_FLOAT
    JSON_KIND_OTHER JSON_SPEC_MAX_DEPTH at hok
  unfold JSON_KIND_UINT8 JSON_KIND_FLOAT JSON_KIND_OTHER
  by_cases hd : depth > 2
  · simp [hd] at hok
  · simp [hd] at hok
    exact ⟨hok.1.1, hok.1.2, hok.2⟩

theorem green_formal_json_omitempty_exact_go_v1_parity (sz : Bool) (len : Nat) :
    jsonOmitEmptyIsZero JSON_KIND_STRUCT sz len = false ∧
    jsonOmitEmptyIsZero JSON_KIND_SLICE sz 0 = true ∧
    jsonOmitEmptyIsZero JSON_KIND_STRING sz 0 = true := by
  simp [jsonOmitEmptyIsZero, JSON_KIND_STRUCT, JSON_KIND_SLICE, JSON_KIND_STRING,
        JSON_KIND_BOOL, JSON_KIND_SIGNED, JSON_KIND_UNSIGNED, JSON_KIND_UINT8]

theorem green_formal_json_omitempty_nonempty_not_omitted (sz : Bool) (len : Nat) (hl : len > 0) :
    jsonOmitEmptyIsZero JSON_KIND_SLICE sz len = false ∧
    jsonOmitEmptyIsZero JSON_KIND_STRING sz len = false := by
  have hne : (len == 0) = false := beq_false_of_ne (by omega)
  simp [jsonOmitEmptyIsZero, JSON_KIND_SLICE, JSON_KIND_STRING,
        JSON_KIND_BOOL, JSON_KIND_SIGNED, JSON_KIND_UNSIGNED, JSON_KIND_UINT8, hne]

theorem green_formal_json_omitempty_scalars_exact (sz : Bool) (len : Nat) :
    jsonOmitEmptyIsZero JSON_KIND_BOOL sz len = sz ∧
    jsonOmitEmptyIsZero JSON_KIND_SIGNED sz len = sz ∧
    jsonOmitEmptyIsZero JSON_KIND_UNSIGNED sz len = sz ∧
    jsonOmitEmptyIsZero JSON_KIND_UINT8 sz len = sz := by
  simp [jsonOmitEmptyIsZero, JSON_KIND_BOOL, JSON_KIND_SIGNED, JSON_KIND_UNSIGNED, JSON_KIND_UINT8]

def jbufFinishCap (len cap : Nat) : Nat :=
  if len ≤ cap then len else cap

theorem green_formal_jbuf_finish_clamps_nozero_tail (len cap : Nat) (h : len ≤ cap) :
    jbufFinishCap len cap = len ∧ jbufFinishCap len cap ≤ cap := by
  unfold jbufFinishCap
  simp [h]

theorem green_formal_jbuf_finish_never_exceeds_cap (len cap : Nat) :
    jbufFinishCap len cap ≤ cap := by
  unfold jbufFinishCap
  split <;> omega

theorem green_formal_json_clean_key_needs_no_escape (b : Nat) (hc : jsonKeyByteClean b = true) :
    32 ≤ b ∧ b < 127 ∧ b ≠ 34 ∧ b ≠ 92 ∧ b ≠ 60 ∧ b ≠ 62 ∧ b ≠ 38 := by
  unfold jsonKeyByteClean at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hc.1.1.1.1.1.1, hc.1.1.1.1.1.2, hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩

theorem green_formal_json_module_budget_bound (specCount : Nat) (h : specCount < JSON_SPEC_MAX_TYPES) :
    specCount + 1 ≤ JSON_SPEC_MAX_TYPES := by
  unfold JSON_SPEC_MAX_TYPES at *
  omega

theorem green_formal_json_order_bench_struct_eligible :
    jsonTypeStaticEligible JSON_KIND_STRUCT 0 0 5
      (jsonCustomGuardOk false false false false) false false false = true ∧
    jsonTypeStaticEligible JSON_KIND_SLICE JSON_KIND_STRING 1 0
      (jsonCustomGuardOk false false false false) false false false = true ∧
    jsonTypeStaticEligible JSON_KIND_SLICE JSON_KIND_STRUCT 0 0
      (jsonCustomGuardOk false false false false) false false false = true := by
  decide

#print axioms asym_mode_bounds
#print axioms asym_probe_macos_always_dekker_fallback
#print axioms asym_probe_windows_always_enabled
#print axioms asym_probe_linux_enosys_fails_closed
#print axioms asym_probe_linux_neg_query_fails_closed
#print axioms asym_probe_linux_reg_eperm_fails_closed
#print axioms asym_probe_linux_missing_expedited_bit_fails_closed
#print axioms asym_probe_linux_missing_register_bit_fails_closed
#print axioms asym_probe_linux_full_support_enables
#print axioms asym_probe_linux_enabled_requires_registered
#print axioms asym_probe_unknown_os_fails_closed
#print axioms asym_enabled_iff_nonzero_valid
#print axioms asym_enabled_out_of_range_fails_closed
#print axioms asym_linux_syscall_numbers_distinct
#print axioms asym_linux_cmd_bits_disjoint
#print axioms stw_slot_cgo_state_abi_aligned
#print axioms stw_slot_chunk_cgo_state_8byte_aligned
#print axioms rt_off_asym_mode_disjoint_from_neighbors
#print axioms red_formal_def333_legacy_split_read_spurious_fail_closed
#print axioms green_formal_def333_genuine_invalid_bounds_still_fails_closed
#print axioms green_formal_def333_live_recheck_agrees_on_valid
#print axioms green_formal_def333_single_word_cgo_state_never_splits
#print axioms stw_cgo_state_verdict_range
#print axioms stw_cgo_state_verdict_exact_cases
#print axioms stw_live_recheck_verdict_range
#print axioms red_formal_weak_mem_litmus_without_membarrier_breaks_mutex
#print axioms red_formal_missing_post_quiesce_barrier_misses_gc_root
#print axioms red_formal_relaxed_mutator_on_fallback_breaks_mutex
#print axioms asym_strong_inv_init
#print axioms asym_strong_inv_implies_mutex
#print axioms asym_strong_inv_implies_root_visible
#print axioms asym_step_preserves_strong_inv
#print axioms green_formal_asym_barrier_all_traces_safe
#print axioms green_formal_asym_linux_windows_zero_mutator_fence_safe
#print axioms green_formal_dekker_fallback_macos_safe
#print axioms green_formal_asym_multi_mutator_composition
#print axioms syscall_nested_enter_exit_roundtrip
#print axioms syscall_outermost_transition_iff
#print axioms cb_save_restore_cgo_state_roundtrip
#print axioms red_formal_unsound_prune_drops_method_by_name
#print axioms red_formal_unsound_prune_drops_indexed_method
#print axioms red_formal_def334_legacy_leaks_unexported_concrete_method
#print axioms green_formal_rtti_method_never_emits_unexported
#print axioms green_formal_rtti_method_by_name_complete
#print axioms green_formal_rtti_open_reflect_complete
#print axioms green_formal_rtti_method_monotone
#print axioms green_formal_rtti_method_count_monotone
#print axioms green_formal_pruned_exported_method_unobservable
#print axioms green_formal_pruned_count_le_unpruned
#print axioms green_formal_rtti_names_open_closed_iff
#print axioms exported_method_byte_bounds
#print axioms exported_method_rejects_lowercase_and_underscore
#print axioms rtti_ptr_tag_roundtrip
#print axioms red_formal_fmt_custom_stringer_rejected
#print axioms red_formal_fmt_flags_and_unknown_verbs_rejected
#print axioms red_formal_fmt_arity_mismatch_and_dots_rejected
#print axioms green_formal_fmt_verb_compatible_implies_safe
#print axioms green_formal_fmt_static_string_bool_parity
#print axioms green_formal_fmt_budget_implies_arity_exact
#print axioms green_formal_fmt_stack_digit_bound
#print axioms green_formal_fmt_all_valid_verbs_accepted
#print axioms green_formal_fmt_literal_concat_assoc
#print axioms red_formal_json_custom_marshaler_rejected
#print axioms red_formal_json_traps_fail_closed
#print axioms red_formal_json_key_and_nil_slice_traps
#print axioms green_formal_json_eligible_implies_infallible
#print axioms green_formal_json_eligible_slice_not_base64_or_float
#print axioms green_formal_json_omitempty_exact_go_v1_parity
#print axioms green_formal_json_omitempty_nonempty_not_omitted
#print axioms green_formal_json_omitempty_scalars_exact
#print axioms green_formal_jbuf_finish_clamps_nozero_tail
#print axioms green_formal_jbuf_finish_never_exceeds_cap
#print axioms green_formal_json_clean_key_needs_no_escape
#print axioms green_formal_json_module_budget_bound
#print axioms green_formal_json_order_bench_struct_eligible
