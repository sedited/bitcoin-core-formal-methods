import VersionBits.Types
import VersionBits.Fsm

namespace VersionBits

/-!
# Formal Proofs for BIP 9 Version Bits State Machine

Machine-checked, `sorry`-free Lean 4 proofs of the core safety, monotonicity,
alignment, Speedy Trial activation gate, and cache-equivalence invariants of
Bitcoin Core's `src/versionbits.cpp`.
-/

/-! ## Non-Dependent Unfolding Lemmas for Well-Founded Definitions -/

theorem evalBoundary_unfold (p : DeploymentParams) (hp : p.period > 0)
    (chain : Array BlockNode) (bId : Nat) :
    evalBoundary p hp chain bId =
      match getNode chain bId with
      | none => .defined
      | some node =>
        if node.mtp < p.startTime then
          .defined
        else
          let prevState :=
            match prevPeriodBoundary p.period chain bId with
            | none => .defined
            | some prevId => evalBoundary p hp chain prevId
          stepState p chain prevState bId := by
  conv => lhs; rw [evalBoundary]
  split
  · rename_i h; rw [h]
  · rename_i node h; rw [h]
    dsimp only
    by_cases hlt : node.mtp < p.startTime
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      split
      · rename_i hprev; rw [hprev]
      · rename_i prevId hprev; rw [hprev]

theorem evalBoundaryCached_unfold (p : DeploymentParams) (hp : p.period > 0)
    (chain : Array BlockNode) (bId : Nat) (cache : Cache) :
    evalBoundaryCached p hp chain bId cache =
      match cacheLookup cache bId with
      | some st => (st, cache)
      | none =>
        match getNode chain bId with
        | none => (.defined, cache)
        | some node =>
          if node.mtp < p.startTime then
            (.defined, cacheInsert cache bId .defined)
          else
            let (prevState, cache1) :=
              match prevPeriodBoundary p.period chain bId with
              | none => (.defined, cache)
              | some prevId => evalBoundaryCached p hp chain prevId cache
            let st := stepState p chain prevState bId
            (st, cacheInsert cache1 bId st) := by
  conv => lhs; rw [evalBoundaryCached]
  cases hlook : cacheLookup cache bId with
  | some st => rfl
  | none =>
    dsimp only
    split
    · rename_i h; rw [h]
    · rename_i node h; rw [h]
      dsimp only
      by_cases hlt : node.mtp < p.startTime
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        split
        · rename_i hprev; rw [hprev]
        · rename_i prevId hprev; rw [hprev]

theorem walkSinceHeight_unfold (p : DeploymentParams) (hp : p.period > 0)
    (chain : Array BlockNode) (initialState : ThresholdState) (currId : Nat) :
    walkSinceHeight p hp chain initialState currId =
      match getNode chain currId with
      | none => 0
      | some node =>
        match prevPeriodBoundary p.period chain currId with
        | none => node.height + 1
        | some prevId =>
          if getStateFor p chain (some prevId) == initialState then
            walkSinceHeight p hp chain initialState prevId
          else
            node.height + 1 := by
  conv => lhs; rw [walkSinceHeight]
  split
  · rename_i h; rw [h]
  · rename_i node h; rw [h]
    dsimp only
    split
    · rename_i hprev; rw [hprev]
    · rename_i prevId hprev; rw [hprev]

/-! ## Basic Sentinel Theorems -/

/-- When `p.startTime = ALWAYS_ACTIVE`, `getStateFor` unconditionally returns `.active`. -/
theorem always_active_is_active (p : DeploymentParams) (chain : Array BlockNode)
    (prev : Option Nat) (h : p.startTime = ALWAYS_ACTIVE) :
    getStateFor p chain prev = .active := by
  simp [getStateFor, h]

/-- When `p.startTime = NEVER_ACTIVE`, `getStateFor` unconditionally returns `.failed`. -/
theorem never_active_is_failed (p : DeploymentParams) (chain : Array BlockNode)
    (prev : Option Nat) (h : p.startTime = NEVER_ACTIVE) :
    getStateFor p chain prev = .failed := by
  simp [getStateFor, h, ALWAYS_ACTIVE, NEVER_ACTIVE]

/-- For `ALWAYS_ACTIVE`, `getStateSinceHeightFor` returns `0`. -/
theorem always_active_sinceHeight_zero (p : DeploymentParams) (chain : Array BlockNode)
    (prev : Option Nat) (h : p.startTime = ALWAYS_ACTIVE) :
    getStateSinceHeightFor p chain prev = 0 := by
  simp [getStateSinceHeightFor, h]

/-- For `NEVER_ACTIVE`, `getStateSinceHeightFor` returns `0`. -/
theorem never_active_sinceHeight_zero (p : DeploymentParams) (chain : Array BlockNode)
    (prev : Option Nat) (h : p.startTime = NEVER_ACTIVE) :
    getStateSinceHeightFor p chain prev = 0 := by
  simp [getStateSinceHeightFor, h]

/-- The genesis block (`pindexPrev = none`) is always in state `.defined` for non-sentinel
    deployments (`BIP 9`). -/
theorem genesis_defined (p : DeploymentParams) (chain : Array BlockNode)
    (h1 : p.startTime ≠ ALWAYS_ACTIVE) (h2 : p.startTime ≠ NEVER_ACTIVE) :
    getStateFor p chain none = .defined := by
  have hb1 : (p.startTime == ALWAYS_ACTIVE) = false := beq_false_of_ne h1
  have hb2 : (p.startTime == NEVER_ACTIVE) = false := beq_false_of_ne h2
  unfold getStateFor
  simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
  split
  · simp [periodBoundary]
  · rfl

/-! ## Single-Period Transition Relation and Monotonicity -/

/-- Valid single-period BIP 9 state transitions:
    - `DEFINED -> {DEFINED, STARTED}`
    - `STARTED -> {STARTED, LOCKED_IN, FAILED}`
    - `LOCKED_IN -> {LOCKED_IN, ACTIVE}`
    - `ACTIVE -> {ACTIVE}`
    - `FAILED -> {FAILED}` -/
inductive ValidTransition : ThresholdState → ThresholdState → Prop where
  | defined_defined : ValidTransition .defined .defined
  | defined_started : ValidTransition .defined .started
  | started_started : ValidTransition .started .started
  | started_lockedIn : ValidTransition .started .lockedIn
  | started_failed : ValidTransition .started .failed
  | lockedIn_lockedIn : ValidTransition .lockedIn .lockedIn
  | lockedIn_active : ValidTransition .lockedIn .active
  | active_active : ValidTransition .active .active
  | failed_failed : ValidTransition .failed .failed

theorem ValidTransition.refl (s : ThresholdState) : ValidTransition s s := by
  cases s with
  | defined => exact .defined_defined
  | started => exact .started_started
  | lockedIn => exact .lockedIn_lockedIn
  | active => exact .active_active
  | failed => exact .failed_failed

/-- Every application of `stepStateAt` obeys `ValidTransition`. -/
theorem stepAt_monotone (p : DeploymentParams) (s : ThresholdState)
    (mtp : Int) (count nextHeight : Nat) :
    ValidTransition s (stepStateAt p s mtp count nextHeight) := by
  cases s with
  | defined =>
    simp only [stepStateAt]
    split
    · exact .defined_started
    · exact .defined_defined
  | started =>
    simp only [stepStateAt]
    split
    · exact .started_lockedIn
    · split
      · exact .started_failed
      · exact .started_started
  | lockedIn =>
    simp only [stepStateAt]
    split
    · exact .lockedIn_active
    · exact .lockedIn_lockedIn
  | active =>
    exact .active_active
  | failed =>
    exact .failed_failed

/-- Every single-period transition `stepState` obeys `ValidTransition`. -/
theorem step_monotone (p : DeploymentParams) (chain : Array BlockNode)
    (s : ThresholdState) (bId : Nat) :
    ValidTransition s (stepState p chain s bId) := by
  unfold stepState
  cases getNode chain bId with
  | none => exact ValidTransition.refl s
  | some node => exact stepAt_monotone p s node.mtp _ (node.height + 1)

/-- Single-step absorption: `.active` always transitions to `.active`. -/
theorem stepState_active (p : DeploymentParams) (chain : Array BlockNode) (bId : Nat) :
    stepState p chain .active bId = .active := by
  unfold stepState
  cases getNode chain bId <;> rfl

/-- Single-step absorption: `.failed` always transitions to `.failed`. -/
theorem stepState_failed (p : DeploymentParams) (chain : Array BlockNode) (bId : Nat) :
    stepState p chain .failed bId = .failed := by
  unfold stepState
  cases getNode chain bId <;> rfl

/-- Folding `stepState` over any sequence of period boundaries preserves `.active`. -/
theorem fold_stepState_active (p : DeploymentParams) (chain : Array BlockNode) (bs : List Nat) :
    bs.foldl (stepState p chain) .active = .active := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.foldl_cons, stepState_active]
    exact ih

/-- Folding `stepState` over any sequence of period boundaries preserves `.failed`. -/
theorem fold_stepState_failed (p : DeploymentParams) (chain : Array BlockNode) (bs : List Nat) :
    bs.foldl (stepState p chain) .failed = .failed := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.foldl_cons, stepState_failed]
    exact ih

/-! ## Speedy Trial `minActivationHeight` Gate -/

/-- A `.lockedIn -> .active` transition at next-period starting height `nh` requires
    `nh ≥ p.minActivationHeight`. -/
theorem speedy_trial_min_act_gate (p : DeploymentParams)
    (mtp : Int) (count nh : Nat)
    (hact : stepStateAt p .lockedIn mtp count nh = .active) :
    nh ≥ p.minActivationHeight := by
  simp only [stepStateAt] at hact
  by_cases hge : nh ≥ p.minActivationHeight
  · exact hge
  · simp [hge] at hact

/-- Chain-level Speedy Trial gate: `stepState p chain .lockedIn bId = .active` requires
    `node.height + 1 ≥ p.minActivationHeight`. -/
theorem speedy_trial_min_act_gate_step (p : DeploymentParams) (chain : Array BlockNode)
    (bId : Nat) (node : BlockNode)
    (hnode : getNode chain bId = some node)
    (hact : stepState p chain .lockedIn bId = .active) :
    node.height + 1 ≥ p.minActivationHeight := by
  simp only [stepState, hnode] at hact
  exact speedy_trial_min_act_gate p node.mtp 0 (node.height + 1) hact

/-- Helper: if `evalBoundary` reaches `.active` at `bId`, then `node.height + 1 ≥ p.minActivationHeight`. -/
theorem evalBoundary_active_min_act_height (p : DeploymentParams) (hp : p.period > 0)
    (chain : Array BlockNode) (bId : Nat) (node : BlockNode)
    (hnode : getNode chain bId = some node)
    (hact : evalBoundary p hp chain bId = .active) :
    node.height + 1 ≥ p.minActivationHeight := by
  suffices h : ∀ n bId node,
      getNode chain bId = some node →
      node.height = n →
      evalBoundary p hp chain bId = .active →
      node.height + 1 ≥ p.minActivationHeight from
    h node.height bId node hnode rfl hact
  intro n
  refine Nat.strongRecOn (motive := fun n =>
    ∀ bId node,
      getNode chain bId = some node →
      node.height = n →
      evalBoundary p hp chain bId = .active →
      node.height + 1 ≥ p.minActivationHeight) n ?_
  intro n ih bId node hnode hheight hact
  rw [evalBoundary_unfold] at hact
  simp only [hnode] at hact
  by_cases hlt : node.mtp < p.startTime
  · simp [hlt] at hact
  · simp only [hlt, ↓reduceIte] at hact
    cases hprev : prevPeriodBoundary p.period chain bId with
    | none =>
      simp only [hprev, stepState, hnode, stepStateAt] at hact
      split at hact <;> cases hact
    | some prevId =>
      simp only [hprev] at hact
      cases hps : evalBoundary p hp chain prevId with
      | defined =>
        simp only [hps, stepState, hnode, stepStateAt] at hact
        split at hact <;> cases hact
      | started =>
        simp only [hps, stepState, hnode, stepStateAt] at hact
        split at hact
        · cases hact
        · split at hact <;> cases hact
      | lockedIn =>
        simp only [hps] at hact
        exact speedy_trial_min_act_gate_step p chain bId node hnode hact
      | active =>
        have hltH := prevPeriodBoundary_height_lt hp hnode hprev
        unfold prevPeriodBoundary at hprev
        have hp0 : (p.period == 0) = false := beq_false_of_ne (by omega)
        simp only [hp0, Bool.false_eq_true, ↓reduceIte, hnode] at hprev
        obtain ⟨_, prevNode, hpnode, _⟩ := ancestorAt_some hprev
        simp only [hpnode, hnode] at hltH
        have hprevGe := ih prevNode.height (by omega) prevId prevNode hpnode rfl hps
        omega
      | failed =>
        simp only [hps, stepState, hnode, stepStateAt] at hact
        cases hact

/-- End-to-end Speedy Trial activation height theorem: for any non-`ALWAYS_ACTIVE` deployment,
    if `getStateFor p chain (some id) = .active`, then the next block height `node.height + 1`
    is at least `p.minActivationHeight`. -/
theorem speedy_trial_active_requires_min_act_height (p : DeploymentParams)
    (chain : Array BlockNode) (id : Nat) (node : BlockNode)
    (hnotAlways : p.startTime ≠ ALWAYS_ACTIVE)
    (hnode : getNode chain id = some node)
    (hact : getStateFor p chain (some id) = .active) :
    node.height + 1 ≥ p.minActivationHeight := by
  have hb1 : (p.startTime == ALWAYS_ACTIVE) = false := beq_false_of_ne hnotAlways
  unfold getStateFor at hact
  simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hact
  by_cases hnev : p.startTime == NEVER_ACTIVE
  · simp [hnev] at hact
  · simp only [hnev, Bool.false_eq_true, ↓reduceIte] at hact
    by_cases hp : p.period > 0
    · simp only [hp, ↓reduceDIte] at hact
      cases hpb : periodBoundary p.period chain (some id) with
      | none => simp [hpb] at hact
      | some bId =>
        simp only [hpb] at hact
        unfold periodBoundary at hpb
        have hp0 : (p.period == 0) = false := beq_false_of_ne (by omega)
        simp only [hp0, Bool.false_eq_true, ↓reduceIte, hnode] at hpb
        obtain ⟨hnn, bNode, hbnode, hbh⟩ := ancestorAt_some hpb
        have hge := evalBoundary_active_min_act_height p hp chain bId bNode hbnode hact
        omega
    · simp [hp] at hact

/-! ## Period-Boundary Alignment Invariants -/

/-- A node ID `bId` is a valid period boundary for `period` if it exists in `chain`
    and its next height `node.height + 1` is a multiple of `period`. -/
def IsPeriodBoundary (period : Nat) (chain : Array BlockNode) (bId : Nat) : Prop :=
  ∃ node, getNode chain bId = some node ∧ (node.height + 1) % period = 0

/-- Any node returned by `periodBoundary` is period-aligned. -/
theorem periodBoundary_aligned {period : Nat} {chain : Array BlockNode}
    {prev : Option Nat} {bId : Nat}
    (hp : period > 0)
    (hpb : periodBoundary period chain prev = some bId) :
    IsPeriodBoundary period chain bId := by
  unfold periodBoundary at hpb
  have hp0 : (period == 0) = false := beq_false_of_ne (by omega)
  simp only [hp0, Bool.false_eq_true, ↓reduceIte] at hpb
  cases prev with
  | none => simp at hpb
  | some id =>
    simp only at hpb
    cases hnode : getNode chain id with
    | none => simp [hnode] at hpb
    | some node =>
      simp only [hnode] at hpb
      obtain ⟨hnn, bNode, hbnode, hbh⟩ := ancestorAt_some hpb
      refine ⟨bNode, hbnode, ?_⟩
      have hsub : bNode.height + 1 = (node.height + 1) - (node.height + 1) % period := by omega
      rw [hsub]
      have hdiv := Nat.div_add_mod (node.height + 1) period
      have heq : (node.height + 1) - (node.height + 1) % period = period * ((node.height + 1) / period) := by
        omega
      rw [heq, Nat.mul_mod_right]

/-- `periodBoundary` is idempotent on period-aligned nodes. -/
theorem periodBoundary_idempotent {period : Nat} {chain : Array BlockNode} {bId : Nat}
    (hp : period > 0)
    (hb : IsPeriodBoundary period chain bId) :
    periodBoundary period chain (some bId) = some bId := by
  obtain ⟨node, hnode, hmod⟩ := hb
  unfold periodBoundary
  have hp0 : (period == 0) = false := beq_false_of_ne (by omega)
  have hth : (node.height : Int) - (((node.height + 1) % period : Nat) : Int) = (node.height : Int) := by
    rw [hmod]
    omega
  simp only [hp0, Bool.false_eq_true, ↓reduceIte, hnode, hth]
  unfold ancestorAt
  have hnotneg : ¬ ((node.height : Int) < 0) := by omega
  simp only [hnotneg, ↓reduceIte, hnode, Int.toNat_natCast, Nat.lt_irrefl, ancestorAtAux,
    beq_self_eq_true]

/-- Stepping back one period from a period-aligned node yields another period-aligned node. -/
theorem prevPeriodBoundary_aligned {period : Nat} {chain : Array BlockNode} {bId prevId : Nat}
    (hp : period > 0)
    (hb : IsPeriodBoundary period chain bId)
    (hprev : prevPeriodBoundary period chain bId = some prevId) :
    IsPeriodBoundary period chain prevId := by
  obtain ⟨node, hnode, hmod⟩ := hb
  unfold prevPeriodBoundary at hprev
  have hp0 : (period == 0) = false := beq_false_of_ne (by omega)
  simp only [hp0, Bool.false_eq_true, ↓reduceIte, hnode] at hprev
  obtain ⟨hnn, prevNode, hpnode, hph⟩ := ancestorAt_some hprev
  refine ⟨prevNode, hpnode, ?_⟩
  have hadd : prevNode.height + 1 + period = node.height + 1 := by omega
  rw [← Nat.add_mod_right (prevNode.height + 1) period, hadd, hmod]

/-- For non-sentinel deployments with `p.period > 0`, `getStateFor` at a period-aligned
    node equals `evalBoundary` directly. -/
theorem getStateFor_at_boundary {p : DeploymentParams} {chain : Array BlockNode} {bId : Nat}
    (h1 : p.startTime ≠ ALWAYS_ACTIVE)
    (h2 : p.startTime ≠ NEVER_ACTIVE)
    (hp : p.period > 0)
    (hb : IsPeriodBoundary p.period chain bId) :
    getStateFor p chain (some bId) = evalBoundary p hp chain bId := by
  have hb1 : (p.startTime == ALWAYS_ACTIVE) = false := beq_false_of_ne h1
  have hb2 : (p.startTime == NEVER_ACTIVE) = false := beq_false_of_ne h2
  unfold getStateFor
  simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, hp, ↓reduceDIte,
    periodBoundary_idempotent hp hb]

/-- Two blocks sharing the same `periodBoundary` have the exact same `getStateFor`. -/
theorem same_period_same_state (p : DeploymentParams) (chain : Array BlockNode)
    (prev1 prev2 : Option Nat)
    (h : periodBoundary p.period chain prev1 = periodBoundary p.period chain prev2) :
    getStateFor p chain prev1 = getStateFor p chain prev2 := by
  unfold getStateFor
  split
  · rfl
  · split
    · rfl
    · split
      · rw [h]
      · rfl

/-! ## `sinceHeight_period_aligned` -/

theorem walkSinceHeight_aligned (p : DeploymentParams) (hp : p.period > 0)
    (chain : Array BlockNode) (initialState : ThresholdState) (currId : Nat)
    (hb : IsPeriodBoundary p.period chain currId) :
    walkSinceHeight p hp chain initialState currId % p.period = 0 := by
  suffices h : ∀ n currId,
      (match getNode chain currId with | none => 0 | some node => node.height) = n →
      IsPeriodBoundary p.period chain currId →
      walkSinceHeight p hp chain initialState currId % p.period = 0 from
    h _ currId rfl hb
  intro n
  refine Nat.strongRecOn (motive := fun n =>
    ∀ currId,
      (match getNode chain currId with | none => 0 | some node => node.height) = n →
      IsPeriodBoundary p.period chain currId →
      walkSinceHeight p hp chain initialState currId % p.period = 0) n ?_
  intro n ih currId hn hb
  obtain ⟨node, hnode, hmod⟩ := hb
  rw [walkSinceHeight_unfold]
  simp only [hnode]
  cases hprev : prevPeriodBoundary p.period chain currId with
  | none =>
    simp only
    exact hmod
  | some prevId =>
    simp only
    by_cases heq : getStateFor p chain (some prevId) == initialState
    · simp only [heq, ↓reduceIte]
      have hlt := prevPeriodBoundary_height_lt hp hnode hprev
      have hlt' : (match getNode chain prevId with | none => 0 | some node => node.height) < n := by
        simpa [hnode] using (hn ▸ hlt)
      have hbPrev := prevPeriodBoundary_aligned hp ⟨node, hnode, hmod⟩ hprev
      exact ih _ hlt' prevId rfl hbPrev
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      exact hmod

/-- When `p.period > 0`, `getStateSinceHeightFor` is always a multiple of `p.period`. -/
theorem sinceHeight_period_aligned (p : DeploymentParams) (chain : Array BlockNode)
    (prev : Option Nat) (hp : p.period > 0) :
    getStateSinceHeightFor p chain prev % p.period = 0 := by
  unfold getStateSinceHeightFor
  by_cases hsent : (p.startTime == ALWAYS_ACTIVE || p.startTime == NEVER_ACTIVE) = true
  · simp [hsent]
  · simp only [hsent, Bool.false_eq_true, ↓reduceIte]
    by_cases hdef : (getStateFor p chain prev == .defined) = true
    · simp [hdef]
    · simp only [hdef, Bool.false_eq_true, ↓reduceIte, hp, ↓reduceDIte]
      cases hpb : periodBoundary p.period chain prev with
      | none => simp
      | some bId =>
        exact walkSinceHeight_aligned p hp chain (getStateFor p chain prev) bId
          (periodBoundary_aligned hp hpb)

/-! ## Multi-Period Absorption (`active_absorbing` & `failed_absorbing`) -/

/-- Median-Time-Past (MTP) monotonicity along parent links in a block tree,
    guaranteed by Bitcoin Core's consensus rule `nTime > GetMedianTimePast()`. -/
def MtpMonotone (chain : Array BlockNode) : Prop :=
  ∀ id node pid pnode,
    getNode chain id = some node →
    node.parent = some pid →
    getNode chain pid = some pnode →
    pnode.mtp ≤ node.mtp

/-- Reflexive-transitive closure of `prevPeriodBoundary`: `b1` is a period-boundary
    ancestor of `b2` (possibly `b1 = b2`). -/
inductive IsPeriodAncestor (period : Nat) (chain : Array BlockNode) : Nat → Nat → Prop where
  | refl (b : Nat) : IsPeriodAncestor period chain b b
  | step {b1 b2 b3 : Nat} :
      IsPeriodAncestor period chain b1 b2 →
      prevPeriodBoundary period chain b3 = some b2 →
      IsPeriodAncestor period chain b1 b3

theorem ancestorAtAux_mtp_le {chain : Array BlockNode} {th fuel : Nat}
    {startId : Option Nat} {ancId : Nat}
    (hmtp : MtpMonotone chain)
    (h : ancestorAtAux chain th fuel startId = some ancId) :
    ∀ id node ancNode,
      startId = some id →
      getNode chain id = some node →
      getNode chain ancId = some ancNode →
      ancNode.mtp ≤ node.mtp := by
  induction fuel generalizing startId with
  | zero => simp [ancestorAtAux] at h
  | succ fuel ih =>
    intro id node ancNode hstart hnode hanc
    subst hstart
    simp only [ancestorAtAux, hnode] at h
    by_cases heq : node.height == th
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      rw [hnode] at hanc
      injection hanc with hne
      subst hne
      exact Int.le_refl _
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : node.height < th
      · simp [hlt] at h
      · simp only [hlt, ↓reduceIte] at h
        cases hp : node.parent with
        | none =>
          rw [hp] at h
          cases fuel <;> simp [ancestorAtAux] at h
        | some pid =>
          rw [hp] at h
          cases hpnode : getNode chain pid with
          | none =>
            cases fuel <;> simp [ancestorAtAux, hpnode] at h
          | some pnode =>
            have h1 := ih h pid pnode ancNode rfl hpnode hanc
            have h2 := hmtp id node pid pnode hnode hp hpnode
            exact Int.le_trans h1 h2

theorem prevPeriodBoundary_mtp_le {period : Nat} {chain : Array BlockNode}
    {bId prevId : Nat} {node prevNode : BlockNode}
    (hmtp : MtpMonotone chain)
    (hprev : prevPeriodBoundary period chain bId = some prevId)
    (hnode : getNode chain bId = some node)
    (hpnode : getNode chain prevId = some prevNode) :
    prevNode.mtp ≤ node.mtp := by
  unfold prevPeriodBoundary at hprev
  by_cases hp0 : period == 0
  · simp [hp0] at hprev
  · simp only [hp0, Bool.false_eq_true, ↓reduceIte, hnode] at hprev
    unfold ancestorAt at hprev
    by_cases hneg : (node.height : Int) - (period : Int) < 0
    · simp [hneg] at hprev
    · have hnotlt : ¬ node.height < ((node.height : Int) - (period : Int)).toNat := by omega
      simp only [hneg, hnotlt, ↓reduceIte, hnode] at hprev
      exact ancestorAtAux_mtp_le hmtp hprev bId node prevNode rfl hnode hpnode

theorem evalBoundary_active_step {p : DeploymentParams} (hp : p.period > 0)
    {chain : Array BlockNode} (hmtp : MtpMonotone chain)
    {b1 b2 : Nat}
    (hprev : prevPeriodBoundary p.period chain b2 = some b1)
    (hact : evalBoundary p hp chain b1 = .active) :
    evalBoundary p hp chain b2 = .active := by
  have hnode2 : ∃ node2, getNode chain b2 = some node2 := by
    unfold prevPeriodBoundary at hprev
    have hp0 : (p.period == 0) = false := beq_false_of_ne (by omega)
    simp only [hp0, Bool.false_eq_true, ↓reduceIte] at hprev
    cases h : getNode chain b2 with
    | none => simp [h] at hprev
    | some n => exact ⟨n, rfl⟩
  obtain ⟨node2, hn2⟩ := hnode2
  have h1info : ∃ node1, getNode chain b1 = some node1 ∧ ¬ node1.mtp < p.startTime := by
    have hact' := hact
    rw [evalBoundary_unfold] at hact'
    cases hn1 : getNode chain b1 with
    | none => simp [hn1] at hact'
    | some node1 =>
      simp only [hn1] at hact'
      by_cases hlt : node1.mtp < p.startTime
      · simp [hlt] at hact'
      · exact ⟨node1, rfl, hlt⟩
  obtain ⟨node1, hn1, hge1⟩ := h1info
  have hle := prevPeriodBoundary_mtp_le hmtp hprev hn2 hn1
  have hge2 : ¬ node2.mtp < p.startTime := by omega
  rw [evalBoundary_unfold]
  simp only [hn2, hge2, ↓reduceIte, hprev, hact, stepState_active]

theorem evalBoundary_failed_step {p : DeploymentParams} (hp : p.period > 0)
    {chain : Array BlockNode} (hmtp : MtpMonotone chain)
    {b1 b2 : Nat}
    (hprev : prevPeriodBoundary p.period chain b2 = some b1)
    (hfail : evalBoundary p hp chain b1 = .failed) :
    evalBoundary p hp chain b2 = .failed := by
  have hnode2 : ∃ node2, getNode chain b2 = some node2 := by
    unfold prevPeriodBoundary at hprev
    have hp0 : (p.period == 0) = false := beq_false_of_ne (by omega)
    simp only [hp0, Bool.false_eq_true, ↓reduceIte] at hprev
    cases h : getNode chain b2 with
    | none => simp [h] at hprev
    | some n => exact ⟨n, rfl⟩
  obtain ⟨node2, hn2⟩ := hnode2
  have h1info : ∃ node1, getNode chain b1 = some node1 ∧ ¬ node1.mtp < p.startTime := by
    have hfail' := hfail
    rw [evalBoundary_unfold] at hfail'
    cases hn1 : getNode chain b1 with
    | none => simp [hn1] at hfail'
    | some node1 =>
      simp only [hn1] at hfail'
      by_cases hlt : node1.mtp < p.startTime
      · simp [hlt] at hfail'
      · exact ⟨node1, rfl, hlt⟩
  obtain ⟨node1, hn1, hge1⟩ := h1info
  have hle := prevPeriodBoundary_mtp_le hmtp hprev hn2 hn1
  have hge2 : ¬ node2.mtp < p.startTime := by omega
  rw [evalBoundary_unfold]
  simp only [hn2, hge2, ↓reduceIte, hprev, hfail, stepState_failed]

theorem evalBoundary_active_absorbing {p : DeploymentParams} (hp : p.period > 0)
    {chain : Array BlockNode} (hmtp : MtpMonotone chain)
    {b1 b2 : Nat}
    (hanc : IsPeriodAncestor p.period chain b1 b2)
    (hact : evalBoundary p hp chain b1 = .active) :
    evalBoundary p hp chain b2 = .active := by
  induction hanc with
  | refl => exact hact
  | step _ hprev ih => exact evalBoundary_active_step hp hmtp hprev ih

theorem evalBoundary_failed_absorbing {p : DeploymentParams} (hp : p.period > 0)
    {chain : Array BlockNode} (hmtp : MtpMonotone chain)
    {b1 b2 : Nat}
    (hanc : IsPeriodAncestor p.period chain b1 b2)
    (hfail : evalBoundary p hp chain b1 = .failed) :
    evalBoundary p hp chain b2 = .failed := by
  induction hanc with
  | refl => exact hfail
  | step _ hprev ih => exact evalBoundary_failed_step hp hmtp hprev ih

theorem isPeriodAncestor_aligned {period : Nat} {chain : Array BlockNode} {b1 b2 : Nat}
    (hp : period > 0)
    (hanc : IsPeriodAncestor period chain b1 b2)
    (hb2 : IsPeriodBoundary period chain b2) :
    IsPeriodBoundary period chain b1 := by
  induction hanc with
  | refl => exact hb2
  | step _ hprev ih => exact ih (prevPeriodBoundary_aligned hp hb2 hprev)

/-- Once a period boundary `b1` reaches `.active`, every subsequent period boundary `b2`
    having `b1` as a period-boundary ancestor stays `.active`. -/
theorem active_absorbing (p : DeploymentParams) (chain : Array BlockNode)
    (hmtp : MtpMonotone chain) {b1 b2 : Nat}
    (hb2 : IsPeriodBoundary p.period chain b2)
    (hanc : IsPeriodAncestor p.period chain b1 b2)
    (hact : getStateFor p chain (some b1) = .active) :
    getStateFor p chain (some b2) = .active := by
  by_cases h1 : p.startTime = ALWAYS_ACTIVE
  · exact always_active_is_active p chain (some b2) h1
  · by_cases h2 : p.startTime = NEVER_ACTIVE
    · rw [never_active_is_failed p chain (some b1) h2] at hact
      cases hact
    · by_cases hp : p.period > 0
      · have hb1 := isPeriodAncestor_aligned hp hanc hb2
        rw [getStateFor_at_boundary h1 h2 hp hb1] at hact
        rw [getStateFor_at_boundary h1 h2 hp hb2]
        exact evalBoundary_active_absorbing hp hmtp hanc hact
      · have hb1' : (p.startTime == ALWAYS_ACTIVE) = false := beq_false_of_ne h1
        have hb2' : (p.startTime == NEVER_ACTIVE) = false := beq_false_of_ne h2
        unfold getStateFor at hact
        simp [hb1', hb2', hp] at hact

/-- Once a period boundary `b1` reaches `.failed`, every subsequent period boundary `b2`
    having `b1` as a period-boundary ancestor stays `.failed`. -/
theorem failed_absorbing (p : DeploymentParams) (chain : Array BlockNode)
    (hmtp : MtpMonotone chain) {b1 b2 : Nat}
    (hb2 : IsPeriodBoundary p.period chain b2)
    (hanc : IsPeriodAncestor p.period chain b1 b2)
    (hfail : getStateFor p chain (some b1) = .failed) :
    getStateFor p chain (some b2) = .failed := by
  by_cases h1 : p.startTime = ALWAYS_ACTIVE
  · rw [always_active_is_active p chain (some b1) h1] at hfail
    cases hfail
  · by_cases h2 : p.startTime = NEVER_ACTIVE
    · exact never_active_is_failed p chain (some b2) h2
    · by_cases hp : p.period > 0
      · have hb1 := isPeriodAncestor_aligned hp hanc hb2
        rw [getStateFor_at_boundary h1 h2 hp hb1] at hfail
        rw [getStateFor_at_boundary h1 h2 hp hb2]
        exact evalBoundary_failed_absorbing hp hmtp hanc hfail
      · have hb1' : (p.startTime == ALWAYS_ACTIVE) = false := beq_false_of_ne h1
        have hb2' : (p.startTime == NEVER_ACTIVE) = false := beq_false_of_ne h2
        unfold getStateFor at hfail
        simp [hb1', hb2', hp] at hfail

/-! ## Cache Validity and Exact Agreement (`cached_eq_uncached`) -/

/-- A `ThresholdConditionCache` is valid for `(p, chain)` if every cached `(id, st)` pair
    equals the uncached `getStateFor p chain (some id)`. -/
def CacheValid (p : DeploymentParams) (chain : Array BlockNode) (cache : Cache) : Prop :=
  ∀ id st, (id, st) ∈ cache → st = getStateFor p chain (some id)

/-- The empty cache is trivially valid. -/
theorem emptyCache_valid (p : DeploymentParams) (chain : Array BlockNode) :
    CacheValid p chain emptyCache := by
  intro _ _ hmem
  cases hmem

/-- `cacheClear` always produces a valid cache (preserving `CacheValid`). -/
theorem cacheClear_valid (p : DeploymentParams) (chain : Array BlockNode) (cache : Cache) :
    CacheValid p chain (cacheClear cache) := by
  intro _ _ hmem
  cases hmem

theorem cacheLookup_mem {cache : Cache} {id : Nat} {st : ThresholdState}
    (h : cacheLookup cache id = some st) : (id, st) ∈ cache := by
  unfold cacheLookup at h
  cases hfind : cache.find? (fun e => e.1 == id) with
  | none => simp [hfind] at h
  | some e =>
    simp only [hfind, Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    have he1 : e.1 = id := beq_iff_eq.mp hpred
    cases e with
    | mk k v =>
      simp only at he1 h
      subst he1
      subst h
      exact hmem

theorem cacheInsert_valid {p : DeploymentParams} {chain : Array BlockNode}
    {cache : Cache} {id : Nat} {st : ThresholdState}
    (hvalid : CacheValid p chain cache)
    (hst : st = getStateFor p chain (some id)) :
    CacheValid p chain (cacheInsert cache id st) := by
  intro k s hmem
  simp only [cacheInsert, List.mem_cons] at hmem
  rcases hmem with hhead | htail
  · cases hhead
    exact hst
  · exact hvalid k s htail

theorem evalBoundaryCached_correct (p : DeploymentParams)
    (h1 : p.startTime ≠ ALWAYS_ACTIVE)
    (h2 : p.startTime ≠ NEVER_ACTIVE)
    (hp : p.period > 0)
    (chain : Array BlockNode) (bId : Nat) (cache : Cache)
    (hb : IsPeriodBoundary p.period chain bId)
    (hvalid : CacheValid p chain cache) :
    (evalBoundaryCached p hp chain bId cache).1 = evalBoundary p hp chain bId ∧
    CacheValid p chain (evalBoundaryCached p hp chain bId cache).2 := by
  suffices h : ∀ n bId cache,
      (match getNode chain bId with | none => 0 | some node => node.height) = n →
      IsPeriodBoundary p.period chain bId →
      CacheValid p chain cache →
      (evalBoundaryCached p hp chain bId cache).1 = evalBoundary p hp chain bId ∧
      CacheValid p chain (evalBoundaryCached p hp chain bId cache).2 from
    h _ bId cache rfl hb hvalid
  intro n
  refine Nat.strongRecOn (motive := fun n =>
    ∀ bId cache,
      (match getNode chain bId with | none => 0 | some node => node.height) = n →
      IsPeriodBoundary p.period chain bId →
      CacheValid p chain cache →
      (evalBoundaryCached p hp chain bId cache).1 = evalBoundary p hp chain bId ∧
      CacheValid p chain (evalBoundaryCached p hp chain bId cache).2) n ?_
  intro n ih bId cache hn hb hvalid
  rw [evalBoundaryCached_unfold]
  cases hlook : cacheLookup cache bId with
  | some st =>
    simp only
    refine ⟨?_, hvalid⟩
    have hst := hvalid bId st (cacheLookup_mem hlook)
    rw [hst, getStateFor_at_boundary h1 h2 hp hb]
  | none =>
    obtain ⟨node, hnode, hmod⟩ := hb
    simp only [hnode]
    by_cases hlt : node.mtp < p.startTime
    · simp only [hlt, ↓reduceIte]
      have heval : evalBoundary p hp chain bId = .defined := by
        rw [evalBoundary_unfold]
        simp [hnode, hlt]
      refine ⟨heval.symm, cacheInsert_valid hvalid ?_⟩
      rw [getStateFor_at_boundary h1 h2 hp ⟨node, hnode, hmod⟩, heval]
    · simp only [hlt, ↓reduceIte]
      cases hprev : prevPeriodBoundary p.period chain bId with
      | none =>
        simp only
        have heval : evalBoundary p hp chain bId = stepState p chain .defined bId := by
          rw [evalBoundary_unfold]
          simp [hnode, hlt, hprev]
        refine ⟨heval.symm, cacheInsert_valid hvalid ?_⟩
        rw [getStateFor_at_boundary h1 h2 hp ⟨node, hnode, hmod⟩, heval]
      | some prevId =>
        simp only
        have hltH := prevPeriodBoundary_height_lt hp hnode hprev
        have hltH' : (match getNode chain prevId with | none => 0 | some node => node.height) < n := by
          simpa [hnode] using (hn ▸ hltH)
        have hbPrev := prevPeriodBoundary_aligned hp ⟨node, hnode, hmod⟩ hprev
        have ⟨hprevEq, hprevValid⟩ := ih _ hltH' prevId cache rfl hbPrev hvalid
        have heval : evalBoundary p hp chain bId =
            stepState p chain (evalBoundary p hp chain prevId) bId := by
          rw [evalBoundary_unfold]
          simp [hnode, hlt, hprev]
        have hstEq : stepState p chain (evalBoundaryCached p hp chain prevId cache).1 bId =
            evalBoundary p hp chain bId := by
          rw [hprevEq, heval]
        refine ⟨hstEq, cacheInsert_valid hprevValid ?_⟩
        rw [getStateFor_at_boundary h1 h2 hp ⟨node, hnode, hmod⟩, hstEq]

/-- Main cache agreement theorem: whenever `cache` satisfies `CacheValid p chain cache`,
    `getStateForCached p chain prev cache` returns the exact same `ThresholdState` as
    uncached `getStateFor p chain prev` AND returns an updated cache that also satisfies
    `CacheValid p chain`. -/
theorem cached_eq_uncached (p : DeploymentParams) (chain : Array BlockNode)
    (prev : Option Nat) (cache : Cache)
    (hvalid : CacheValid p chain cache) :
    (getStateForCached p chain prev cache).1 = getStateFor p chain prev ∧
    CacheValid p chain (getStateForCached p chain prev cache).2 := by
  unfold getStateForCached getStateFor
  by_cases h1 : p.startTime = ALWAYS_ACTIVE
  · simp [h1, hvalid]
  · have hb1 : (p.startTime == ALWAYS_ACTIVE) = false := beq_false_of_ne h1
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : p.startTime = NEVER_ACTIVE
    · simp [h2, hvalid]
    · have hb2 : (p.startTime == NEVER_ACTIVE) = false := beq_false_of_ne h2
      simp only [hb2, Bool.false_eq_true, ↓reduceIte]
      by_cases hp : p.period > 0
      · simp only [hp, ↓reduceDIte]
        cases hpb : periodBoundary p.period chain prev with
        | none => exact ⟨rfl, hvalid⟩
        | some bId =>
          exact evalBoundaryCached_correct p h1 h2 hp chain bId cache
            (periodBoundary_aligned hp hpb) hvalid
      · simp [hp, hvalid]

/-! ## Additional Specification Properties (Statistics & MTP Optimization Soundness) -/

theorem statsWalk_bounds (chain : Array BlockNode) (curr : Option Nat)
    (rem elapsed count : Nat) (hle : count ≤ elapsed) :
    (statsWalk chain curr rem elapsed count).2 ≤ (statsWalk chain curr rem elapsed count).1 ∧
    (statsWalk chain curr rem elapsed count).1 ≤ elapsed + rem := by
  induction rem generalizing curr elapsed count with
  | zero =>
    simp only [statsWalk]
    omega
  | succ rem ih =>
    cases curr with
    | none =>
      simp only [statsWalk]
      omega
    | some currId =>
      simp only [statsWalk]
      cases getNode chain currId with
      | none =>
        simp only
        omega
      | some node =>
        simp only
        have hle' : (if node.signals then count + 1 else count) ≤ elapsed + 1 := by
          split <;> omega
        have ⟨h1, h2⟩ := ih node.parent (elapsed + 1) _ hle'
        exact ⟨h1, by omega⟩

/-- Signalling count never exceeds elapsed blocks in `getStateStatisticsFor`. -/
theorem stats_count_le_elapsed (p : DeploymentParams) (chain : Array BlockNode)
    (pindex : Option Nat) :
    (getStateStatisticsFor p chain pindex).count ≤
    (getStateStatisticsFor p chain pindex).elapsed := by
  unfold getStateStatisticsFor
  by_cases hp0 : p.period == 0
  · simp [hp0]
  · simp only [hp0, Bool.false_eq_true, ↓reduceIte]
    cases pindex with
    | none => simp
    | some id =>
      simp only
      cases hnode : getNode chain id with
      | none => simp
      | some node =>
        simp only
        exact (statsWalk_bounds chain (some id) (1 + node.height % p.period) 0 0 (Nat.le_refl 0)).1

/-- When `p.period > 0`, elapsed blocks in `getStateStatisticsFor` never exceed `p.period`. -/
theorem stats_elapsed_le_period (p : DeploymentParams) (chain : Array BlockNode)
    (pindex : Option Nat) (hp : p.period > 0) :
    (getStateStatisticsFor p chain pindex).elapsed ≤ p.period := by
  unfold getStateStatisticsFor
  have hp0 : (p.period == 0) = false := beq_false_of_ne (by omega)
  simp only [hp0, Bool.false_eq_true, ↓reduceIte]
  cases pindex with
  | none => simp
  | some id =>
    simp only
    cases hnode : getNode chain id with
    | none => simp
    | some node =>
      simp only
      have h2 := (statsWalk_bounds chain (some id) (1 + node.height % p.period) 0 0 (Nat.le_refl 0)).2
      have hmod := Nat.mod_lt node.height hp
      omega

/-- Unoptimized full-history boundary evaluator (without the `node.mtp < p.startTime`
    short-circuit in `versionbits.cpp` lines 57-61). -/
def evalBoundaryNoOpt (p : DeploymentParams) (hp : p.period > 0)
    (chain : Array BlockNode) (bId : Nat) : ThresholdState :=
  match _hnode : getNode chain bId with
  | none => .defined
  | some _ =>
    let prevState :=
      match _hprev : prevPeriodBoundary p.period chain bId with
      | none => .defined
      | some prevId => evalBoundaryNoOpt p hp chain prevId
    stepState p chain prevState bId
termination_by
  match getNode chain bId with
  | none => 0
  | some node => node.height
decreasing_by
  exact prevPeriodBoundary_height_lt hp _hnode _hprev

theorem evalBoundaryNoOpt_unfold (p : DeploymentParams) (hp : p.period > 0)
    (chain : Array BlockNode) (bId : Nat) :
    evalBoundaryNoOpt p hp chain bId =
      match getNode chain bId with
      | none => .defined
      | some _ =>
        let prevState :=
          match prevPeriodBoundary p.period chain bId with
          | none => .defined
          | some prevId => evalBoundaryNoOpt p hp chain prevId
        stepState p chain prevState bId := by
  conv => lhs; rw [evalBoundaryNoOpt]
  split
  · rename_i h; rw [h]
  · rename_i node h; rw [h]
    dsimp only
    split
    · rename_i hprev; rw [hprev]
    · rename_i prevId hprev; rw [hprev]

theorem evalBoundaryNoOpt_defined_of_mtp_lt (p : DeploymentParams) (hp : p.period > 0)
    (chain : Array BlockNode) (hmtp : MtpMonotone chain) (bId : Nat) (node : BlockNode)
    (hnode : getNode chain bId = some node) (hlt : node.mtp < p.startTime) :
    evalBoundaryNoOpt p hp chain bId = .defined := by
  suffices h : ∀ n bId node,
      getNode chain bId = some node →
      node.height = n →
      node.mtp < p.startTime →
      evalBoundaryNoOpt p hp chain bId = .defined from
    h node.height bId node hnode rfl hlt
  intro n
  refine Nat.strongRecOn (motive := fun n =>
    ∀ bId node,
      getNode chain bId = some node →
      node.height = n →
      node.mtp < p.startTime →
      evalBoundaryNoOpt p hp chain bId = .defined) n ?_
  intro n ih bId node hnode hheight hlt
  rw [evalBoundaryNoOpt_unfold]
  simp only [hnode]
  have hnotge : ¬ node.mtp ≥ p.startTime := by omega
  cases hprev : prevPeriodBoundary p.period chain bId with
  | none =>
    simp [stepState, hnode, stepStateAt, hnotge]
  | some prevId =>
    have hltH := prevPeriodBoundary_height_lt hp hnode hprev
    have hprevSave := hprev
    unfold prevPeriodBoundary at hprev
    have hp0 : (p.period == 0) = false := beq_false_of_ne (by omega)
    simp only [hp0, Bool.false_eq_true, ↓reduceIte, hnode] at hprev
    obtain ⟨_, prevNode, hpnode, _⟩ := ancestorAt_some hprev
    simp only [hpnode, hnode] at hltH
    have hle := prevPeriodBoundary_mtp_le hmtp hprevSave hnode hpnode
    have hprevDef := ih prevNode.height (by omega) prevId prevNode hpnode rfl (by omega)
    simp [hprevDef, stepState, hnode, stepStateAt, hnotge]

/-- Soundness of Bitcoin Core's MTP short-circuit optimization (`versionbits.cpp` lines 57-61):
    under `MtpMonotone chain`, `evalBoundary` agrees identically with full-history
    `evalBoundaryNoOpt`. -/
theorem mtp_optimization_sound (p : DeploymentParams) (hp : p.period > 0)
    (chain : Array BlockNode) (hmtp : MtpMonotone chain) (bId : Nat) :
    evalBoundary p hp chain bId = evalBoundaryNoOpt p hp chain bId := by
  suffices h : ∀ n bId,
      (match getNode chain bId with | none => 0 | some node => node.height) = n →
      evalBoundary p hp chain bId = evalBoundaryNoOpt p hp chain bId from
    h _ bId rfl
  intro n
  refine Nat.strongRecOn (motive := fun n =>
    ∀ bId,
      (match getNode chain bId with | none => 0 | some node => node.height) = n →
      evalBoundary p hp chain bId = evalBoundaryNoOpt p hp chain bId) n ?_
  intro n ih bId hn
  rw [evalBoundary_unfold, evalBoundaryNoOpt_unfold]
  cases hnode : getNode chain bId with
  | none => rfl
  | some node =>
    simp only
    by_cases hlt : node.mtp < p.startTime
    · simp only [hlt, ↓reduceIte]
      have hnoopt := evalBoundaryNoOpt_defined_of_mtp_lt p hp chain hmtp bId node hnode hlt
      rw [evalBoundaryNoOpt_unfold] at hnoopt
      simp only [hnode] at hnoopt
      exact hnoopt.symm
    · simp only [hlt, ↓reduceIte]
      cases hprev : prevPeriodBoundary p.period chain bId with
      | none => rfl
      | some prevId =>
        simp only
        have hltH := prevPeriodBoundary_height_lt hp hnode hprev
        have hltH' : (match getNode chain prevId with | none => 0 | some node => node.height) < n := by
          simpa [hnode] using (hn ▸ hltH)
        rw [ih _ hltH' prevId rfl]

end VersionBits
