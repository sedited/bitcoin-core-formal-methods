import VersionBits.Types
import VersionBits.Fsm
import VersionBits.Proofs

namespace VersionBits

def INT16_MIN : Int := -32768

def INT_MAX : Int := 2147483647

def DEPLOYMENT_HEIGHTINCB : Int := INT16_MIN
def DEPLOYMENT_CLTV : Int := -32767
def DEPLOYMENT_DERSIG : Int := -32766
def DEPLOYMENT_CSV : Int := -32765
def DEPLOYMENT_SEGWIT : Int := -32764

structure BuriedHeights where
  bip34Height : Int
  bip65Height : Int
  bip66Height : Int
  csvHeight : Int
  segwitHeight : Int
  deriving DecidableEq, Repr

def validBuriedDeployment (depIdx : Int) : Bool :=
  decide (DEPLOYMENT_HEIGHTINCB ≤ depIdx ∧ depIdx ≤ DEPLOYMENT_SEGWIT)

def validBip9Deployment (depIdx : Nat) (maxDeployments : Nat) : Bool :=
  decide (depIdx < maxDeployments)

def deploymentHeight (heights : BuriedHeights) (depIdx : Int) : Int :=
  if depIdx = DEPLOYMENT_HEIGHTINCB then heights.bip34Height
  else if depIdx = DEPLOYMENT_CLTV then heights.bip65Height
  else if depIdx = DEPLOYMENT_DERSIG then heights.bip66Height
  else if depIdx = DEPLOYMENT_CSV then heights.csvHeight
  else if depIdx = DEPLOYMENT_SEGWIT then heights.segwitHeight
  else INT_MAX

def buriedActiveAfter (prevHeight : Option Int) (activationHeight : Int) : Bool :=
  let nextHeight := match prevHeight with
    | none => 0
    | some h => h + 1
  decide (nextHeight ≥ activationHeight)

def buriedActiveAt (blockHeight : Int) (activationHeight : Int) : Bool :=
  decide (blockHeight ≥ activationHeight)

def bip9ActiveAfter (stateAtPrev : Option Nat → ThresholdState) (pindexPrev : Option Nat) : Bool :=
  stateAtPrev pindexPrev == .active

def bip9ActiveAt (stateAtPrev : Option Nat → ThresholdState) (parentOf : Nat → Option Nat) (blockId : Nat) : Bool :=
  bip9ActiveAfter stateAtPrev (parentOf blockId)

def deploymentEnabled (kind : DeploymentKind) : Bool :=
  match kind with
  | .buried activationHeight => decide (activationHeight < INT_MAX)
  | .bip9 params => params.startTime != NEVER_ACTIVE

theorem buried_activeAt_eq_activeAfter_prev
    (h actH : Int) (prevH : Option Int)
    (hh : h ≥ 0)
    (hprev : prevH = if h = 0 then none else some (h - 1)) :
    buriedActiveAt h actH = buriedActiveAfter prevH actH := by
  subst hprev
  by_cases h0 : h = 0
  · subst h0
    simp [buriedActiveAt, buriedActiveAfter]
  · simp only [h0, ↓reduceIte, buriedActiveAt, buriedActiveAfter]
    have hsub : h - 1 + 1 = h := by omega
    rw [hsub]

theorem buried_activeAt_genesis (actH : Int) :
    buriedActiveAt 0 actH = buriedActiveAfter none actH :=
  buried_activeAt_eq_activeAfter_prev 0 actH none (by omega) rfl

theorem buried_activeAt_succ (h actH : Int) :
    buriedActiveAt (h + 1) actH = buriedActiveAfter (some h) actH := by
  simp [buriedActiveAt, buriedActiveAfter]

theorem bip9_activeAt_eq_activeAfter_prev
    (stateFn : Option Nat → ThresholdState) (parentOf : Nat → Option Nat) (id : Nat) :
    bip9ActiveAt stateFn parentOf id = bip9ActiveAfter stateFn (parentOf id) :=
  rfl

theorem buried_monotone (h1 h2 actH : Int)
    (hle : h1 ≤ h2) (hact : buriedActiveAt h1 actH = true) :
    buriedActiveAt h2 actH = true := by
  simp only [buriedActiveAt, decide_eq_true_eq] at hact ⊢
  omega

theorem buried_not_active_before_height (h actH : Int)
    (hlt : h < actH) :
    buriedActiveAt h actH = false := by
  simp only [buriedActiveAt, decide_eq_false_iff_not]
  omega

theorem buried_active_at_exact_height (actH : Int) :
    buriedActiveAt actH actH = true := by
  simp only [buriedActiveAt, decide_eq_true_eq]
  omega

theorem buried_genesis_active_iff (actH : Int) :
    buriedActiveAfter none actH = true ↔ actH ≤ 0 := by
  simp only [buriedActiveAfter, decide_eq_true_eq]

theorem never_active_disabled (p : DeploymentParams) :
    deploymentEnabled (.bip9 { p with startTime := NEVER_ACTIVE }) = false := by
  simp [deploymentEnabled, NEVER_ACTIVE]

theorem buried_activeAt_iff (h actH : Int) :
    buriedActiveAt h actH = true ↔ actH ≤ h := by
  simp only [buriedActiveAt, decide_eq_true_eq]

theorem bip9_activeAfter_iff
    (stateAtPrev : Option Nat → ThresholdState) (pindexPrev : Option Nat) :
    bip9ActiveAfter stateAtPrev pindexPrev = true ↔ stateAtPrev pindexPrev = .active := by
  simp [bip9ActiveAfter]

theorem always_active_enabled (p : DeploymentParams) :
    deploymentEnabled (.bip9 { p with startTime := ALWAYS_ACTIVE }) = true := by
  simp [deploymentEnabled, ALWAYS_ACTIVE, NEVER_ACTIVE]

theorem buried_int_max_disabled :
    deploymentEnabled (.buried INT_MAX) = false := by
  simp [deploymentEnabled, INT_MAX]

theorem buried_enabled_iff_ne_int_max (h : Int) (hle : h ≤ INT_MAX) :
    deploymentEnabled (.buried h) = true ↔ h ≠ INT_MAX := by
  simp only [deploymentEnabled, decide_eq_true_eq]
  omega

theorem validBuriedDeployment_neg (depIdx : Int)
    (hvalid : validBuriedDeployment depIdx = true) :
    depIdx < 0 := by
  simp only [validBuriedDeployment, decide_eq_true_eq] at hvalid
  simp only [DEPLOYMENT_HEIGHTINCB, DEPLOYMENT_SEGWIT, INT16_MIN] at hvalid
  omega

theorem validBuriedDeployment_iff_cases (depIdx : Int) :
    validBuriedDeployment depIdx = true ↔
      depIdx = DEPLOYMENT_HEIGHTINCB ∨
      depIdx = DEPLOYMENT_CLTV ∨
      depIdx = DEPLOYMENT_DERSIG ∨
      depIdx = DEPLOYMENT_CSV ∨
      depIdx = DEPLOYMENT_SEGWIT := by
  simp only [validBuriedDeployment, decide_eq_true_eq]
  simp only [DEPLOYMENT_HEIGHTINCB, DEPLOYMENT_CLTV, DEPLOYMENT_DERSIG, DEPLOYMENT_CSV,
    DEPLOYMENT_SEGWIT, INT16_MIN]
  omega

theorem deploymentHeight_invalid_eq_int_max (heights : BuriedHeights) (depIdx : Int)
    (hinvalid : validBuriedDeployment depIdx = false) :
    deploymentHeight heights depIdx = INT_MAX := by
  simp only [validBuriedDeployment, decide_eq_false_iff_not] at hinvalid
  simp only [DEPLOYMENT_HEIGHTINCB, DEPLOYMENT_SEGWIT, INT16_MIN] at hinvalid
  have h1 : depIdx ≠ DEPLOYMENT_HEIGHTINCB := by
    simp only [DEPLOYMENT_HEIGHTINCB, INT16_MIN]; omega
  have h2 : depIdx ≠ DEPLOYMENT_CLTV := by
    simp only [DEPLOYMENT_CLTV]; omega
  have h3 : depIdx ≠ DEPLOYMENT_DERSIG := by
    simp only [DEPLOYMENT_DERSIG]; omega
  have h4 : depIdx ≠ DEPLOYMENT_CSV := by
    simp only [DEPLOYMENT_CSV]; omega
  have h5 : depIdx ≠ DEPLOYMENT_SEGWIT := by
    simp only [DEPLOYMENT_SEGWIT]; omega
  simp [deploymentHeight, h1, h2, h3, h4, h5]

theorem deploymentHeight_valid_member (heights : BuriedHeights) (depIdx : Int)
    (hvalid : validBuriedDeployment depIdx = true) :
    deploymentHeight heights depIdx ∈
      [heights.bip34Height, heights.bip65Height, heights.bip66Height,
       heights.csvHeight, heights.segwitHeight] := by
  rcases (validBuriedDeployment_iff_cases depIdx).mp hvalid with rfl | rfl | rfl | rfl | rfl <;>
    simp [deploymentHeight, DEPLOYMENT_HEIGHTINCB, DEPLOYMENT_CLTV, DEPLOYMENT_DERSIG,
      DEPLOYMENT_CSV, DEPLOYMENT_SEGWIT, INT16_MIN]

theorem deploymentHeight_lt_int_max_implies_valid (heights : BuriedHeights) (depIdx : Int)
    (hlt : deploymentHeight heights depIdx < INT_MAX) :
    validBuriedDeployment depIdx = true := by
  cases hv : validBuriedDeployment depIdx with
  | true => rfl
  | false =>
    rw [deploymentHeight_invalid_eq_int_max heights depIdx hv] at hlt
    omega

theorem deploymentHeight_enabled_iff (heights : BuriedHeights) (depIdx : Int) :
    deploymentEnabled (.buried (deploymentHeight heights depIdx)) = true ↔
      validBuriedDeployment depIdx = true ∧ deploymentHeight heights depIdx < INT_MAX := by
  simp only [deploymentEnabled, decide_eq_true_eq]
  constructor
  · intro hlt
    exact ⟨deploymentHeight_lt_int_max_implies_valid heights depIdx hlt, hlt⟩
  · intro h
    exact h.2

theorem deploymentHeight_invalid_never_active_int32 (heights : BuriedHeights)
    (depIdx blockHeight : Int)
    (hinvalid : validBuriedDeployment depIdx = false)
    (hbound : blockHeight < INT_MAX) :
    buriedActiveAt blockHeight (deploymentHeight heights depIdx) = false := by
  rw [deploymentHeight_invalid_eq_int_max heights depIdx hinvalid]
  exact buried_not_active_before_height blockHeight INT_MAX hbound

theorem invalid_buried_height_disabled (heights : BuriedHeights) (depIdx : Int)
    (hinvalid : validBuriedDeployment depIdx = false) :
    deploymentEnabled (.buried (deploymentHeight heights depIdx)) = false := by
  rw [deploymentHeight_invalid_eq_int_max heights depIdx hinvalid]
  exact buried_int_max_disabled

theorem validBip9Deployment_max_false (maxDeployments : Nat) :
    validBip9Deployment maxDeployments maxDeployments = false := by
  simp [validBip9Deployment]

theorem bip9ActiveAfter_always_active (p : DeploymentParams) (chain : Array BlockNode)
    (prev : Option Nat) (h : p.startTime = ALWAYS_ACTIVE) :
    bip9ActiveAfter (getStateFor p chain) prev = true := by
  unfold bip9ActiveAfter
  rw [always_active_is_active p chain prev h]
  rfl

theorem bip9Active_disabled_never_active (p : DeploymentParams) (chain : Array BlockNode)
    (parentOf : Nat → Option Nat) (prev : Option Nat) (blockId : Nat)
    (hdis : deploymentEnabled (.bip9 p) = false) :
    bip9ActiveAfter (getStateFor p chain) prev = false ∧
    bip9ActiveAt (getStateFor p chain) parentOf blockId = false := by
  unfold deploymentEnabled at hdis
  have hnev : p.startTime = NEVER_ACTIVE := by
    cases h : (p.startTime == NEVER_ACTIVE)
    · simp [bne, h] at hdis
    · exact beq_iff_eq.mp h
  refine ⟨?_, ?_⟩
  · unfold bip9ActiveAfter
    rw [never_active_is_failed p chain prev hnev]
    rfl
  · unfold bip9ActiveAt bip9ActiveAfter
    rw [never_active_is_failed p chain (parentOf blockId) hnev]
    rfl

theorem bip9ActiveAfter_genesis_false (p : DeploymentParams) (chain : Array BlockNode)
    (hnotAlways : p.startTime ≠ ALWAYS_ACTIVE) :
    bip9ActiveAfter (getStateFor p chain) none = false := by
  unfold bip9ActiveAfter
  by_cases hnev : p.startTime = NEVER_ACTIVE
  · rw [never_active_is_failed p chain none hnev]; rfl
  · rw [genesis_defined p chain hnotAlways hnev]; rfl

theorem bip9ActiveAfter_same_period (p : DeploymentParams) (chain : Array BlockNode)
    (prev1 prev2 : Option Nat)
    (hsame : periodBoundary p.period chain prev1 = periodBoundary p.period chain prev2) :
    bip9ActiveAfter (getStateFor p chain) prev1 = bip9ActiveAfter (getStateFor p chain) prev2 := by
  unfold bip9ActiveAfter
  rw [same_period_same_state p chain prev1 prev2 hsame]

theorem bip9ActiveAt_same_period (p : DeploymentParams) (chain : Array BlockNode)
    (parentOf : Nat → Option Nat) (id1 id2 : Nat)
    (hsame : periodBoundary p.period chain (parentOf id1) = periodBoundary p.period chain (parentOf id2)) :
    bip9ActiveAt (getStateFor p chain) parentOf id1 = bip9ActiveAt (getStateFor p chain) parentOf id2 :=
  bip9ActiveAfter_same_period p chain (parentOf id1) (parentOf id2) hsame

theorem bip9ActiveAfter_monotone_absorbing (p : DeploymentParams) (chain : Array BlockNode)
    (hmtp : MtpMonotone chain) (prev1 prev2 : Option Nat) (b1 b2 : Nat)
    (hp : p.period > 0)
    (hpb1 : periodBoundary p.period chain prev1 = some b1)
    (hpb2 : periodBoundary p.period chain prev2 = some b2)
    (hanc : IsPeriodAncestor p.period chain b1 b2)
    (hact : bip9ActiveAfter (getStateFor p chain) prev1 = true) :
    bip9ActiveAfter (getStateFor p chain) prev2 = true := by
  have hst1 : getStateFor p chain prev1 = .active := (bip9_activeAfter_iff _ _).mp hact
  have hb1 : IsPeriodBoundary p.period chain b1 := periodBoundary_aligned hp hpb1
  have hb2 : IsPeriodBoundary p.period chain b2 := periodBoundary_aligned hp hpb2
  have hst_b1 : getStateFor p chain (some b1) = .active := by
    rw [← same_period_same_state p chain prev1 (some b1) (hpb1.trans (periodBoundary_idempotent hp hb1).symm)]
    exact hst1
  have hst_b2 : getStateFor p chain (some b2) = .active :=
    active_absorbing p chain hmtp hb2 hanc hst_b1
  have hst2 : getStateFor p chain prev2 = .active := by
    rw [same_period_same_state p chain prev2 (some b2) (hpb2.trans (periodBoundary_idempotent hp hb2).symm)]
    exact hst_b2
  exact (bip9_activeAfter_iff _ _).mpr hst2

theorem bip9ActiveAt_monotone_absorbing (p : DeploymentParams) (chain : Array BlockNode)
    (hmtp : MtpMonotone chain) (parentOf : Nat → Option Nat) (id1 id2 b1 b2 : Nat)
    (hp : p.period > 0)
    (hpb1 : periodBoundary p.period chain (parentOf id1) = some b1)
    (hpb2 : periodBoundary p.period chain (parentOf id2) = some b2)
    (hanc : IsPeriodAncestor p.period chain b1 b2)
    (hact : bip9ActiveAt (getStateFor p chain) parentOf id1 = true) :
    bip9ActiveAt (getStateFor p chain) parentOf id2 = true :=
  bip9ActiveAfter_monotone_absorbing p chain hmtp (parentOf id1) (parentOf id2) b1 b2 hp hpb1 hpb2 hanc hact

theorem bip9ActiveAfter_requires_min_act_height (p : DeploymentParams) (chain : Array BlockNode)
    (prevId : Nat) (node : BlockNode)
    (hnotAlways : p.startTime ≠ ALWAYS_ACTIVE)
    (hnode : getNode chain prevId = some node)
    (hact : bip9ActiveAfter (getStateFor p chain) (some prevId) = true) :
    node.height + 1 ≥ p.minActivationHeight :=
  speedy_trial_active_requires_min_act_height p chain prevId node hnotAlways hnode
    ((bip9_activeAfter_iff _ _).mp hact)

theorem bip9ActiveAfter_lockedIn_boundary_transition (p : DeploymentParams) (chain : Array BlockNode)
    (prev : Option Nat) (b prevB : Nat) (node : BlockNode)
    (h1 : p.startTime ≠ ALWAYS_ACTIVE) (h2 : p.startTime ≠ NEVER_ACTIVE)
    (hp : p.period > 0)
    (hpb : periodBoundary p.period chain prev = some b)
    (hnode : getNode chain b = some node)
    (hmtp : ¬ node.mtp < p.startTime)
    (hprev : prevPeriodBoundary p.period chain b = some prevB)
    (hlocked : getStateFor p chain (some prevB) = .lockedIn) :
    bip9ActiveAfter (getStateFor p chain) prev = true ↔ node.height + 1 ≥ p.minActivationHeight := by
  have hb : IsPeriodBoundary p.period chain b := periodBoundary_aligned hp hpb
  have hprev_b : IsPeriodBoundary p.period chain prevB := prevPeriodBoundary_aligned hp hb hprev
  have heval_prev : evalBoundary p hp chain prevB = .lockedIn := by
    rw [← getStateFor_at_boundary h1 h2 hp hprev_b]
    exact hlocked
  have hstate : getStateFor p chain prev =
      if node.height + 1 ≥ p.minActivationHeight then .active else .lockedIn := by
    rw [same_period_same_state p chain prev (some b) (hpb.trans (periodBoundary_idempotent hp hb).symm)]
    rw [getStateFor_at_boundary h1 h2 hp hb, evalBoundary_unfold]
    simp only [hnode, hmtp, ↓reduceIte, hprev, heval_prev, stepState, stepStateAt]
  rw [bip9_activeAfter_iff, hstate]
  by_cases hge : node.height + 1 ≥ p.minActivationHeight
  · simp [hge]
  · simp [hge]

end VersionBits
