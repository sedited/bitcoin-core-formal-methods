import PowArith.Arith256

open Arith256

namespace Pow

structure ConsensusParams where
  powLimit : Nat
  nPowTargetTimespan : Int
  nPowTargetSpacing : Int
  fPowAllowMinDifficultyBlocks : Bool
  fPowNoRetargeting : Bool
  enforceBIP94 : Bool
  deriving Repr, DecidableEq

def difficultyAdjustmentInterval (p : ConsensusParams) : Int :=
  Int.tdiv p.nPowTargetTimespan p.nPowTargetSpacing

def clampTimespan (actual target : Int) : Int :=
  let lo := Int.tdiv target 4
  let hi := target * 4
  let t1 := if actual < lo then lo else actual
  if t1 > hi then hi else t1

def retargetTarget (baseBits : UInt32) (timespan targetTimespan : Int) (powLimit : Nat) : Nat :=
  let bn0 := (setCompact baseBits).val
  let mulArg : Nat := (UInt32.ofNat timespan.toNat).toNat
  let bn1 := mul256 bn0 mulArg
  let bn2 := div256 bn1 (UInt64.ofInt targetTimespan).toNat
  let lim := norm256 powLimit
  if bn2 > lim then lim else bn2

def calculateNextWorkRequired (lastBits firstBits : UInt32) (lastTime firstBlockTime : Int)
    (params : ConsensusParams) : UInt32 :=
  if params.fPowNoRetargeting then
    lastBits
  else
    let nActualTimespan := clampTimespan (lastTime - firstBlockTime) params.nPowTargetTimespan
    let baseBits := if params.enforceBIP94 then firstBits else lastBits
    let bnNew := retargetTarget baseBits nActualTimespan params.nPowTargetTimespan params.powLimit
    getCompact bnNew false

def deriveTarget (nBits : UInt32) (powLimit : Nat) : Option Nat :=
  let r := setCompact nBits
  if r.negative || r.val == 0 || r.overflow || r.val > norm256 powLimit then
    none
  else
    some r.val

def checkProofOfWorkImpl (hash : Nat) (nBits : UInt32) (params : ConsensusParams) : Bool :=
  match deriveTarget nBits params.powLimit with
  | none => false
  | some bnTarget => norm256 hash ≤ bnTarget

def checkProofOfWork (fuzzDeterminism : Bool) (hash : Nat) (nBits : UInt32) (params : ConsensusParams) : Bool :=
  if fuzzDeterminism then ((toBytesLE hash).getD 31 0 &&& 0x80) == 0
  else checkProofOfWorkImpl hash nBits params

def permittedDifficultyTransition (params : ConsensusParams) (height : Int)
    (oldNbits newNbits : UInt32) : Bool :=
  if params.fPowAllowMinDifficultyBlocks then
    true
  else
    let interval := difficultyAdjustmentInterval params
    if Int.tmod height interval == 0 then
      let smallestTimespan := Int.tdiv params.nPowTargetTimespan 4
      let largestTimespan := params.nPowTargetTimespan * 4
      let observedNewTarget := (setCompact newNbits).val
      let largestTarget := retargetTarget oldNbits largestTimespan params.nPowTargetTimespan params.powLimit
      let maxNewTarget := (setCompact (getCompact largestTarget false)).val
      if maxNewTarget < observedNewTarget then
        false
      else
        let smallestTarget := retargetTarget oldNbits smallestTimespan params.nPowTargetTimespan params.powLimit
        let minNewTarget := (setCompact (getCompact smallestTarget false)).val
        if minNewTarget > observedNewTarget then
          false
        else
          true
    else if oldNbits != newNbits then
      false
    else
      true

structure BlockNode where
  height : Int
  time : Int
  bits : UInt32
  deriving Repr, DecidableEq

def walkNonMinDiff (chain : List BlockNode) (interval : Int) (powLimitBits : UInt32) : UInt32 :=
  match chain with
  | [] => powLimitBits
  | [b] => b.bits
  | b :: rest =>
    if Int.tmod b.height interval != 0 && b.bits == powLimitBits then
      walkNonMinDiff rest interval powLimitBits
    else
      b.bits

def getNextWorkRequired (chainDesc : List BlockNode) (blockTime : Int) (params : ConsensusParams) : UInt32 :=
  let powLimitBits := getCompact params.powLimit false
  match chainDesc with
  | [] => powLimitBits
  | last :: _ =>
    let interval := difficultyAdjustmentInterval params
    if Int.tmod (last.height + 1) interval != 0 then
      if params.fPowAllowMinDifficultyBlocks then
        if blockTime > last.time + params.nPowTargetSpacing * 2 then
          powLimitBits
        else
          walkNonMinDiff chainDesc interval powLimitBits
      else
        last.bits
    else
      let idx := (interval - 1).toNat
      let first := chainDesc.getD idx last
      calculateNextWorkRequired last.bits first.bits last.time first.time params

theorem clampTimespan_ge_lo (actual target : Int) (ht : 0 ≤ target) :
    Int.tdiv target 4 ≤ clampTimespan actual target := by
  unfold clampTimespan
  dsimp only
  have hlo : Int.tdiv target 4 ≤ target * 4 := by
    rw [Int.tdiv_eq_ediv_of_nonneg ht]
    omega
  split
  · split <;> omega
  · split <;> omega

theorem clampTimespan_le_hi (actual target : Int) (ht : 0 ≤ target) :
    clampTimespan actual target ≤ target * 4 := by
  unfold clampTimespan
  dsimp only
  have hlo : Int.tdiv target 4 ≤ target * 4 := by
    rw [Int.tdiv_eq_ediv_of_nonneg ht]
    omega
  split
  · split <;> omega
  · split <;> omega

theorem retargetTarget_le_powLimit (baseBits : UInt32) (ts target : Int) (powLimit : Nat) :
    retargetTarget baseBits ts target powLimit ≤ norm256 powLimit := by
  unfold retargetTarget
  dsimp only
  split
  · exact Nat.le_refl _
  · omega

theorem retargetTarget_lt_mod256 (baseBits : UInt32) (ts target : Int) (powLimit : Nat) :
    retargetTarget baseBits ts target powLimit < MOD256 := by
  exact Nat.lt_of_le_of_lt (retargetTarget_le_powLimit baseBits ts target powLimit) (norm256_lt powLimit)

theorem deriveTarget_none_of_negative (nBits : UInt32) (powLimit : Nat)
    (h : (setCompact nBits).negative = true) :
    deriveTarget nBits powLimit = none := by
  unfold deriveTarget
  simp [h]

theorem deriveTarget_none_of_zero (nBits : UInt32) (powLimit : Nat)
    (h : (setCompact nBits).val = 0) :
    deriveTarget nBits powLimit = none := by
  unfold deriveTarget
  simp [h]

theorem deriveTarget_none_of_overflow (nBits : UInt32) (powLimit : Nat)
    (h : (setCompact nBits).overflow = true) :
    deriveTarget nBits powLimit = none := by
  unfold deriveTarget
  simp [h]

theorem deriveTarget_none_of_above_limit (nBits : UInt32) (powLimit : Nat)
    (h : (setCompact nBits).val > norm256 powLimit) :
    deriveTarget nBits powLimit = none := by
  unfold deriveTarget
  simp [h]

theorem deriveTarget_some_bounds (nBits : UInt32) (powLimit t : Nat)
    (h : deriveTarget nBits powLimit = some t) :
    0 < t ∧ t ≤ norm256 powLimit ∧ (setCompact nBits).negative = false ∧ (setCompact nBits).overflow = false := by
  unfold deriveTarget at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i hcond
    injection h with ht
    subst ht
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hcond
    refine ⟨Nat.pos_of_ne_zero hcond.1.1.2, Nat.le_of_not_lt hcond.2, ?_, ?_⟩
    · cases hn : (setCompact nBits).negative
      · rfl
      · exact absurd hn hcond.1.1.1
    · cases ho : (setCompact nBits).overflow
      · rfl
      · exact absurd ho hcond.1.2

theorem checkProofOfWorkImpl_false_of_negative (hash : Nat) (nBits : UInt32) (params : ConsensusParams)
    (h : (setCompact nBits).negative = true) :
    checkProofOfWorkImpl hash nBits params = false := by
  unfold checkProofOfWorkImpl
  rw [deriveTarget_none_of_negative nBits params.powLimit h]

theorem checkProofOfWorkImpl_false_of_zero (hash : Nat) (nBits : UInt32) (params : ConsensusParams)
    (h : (setCompact nBits).val = 0) :
    checkProofOfWorkImpl hash nBits params = false := by
  unfold checkProofOfWorkImpl
  rw [deriveTarget_none_of_zero nBits params.powLimit h]

theorem checkProofOfWorkImpl_false_of_overflow (hash : Nat) (nBits : UInt32) (params : ConsensusParams)
    (h : (setCompact nBits).overflow = true) :
    checkProofOfWorkImpl hash nBits params = false := by
  unfold checkProofOfWorkImpl
  rw [deriveTarget_none_of_overflow nBits params.powLimit h]

theorem checkProofOfWorkImpl_false_of_above_limit (hash : Nat) (nBits : UInt32) (params : ConsensusParams)
    (h : (setCompact nBits).val > norm256 params.powLimit) :
    checkProofOfWorkImpl hash nBits params = false := by
  unfold checkProofOfWorkImpl
  rw [deriveTarget_none_of_above_limit nBits params.powLimit h]

theorem checkProofOfWorkImpl_true_le_powLimit (hash : Nat) (nBits : UInt32) (params : ConsensusParams)
    (h : checkProofOfWorkImpl hash nBits params = true) :
    norm256 hash ≤ norm256 params.powLimit := by
  unfold checkProofOfWorkImpl at h
  cases hd : deriveTarget nBits params.powLimit with
  | none => rw [hd] at h; contradiction
  | some t =>
    rw [hd] at h
    have hle : norm256 hash ≤ t := of_decide_eq_true h
    have hb := deriveTarget_some_bounds nBits params.powLimit t hd
    exact Nat.le_trans hle hb.2.1

theorem checkProofOfWorkImpl_monotone_hash (h1 h2 : Nat) (nBits : UInt32) (params : ConsensusParams)
    (hle : norm256 h1 ≤ norm256 h2)
    (hok : checkProofOfWorkImpl h2 nBits params = true) :
    checkProofOfWorkImpl h1 nBits params = true := by
  unfold checkProofOfWorkImpl at hok ⊢
  cases hd : deriveTarget nBits params.powLimit with
  | none => rw [hd] at hok; contradiction
  | some t =>
    rw [hd] at hok
    have h2le : norm256 h2 ≤ t := of_decide_eq_true hok
    exact decide_eq_true (Nat.le_trans hle h2le)

theorem permittedDifficultyTransition_minDiff (params : ConsensusParams) (height : Int)
    (oldNbits newNbits : UInt32) (h : params.fPowAllowMinDifficultyBlocks = true) :
    permittedDifficultyTransition params height oldNbits newNbits = true := by
  unfold permittedDifficultyTransition
  simp [h]

theorem permittedDifficultyTransition_nonRetarget_eq (params : ConsensusParams) (height : Int)
    (oldNbits newNbits : UInt32)
    (hmin : params.fPowAllowMinDifficultyBlocks = false)
    (hmod : Int.tmod height (difficultyAdjustmentInterval params) ≠ 0) :
    permittedDifficultyTransition params height oldNbits newNbits = (oldNbits == newNbits) := by
  unfold permittedDifficultyTransition
  have hbeq : (Int.tmod height (difficultyAdjustmentInterval params) == 0) = false := by
    simp [hmod]
  simp only [hmin, Bool.false_eq_true, ↓reduceIte, hbeq]
  by_cases heq : oldNbits = newNbits
  · simp [heq]
  · simp [heq]

theorem calculateNextWorkRequired_noRetarget (lastBits firstBits : UInt32)
    (lastTime firstTime : Int) (params : ConsensusParams)
    (h : params.fPowNoRetargeting = true) :
    calculateNextWorkRequired lastBits firstBits lastTime firstTime params = lastBits := by
  unfold calculateNextWorkRequired
  simp [h]

theorem checkProofOfWork_eq_impl (hash : Nat) (nBits : UInt32) (params : ConsensusParams) :
    checkProofOfWork false hash nBits params = checkProofOfWorkImpl hash nBits params := rfl

theorem checkProofOfWork_iff (hash : Nat) (nBits : UInt32) (params : ConsensusParams) :
    checkProofOfWork false hash nBits params = true ↔
      ∃ t, deriveTarget nBits params.powLimit = some t ∧ norm256 hash ≤ t := by
  unfold checkProofOfWork checkProofOfWorkImpl
  simp only [Bool.false_eq_true, ite_false]
  cases deriveTarget nBits params.powLimit with
  | none => simp
  | some t => simp

set_option maxRecDepth 8192 in
theorem checkProofOfWork_fuzz (hash : Nat) (nBits : UInt32) (params : ConsensusParams) :
    checkProofOfWork true hash nBits params = decide (norm256 hash < 2 ^ 255) := by
  unfold checkProofOfWork toBytesLE norm256
  simp only [ite_true]
  have hlt : hash % MOD256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
  generalize hash % MOD256 = v at hlt ⊢
  have hget : ((List.range 32).map fun i => UInt8.ofNat ((v >>> (8 * i)) % 256)).getD 31 0 =
      UInt8.ofNat ((v >>> 248) % 256) := by
    simp [List.getD]
  rw [hget, Nat.shiftRight_eq_div_pow]
  have hq : v / 2 ^ 248 < 256 := by omega
  rw [Nat.mod_eq_of_lt hq]
  have key : ∀ q : Nat, q < 256 → ((UInt8.ofNat q &&& 0x80) == 0) = decide (q < 128) := by decide
  rw [key _ hq]
  apply decide_eq_decide.mpr
  omega

theorem getNextWorkRequired_empty (blockTime : Int) (params : ConsensusParams) :
    getNextWorkRequired [] blockTime params = getCompact params.powLimit false := rfl

theorem getNextWorkRequired_nonRetarget (last : BlockNode) (rest : List BlockNode) (blockTime : Int)
    (params : ConsensusParams)
    (hr : Int.tmod (last.height + 1) (difficultyAdjustmentInterval params) ≠ 0)
    (hm : params.fPowAllowMinDifficultyBlocks = false) :
    getNextWorkRequired (last :: rest) blockTime params = last.bits := by
  simp [getNextWorkRequired, hr, hm]

theorem getNextWorkRequired_minDiff_late (last : BlockNode) (rest : List BlockNode) (blockTime : Int)
    (params : ConsensusParams)
    (hr : Int.tmod (last.height + 1) (difficultyAdjustmentInterval params) ≠ 0)
    (hm : params.fPowAllowMinDifficultyBlocks = true)
    (ht : blockTime > last.time + params.nPowTargetSpacing * 2) :
    getNextWorkRequired (last :: rest) blockTime params = getCompact params.powLimit false := by
  simp [getNextWorkRequired, hr, hm, ht]

theorem getNextWorkRequired_minDiff_walk (last : BlockNode) (rest : List BlockNode) (blockTime : Int)
    (params : ConsensusParams)
    (hr : Int.tmod (last.height + 1) (difficultyAdjustmentInterval params) ≠ 0)
    (hm : params.fPowAllowMinDifficultyBlocks = true)
    (ht : ¬ blockTime > last.time + params.nPowTargetSpacing * 2) :
    getNextWorkRequired (last :: rest) blockTime params =
      walkNonMinDiff (last :: rest) (difficultyAdjustmentInterval params) (getCompact params.powLimit false) := by
  simp only [getNextWorkRequired, ne_eq, hr, not_false_eq_true, bne_iff_ne, hm, ite_true, ht, ite_false]

theorem getNextWorkRequired_retarget (last : BlockNode) (rest : List BlockNode) (blockTime : Int)
    (params : ConsensusParams)
    (hr : Int.tmod (last.height + 1) (difficultyAdjustmentInterval params) = 0) :
    getNextWorkRequired (last :: rest) blockTime params =
      let first := (last :: rest).getD (difficultyAdjustmentInterval params - 1).toNat last
      calculateNextWorkRequired last.bits first.bits last.time first.time params := by
  simp [getNextWorkRequired, hr]

end Pow
