import ScriptNum

namespace Timelock

def LOCKTIME_THRESHOLD : Nat := 500000000
def SEQUENCE_FINAL : UInt32 := 0xffffffff
def SEQUENCE_LOCKTIME_DISABLE_FLAG : UInt32 := 0x80000000
def SEQUENCE_LOCKTIME_TYPE_FLAG : UInt32 := 0x00400000
def SEQUENCE_LOCKTIME_MASK : UInt32 := 0x0000ffff
def SEQUENCE_MASK_ALL : UInt32 := SEQUENCE_LOCKTIME_TYPE_FLAG ||| SEQUENCE_LOCKTIME_MASK

def maskInt64 (x : Int) (mask : Nat) : Nat :=
  (Int64.ofInt x).toUInt64.toNat &&& mask

theorem maskInt64_nonneg (n : Nat) (hn : n < 2 ^ 63) (mask : Nat) :
    maskInt64 (n : Int) mask = n &&& mask := by
  unfold maskInt64
  have h1 : (Int64.ofInt (n : Int)).toUInt64.toNat = n := by
    change (BitVec.ofInt 64 (n : Int)).toNat = n
    rw [BitVec.toNat_ofInt]
    have hlt : (n : Int) < (2 ^ 64 : Nat) := by omega
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg n) hlt]
    rfl
  rw [h1]

def checkLockTime (txLockTime : UInt32) (txInSequence : UInt32) (nLockTime : Int) : Bool :=
  let txLt : Int := txLockTime.toNat
  let thr : Int := LOCKTIME_THRESHOLD
  if !((txLt < thr && nLockTime < thr) || (txLt ≥ thr && nLockTime ≥ thr)) then false
  else if nLockTime > txLt then false
  else if txInSequence == SEQUENCE_FINAL then false
  else true

def checkSequence (txVersion : UInt32) (txInSequence : UInt32) (nSequence : Int) : Bool :=
  if txVersion < 2 then false
  else if (txInSequence &&& SEQUENCE_LOCKTIME_DISABLE_FLAG) != 0 then false
  else
    let txMasked : Nat := (txInSequence &&& SEQUENCE_MASK_ALL).toNat
    let argMasked : Nat := maskInt64 nSequence SEQUENCE_MASK_ALL.toNat
    let typeFlag : Nat := SEQUENCE_LOCKTIME_TYPE_FLAG.toNat
    if !((txMasked < typeFlag && argMasked < typeFlag) || (txMasked ≥ typeFlag && argMasked ≥ typeFlag)) then false
    else if argMasked > txMasked then false
    else true

inductive TimelockErr where
  | ok
  | invalidStackOp
  | scriptNum
  | negativeLocktime
  | unsatisfiedLocktime
  deriving DecidableEq, Repr

structure TimelockFlags where
  cltv : Bool
  csv : Bool
  minimalData : Bool
  discourageUpgradableNops : Bool
  deriving DecidableEq, Repr

def TimelockFlags.Subset (f1 f2 : TimelockFlags) : Prop :=
  (f1.cltv = true → f2.cltv = true) ∧
  (f1.csv = true → f2.csv = true) ∧
  (f1.minimalData = true → f2.minimalData = true) ∧
  (f1.discourageUpgradableNops = true → f2.discourageUpgradableNops = true)

def evalCLTV (stack : List (List UInt8)) (flags : TimelockFlags)
    (txLockTime txInSequence : UInt32) : TimelockErr × List (List UInt8) :=
  if !flags.cltv then (.ok, stack)
  else
    match stack.getLast? with
    | none => (.invalidStackOp, stack)
    | some top =>
      match ScriptNum.decode top flags.minimalData 5 with
      | none => (.scriptNum, stack)
      | some nLockTime =>
        if nLockTime < 0 then (.negativeLocktime, stack)
        else if !checkLockTime txLockTime txInSequence nLockTime then (.unsatisfiedLocktime, stack)
        else (.ok, stack)

def evalCSV (stack : List (List UInt8)) (flags : TimelockFlags)
    (txVersion txInSequence : UInt32) : TimelockErr × List (List UInt8) :=
  if !flags.csv then (.ok, stack)
  else
    match stack.getLast? with
    | none => (.invalidStackOp, stack)
    | some top =>
      match ScriptNum.decode top flags.minimalData 5 with
      | none => (.scriptNum, stack)
      | some nSequence =>
        if nSequence < 0 then (.negativeLocktime, stack)
        else if maskInt64 nSequence SEQUENCE_LOCKTIME_DISABLE_FLAG.toNat != 0 then (.ok, stack)
        else if !checkSequence txVersion txInSequence nSequence then (.unsatisfiedLocktime, stack)
        else (.ok, stack)

theorem checkLockTime_iff (txLT txSeq : UInt32) (n : Int) :
    checkLockTime txLT txSeq n = true ↔
      (((txLT.toNat : Int) < LOCKTIME_THRESHOLD ∧ n < LOCKTIME_THRESHOLD) ∨
       ((txLT.toNat : Int) ≥ LOCKTIME_THRESHOLD ∧ n ≥ LOCKTIME_THRESHOLD)) ∧
      n ≤ (txLT.toNat : Int) ∧
      txSeq ≠ SEQUENCE_FINAL := by
  unfold checkLockTime
  dsimp only
  by_cases hdom : ((txLT.toNat : Int) < LOCKTIME_THRESHOLD ∧ n < LOCKTIME_THRESHOLD) ∨
      ((txLT.toNat : Int) ≥ LOCKTIME_THRESHOLD ∧ n ≥ LOCKTIME_THRESHOLD)
  · have hdb : (((decide ((txLT.toNat : Int) < LOCKTIME_THRESHOLD) && decide (n < LOCKTIME_THRESHOLD)) ||
        (decide ((txLT.toNat : Int) ≥ LOCKTIME_THRESHOLD) && decide (n ≥ LOCKTIME_THRESHOLD)))) = true := by
      rcases hdom with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    simp only [hdb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : n > (txLT.toNat : Int)
    · simp only [hgt, ↓reduceIte, Bool.false_eq_true, false_iff]
      omega
    · simp only [hgt, ↓reduceIte]
      by_cases hseq : txSeq = SEQUENCE_FINAL
      · simp [hseq]
      · have hsb : (txSeq == SEQUENCE_FINAL) = false := by simp [hseq]
        simp only [hsb, Bool.false_eq_true, ↓reduceIte, true_iff]
        exact ⟨hdom, by omega, hseq⟩
  · have hdb : (((decide ((txLT.toNat : Int) < LOCKTIME_THRESHOLD) && decide (n < LOCKTIME_THRESHOLD)) ||
        (decide ((txLT.toNat : Int) ≥ LOCKTIME_THRESHOLD) && decide (n ≥ LOCKTIME_THRESHOLD)))) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      constructor
      · by_cases h1 : (txLT.toNat : Int) < LOCKTIME_THRESHOLD
        · right; intro h2; exact hdom (Or.inl ⟨h1, h2⟩)
        · left; exact h1
      · by_cases h1 : (txLT.toNat : Int) ≥ LOCKTIME_THRESHOLD
        · right; intro h2; exact hdom (Or.inr ⟨h1, h2⟩)
        · left; exact h1
    simp only [hdb, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro h
    exact hdom h.1

theorem checkSequence_iff (txVer txSeq : UInt32) (n : Int) :
    checkSequence txVer txSeq n = true ↔
      ¬ (txVer < 2) ∧
      (txSeq &&& SEQUENCE_LOCKTIME_DISABLE_FLAG) = 0 ∧
      (((txSeq &&& SEQUENCE_MASK_ALL).toNat < SEQUENCE_LOCKTIME_TYPE_FLAG.toNat ∧
        maskInt64 n SEQUENCE_MASK_ALL.toNat < SEQUENCE_LOCKTIME_TYPE_FLAG.toNat) ∨
       ((txSeq &&& SEQUENCE_MASK_ALL).toNat ≥ SEQUENCE_LOCKTIME_TYPE_FLAG.toNat ∧
        maskInt64 n SEQUENCE_MASK_ALL.toNat ≥ SEQUENCE_LOCKTIME_TYPE_FLAG.toNat)) ∧
      maskInt64 n SEQUENCE_MASK_ALL.toNat ≤ (txSeq &&& SEQUENCE_MASK_ALL).toNat := by
  unfold checkSequence
  dsimp only
  by_cases hv : txVer < 2
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    by_cases hd : (txSeq &&& SEQUENCE_LOCKTIME_DISABLE_FLAG) = 0
    · have hdb : ((txSeq &&& SEQUENCE_LOCKTIME_DISABLE_FLAG) != 0) = false := by simp [hd]
      simp only [hdb, Bool.false_eq_true, ↓reduceIte]
      let a := (txSeq &&& SEQUENCE_MASK_ALL).toNat
      let b := maskInt64 n SEQUENCE_MASK_ALL.toNat
      let t := SEQUENCE_LOCKTIME_TYPE_FLAG.toNat
      by_cases hdom : (a < t ∧ b < t) ∨ (a ≥ t ∧ b ≥ t)
      · have hdomb : ((decide (a < t) && decide (b < t)) || (decide (a ≥ t) && decide (b ≥ t))) = true := by
          rcases hdom with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        change (if !((decide (a < t) && decide (b < t)) || (decide (a ≥ t) && decide (b ≥ t))) then false
          else if b > a then false else true) = true ↔ _
        simp only [hdomb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hgt : b > a
        · simp only [hgt, ↓reduceIte, Bool.false_eq_true, false_iff]
          intro ⟨_, _, _, hle⟩; exact absurd hle (by omega)
        · simp only [hgt, ↓reduceIte, true_iff]
          exact ⟨by simp, hd, hdom, by omega⟩
      · have hdomb : ((decide (a < t) && decide (b < t)) || (decide (a ≥ t) && decide (b ≥ t))) = false := by
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          constructor
          · by_cases h1 : a < t
            · right; intro h2; exact hdom (Or.inl ⟨h1, h2⟩)
            · left; exact h1
          · by_cases h1 : a ≥ t
            · right; intro h2; exact hdom (Or.inr ⟨h1, h2⟩)
            · left; exact h1
        change (if !((decide (a < t) && decide (b < t)) || (decide (a ≥ t) && decide (b ≥ t))) then false
          else if b > a then false else true) = true ↔ _
        simp only [hdomb, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro ⟨_, _, hd', _⟩; exact hdom hd'
    · have hdb : ((txSeq &&& SEQUENCE_LOCKTIME_DISABLE_FLAG) != 0) = true := by simp [bne, hd]
      simp [hdb, hd]

theorem checkLockTime_domain_sep (txLT txSeq : UInt32) (n : Int)
    (h : checkLockTime txLT txSeq n = true) :
    ((txLT.toNat : Int) < LOCKTIME_THRESHOLD ↔ n < LOCKTIME_THRESHOLD) := by
  rw [checkLockTime_iff] at h
  rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> intro _ <;> omega

theorem checkLockTime_final_rejects (txLT : UInt32) (n : Int) :
    checkLockTime txLT SEQUENCE_FINAL n = false := by
  cases h : checkLockTime txLT SEQUENCE_FINAL n
  · rfl
  · rw [checkLockTime_iff] at h
    exact absurd rfl h.2.2

theorem checkLockTime_mono_txLockTime (txLT1 txLT2 txSeq : UInt32) (n : Int)
    (hle : txLT1 ≤ txLT2)
    (hsame : (txLT1.toNat < LOCKTIME_THRESHOLD) ↔ (txLT2.toNat < LOCKTIME_THRESHOLD))
    (h : checkLockTime txLT1 txSeq n = true) :
    checkLockTime txLT2 txSeq n = true := by
  have hleNat : txLT1.toNat ≤ txLT2.toNat := hle
  rw [checkLockTime_iff] at h ⊢
  rcases h with ⟨hdom, hcmp, hseq⟩
  refine ⟨?_, by omega, hseq⟩
  rcases hdom with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : txLT2.toNat < LOCKTIME_THRESHOLD := hsame.mp (by omega)
    exact Or.inl ⟨by omega, h2⟩
  · have h1' : ¬ (txLT2.toNat < LOCKTIME_THRESHOLD) := mt hsame.mpr (by omega)
    exact Or.inr ⟨by omega, h2⟩

theorem checkLockTime_antimono_arg (txLT txSeq : UInt32) (n1 n2 : Int)
    (hle : n1 ≤ n2)
    (hsame : (n1 < LOCKTIME_THRESHOLD) ↔ (n2 < LOCKTIME_THRESHOLD))
    (h : checkLockTime txLT txSeq n2 = true) :
    checkLockTime txLT txSeq n1 = true := by
  rw [checkLockTime_iff] at h ⊢
  rcases h with ⟨hdom, hcmp, hseq⟩
  refine ⟨?_, by omega, hseq⟩
  rcases hdom with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, hsame.mpr h2⟩
  · have h2' : ¬ (n1 < LOCKTIME_THRESHOLD) := mt hsame.mp (by omega)
    exact Or.inr ⟨h1, by omega⟩

theorem checkSequence_version_lt_2 (txVer txSeq : UInt32) (n : Int) (hv : txVer < 2) :
    checkSequence txVer txSeq n = false := by
  unfold checkSequence
  simp [hv]

theorem checkSequence_tx_disabled (txVer txSeq : UInt32) (n : Int)
    (hd : (txSeq &&& SEQUENCE_LOCKTIME_DISABLE_FLAG) != 0) :
    checkSequence txVer txSeq n = false := by
  unfold checkSequence
  split
  · rfl
  · simp

theorem checkSequence_domain_sep (txVer txSeq : UInt32) (n : Int)
    (h : checkSequence txVer txSeq n = true) :
    ((txSeq &&& SEQUENCE_MASK_ALL).toNat < SEQUENCE_LOCKTIME_TYPE_FLAG.toNat ↔
      maskInt64 n SEQUENCE_MASK_ALL.toNat < SEQUENCE_LOCKTIME_TYPE_FLAG.toNat) := by
  rw [checkSequence_iff] at h
  rcases h.2.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> intro _ <;> omega

theorem checkSequence_mono_txVersion (txVer1 txVer2 txSeq : UInt32) (n : Int)
    (hle : txVer1 ≤ txVer2) (h : checkSequence txVer1 txSeq n = true) :
    checkSequence txVer2 txSeq n = true := by
  have hleNat : txVer1.toNat ≤ txVer2.toNat := hle
  rw [checkSequence_iff] at h ⊢
  rcases h with ⟨hv1, hd, hdom, hcmp⟩
  refine ⟨?_, hd, hdom, hcmp⟩
  intro hv2
  apply hv1
  show txVer1.toNat < (2 : UInt32).toNat
  have : txVer2.toNat < (2 : UInt32).toNat := hv2
  omega

theorem checkSequence_mono_txSeq (txVer txSeq1 txSeq2 : UInt32) (n : Int)
    (hnotdis : (txSeq2 &&& SEQUENCE_LOCKTIME_DISABLE_FLAG) == 0)
    (htype : ((txSeq1 &&& SEQUENCE_MASK_ALL).toNat < SEQUENCE_LOCKTIME_TYPE_FLAG.toNat) ↔
             ((txSeq2 &&& SEQUENCE_MASK_ALL).toNat < SEQUENCE_LOCKTIME_TYPE_FLAG.toNat))
    (hle : (txSeq1 &&& SEQUENCE_MASK_ALL).toNat ≤ (txSeq2 &&& SEQUENCE_MASK_ALL).toNat)
    (h : checkSequence txVer txSeq1 n = true) :
    checkSequence txVer txSeq2 n = true := by
  rw [checkSequence_iff] at h ⊢
  rcases h with ⟨hv, _, hdom, hcmp⟩
  have hnd : (txSeq2 &&& SEQUENCE_LOCKTIME_DISABLE_FLAG) = 0 := by simpa using hnotdis
  refine ⟨hv, hnd, ?_, by omega⟩
  rcases hdom with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨htype.mp h1, h2⟩
  · have h1' : ¬ ((txSeq2 &&& SEQUENCE_MASK_ALL).toNat < SEQUENCE_LOCKTIME_TYPE_FLAG.toNat) :=
      mt htype.mpr (by omega)
    exact Or.inr ⟨by omega, h2⟩

theorem evalCSV_disable_bypass (stack : List (List UInt8)) (flags : TimelockFlags)
    (txVer txSeq : UInt32) (top : List UInt8) (n : Int)
    (htop : stack.getLast? = some top)
    (hdec : ScriptNum.decode top flags.minimalData 5 = some n)
    (hnn : ¬ n < 0)
    (hdis : maskInt64 n SEQUENCE_LOCKTIME_DISABLE_FLAG.toNat != 0) :
    evalCSV stack flags txVer txSeq = (.ok, stack) := by
  unfold evalCSV
  by_cases hc : flags.csv
  · simp [hc, htop, hdec, hnn, hdis]
  · simp [hc]

theorem evalCLTV_preserves_stack (stack : List (List UInt8)) (flags : TimelockFlags)
    (txLT txSeq : UInt32) :
    (evalCLTV stack flags txLT txSeq).2 = stack := by
  unfold evalCLTV
  by_cases hc : flags.cltv = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases stack.getLast? with
    | none => rfl
    | some top =>
      dsimp only
      cases ScriptNum.decode top flags.minimalData 5 with
      | none => rfl
      | some n =>
        dsimp only
        by_cases hn : n < 0
        · simp [hn]
        · simp only [hn, ↓reduceIte]
          by_cases hck : checkLockTime txLT txSeq n = true <;> simp [hck]
  · simp [hc]

theorem evalCSV_preserves_stack (stack : List (List UInt8)) (flags : TimelockFlags)
    (txVer txSeq : UInt32) :
    (evalCSV stack flags txVer txSeq).2 = stack := by
  unfold evalCSV
  by_cases hc : flags.csv = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases stack.getLast? with
    | none => rfl
    | some top =>
      dsimp only
      cases ScriptNum.decode top flags.minimalData 5 with
      | none => rfl
      | some n =>
        dsimp only
        by_cases hn : n < 0
        · simp [hn]
        · simp only [hn, ↓reduceIte]
          by_cases hdis : (maskInt64 n SEQUENCE_LOCKTIME_DISABLE_FLAG.toNat != 0) = true
          · simp [hdis]
          · simp only [hdis]
            by_cases hck : checkSequence txVer txSeq n = true <;> simp [hck]
  · simp [hc]

theorem evalCLTV_flag_mono (stack : List (List UInt8)) (f1 f2 : TimelockFlags)
    (hsub : f1.Subset f2) (txLT txSeq : UInt32)
    (hok : (evalCLTV stack f2 txLT txSeq).1 = .ok) :
    (evalCLTV stack f1 txLT txSeq).1 = .ok := by
  unfold evalCLTV at hok ⊢
  by_cases hc1 : f1.cltv
  · have hc2 : f2.cltv = true := hsub.1 hc1
    simp only [hc1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    cases hlast : stack.getLast? with
    | none => simp [hlast] at hok
    | some top =>
      simp only [hlast] at hok ⊢
      cases hd2 : ScriptNum.decode top f2.minimalData 5 with
      | none => simp [hd2] at hok
      | some n =>
        have hd1 : ScriptNum.decode top f1.minimalData 5 = some n := by
          cases hm1 : f1.minimalData
          · cases hm2 : f2.minimalData
            · rw [hm2] at hd2; exact hd2
            · rw [hm2] at hd2; exact ScriptNum.decode_minimal_mono top 5 n hd2
          · have hm2 : f2.minimalData = true := hsub.2.2.1 hm1
            rw [hm2] at hd2; exact hd2
        simp only [hd2] at hok
        simp only [hd1]
        exact hok
  · simp [hc1]

theorem evalCSV_flag_mono (stack : List (List UInt8)) (f1 f2 : TimelockFlags)
    (hsub : f1.Subset f2) (txVer txSeq : UInt32)
    (hok : (evalCSV stack f2 txVer txSeq).1 = .ok) :
    (evalCSV stack f1 txVer txSeq).1 = .ok := by
  unfold evalCSV at hok ⊢
  by_cases hc1 : f1.csv
  · have hc2 : f2.csv = true := hsub.2.1 hc1
    simp only [hc1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    cases hlast : stack.getLast? with
    | none => simp [hlast] at hok
    | some top =>
      simp only [hlast] at hok ⊢
      cases hd2 : ScriptNum.decode top f2.minimalData 5 with
      | none => simp [hd2] at hok
      | some n =>
        have hd1 : ScriptNum.decode top f1.minimalData 5 = some n := by
          cases hm1 : f1.minimalData
          · cases hm2 : f2.minimalData
            · rw [hm2] at hd2; exact hd2
            · rw [hm2] at hd2; exact ScriptNum.decode_minimal_mono top 5 n hd2
          · have hm2 : f2.minimalData = true := hsub.2.2.1 hm1
            rw [hm2] at hd2; exact hd2
        simp only [hd2] at hok
        simp only [hd1]
        exact hok
  · simp [hc1]

end Timelock
