import Common.Bytes

namespace SigOps

open Bytes

def WITNESS_SCALE_FACTOR : Nat := 4

def MAX_PUBKEYS_PER_MULTISIG : Nat := 20

def sigOpAdd (fAccurate : Bool) (op : UInt8) (lastOp : Option UInt8) : Nat :=
  if op == 0xac || op == 0xad then 1
  else if op == 0xae || op == 0xaf then
    match lastOp with
    | some lo =>
      if fAccurate && 0x51 ≤ lo && lo ≤ 0x60 then lo.toNat - 0x50
      else MAX_PUBKEYS_PER_MULTISIG
    | none => MAX_PUBKEYS_PER_MULTISIG
  else 0

def getSigOpCountAux (fAccurate : Bool) (s : List UInt8) (lastOp : Option UInt8) (acc : Nat) : Nat :=
  if s.isEmpty then acc
  else
    match h : getScriptOp s with
    | .err _ => acc
    | .ok op _ rest =>
      have _ := getScriptOp_rest_lt h
      getSigOpCountAux fAccurate rest (some op) (acc + sigOpAdd fAccurate op lastOp)
termination_by s.length

def getSigOpCount (fAccurate : Bool) (s : List UInt8) : Nat :=
  getSigOpCountAux fAccurate s none 0

def lastPushDataAux (s : List UInt8) (lastData : List UInt8) : Option (List UInt8) :=
  if s.isEmpty then some lastData
  else
    match h : getScriptOp s with
    | .err _ => none
    | .ok op data rest =>
      if op > 0x60 then none
      else
        have _ := getScriptOp_rest_lt h
        lastPushDataAux rest data
termination_by s.length

def getP2SHScriptSigOpCount (scriptPubKey scriptSig : List UInt8) : Nat :=
  if !isPayToScriptHash scriptPubKey then
    getSigOpCount true scriptPubKey
  else
    match lastPushDataAux scriptSig [] with
    | none => 0
    | some redeem => getSigOpCount true redeem

def witnessSigOps (witVer : Nat) (program : List UInt8) (witness : List (List UInt8)) : Nat :=
  if witVer == 0 then
    if program.length == 20 then 1
    else if program.length == 32 then
      match witness.getLast? with
      | some script => getSigOpCount true script
      | none => 0
    else 0
  else 0

def countWitnessSigOpsRaw (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8)) : Nat :=
  match isWitnessProgram scriptPubKey with
  | some (wv, wp) => witnessSigOps wv wp witness
  | none =>
    if isPayToScriptHash scriptPubKey then
      match lastPushDataAux scriptSig [] with
      | some sub =>
        match isWitnessProgram sub with
        | some (wv, wp) => witnessSigOps wv wp witness
        | none => 0
      | none => 0
    else 0

theorem sigOpAdd_accurate_le (op : UInt8) (lo : Option UInt8) :
    sigOpAdd true op lo ≤ sigOpAdd false op lo := by
  unfold sigOpAdd MAX_PUBKEYS_PER_MULTISIG
  split
  · exact Nat.le_refl 1
  · split
    · cases lo with
      | none => exact Nat.le_refl 20
      | some b =>
        simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        by_cases h : (0x51 ≤ b && b ≤ 0x60) = true
        · simp only [h, ↓reduceIte]
          have hle : b.toNat ≤ 0x60 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact UInt8.le_iff_toNat_le.mp h.2
          omega
        · simp [h]
    · exact Nat.le_refl 0

theorem getSigOpCountAux_accurate_le (s : List UInt8) (lo : Option UInt8) (a1 a2 : Nat)
    (h : a1 ≤ a2) :
    getSigOpCountAux true s lo a1 ≤ getSigOpCountAux false s lo a2 := by
  induction hn : s.length using Nat.strongRecOn generalizing s lo a1 a2 with
  | ind n ih =>
    unfold getSigOpCountAux
    cases hs : s.isEmpty with
    | true => simp [h]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact h
      · next op data rest hgop =>
        have hlt : rest.length < n := by rw [← hn]; exact getScriptOp_rest_lt hgop
        have hadd := sigOpAdd_accurate_le op lo
        exact ih rest.length hlt rest (some op) (a1 + sigOpAdd true op lo) (a2 + sigOpAdd false op lo)
          (by omega) rfl

theorem accurate_le_inaccurate (s : List UInt8) :
    getSigOpCount true s ≤ getSigOpCount false s :=
  getSigOpCountAux_accurate_le s none 0 0 (Nat.le_refl 0)

theorem lastPushDataAux_isSome_iff_isPushOnly (s d : List UInt8) :
    (lastPushDataAux s d).isSome = true ↔ isPushOnly s = true := by
  induction hn : s.length using Nat.strongRecOn generalizing s d with
  | ind n ih =>
    unfold lastPushDataAux isPushOnly isPushOnlyAux
    cases hs : s.isEmpty with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · next _ h1 =>
        split
        · simp
        · next _ _ _ h2 => rw [h1] at h2; cases h2
      · next op1 d1 rest1 h1 =>
        by_cases hgt : op1 > 0x60
        · simp only [hgt, ↓reduceIte]
          split
          · simp
          · next _ _ _ h2 =>
            rw [h1] at h2; injection h2 with ho _ _; subst ho
            simp [hgt]
        · simp only [hgt, ↓reduceIte]
          split
          · next _ h2 => rw [h1] at h2; cases h2
          · next _ _ _ h2 =>
            rw [h1] at h2; injection h2 with ho hd hr; subst ho hd hr
            simp only [hgt, ↓reduceIte]
            have hlt : rest1.length < n := by rw [← hn]; exact getScriptOp_rest_lt h1
            exact ih rest1.length hlt rest1 d1 rfl

theorem p2sh_sigops_zero_when_non_pushonly (spk ss : List UInt8)
    (hp2sh : isPayToScriptHash spk = true) (hnp : isPushOnly ss = false) :
    getP2SHScriptSigOpCount spk ss = 0 := by
  unfold getP2SHScriptSigOpCount
  simp only [hp2sh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases h : lastPushDataAux ss [] with
  | none => rfl
  | some r =>
    have his : (lastPushDataAux ss []).isSome = true := by simp [h]
    rw [lastPushDataAux_isSome_iff_isPushOnly] at his
    rw [hnp] at his
    cases his

theorem p2sh_sigops_uses_last_push (spk ss redeem : List UInt8)
    (hp2sh : isPayToScriptHash spk = true) (hlast : lastPushDataAux ss [] = some redeem) :
    getP2SHScriptSigOpCount spk ss = getSigOpCount true redeem := by
  simp [getP2SHScriptSigOpCount, hp2sh, hlast]

theorem witness_sigops_v0_p2wpkh_eq_one (program : List UInt8) (witness : List (List UInt8))
    (hlen : program.length = 20) :
    witnessSigOps 0 program witness = 1 := by
  simp [witnessSigOps, hlen]

theorem witness_sigops_v0_p2wsh_accurate (program : List UInt8) (rest : List (List UInt8))
    (wscript : List UInt8) (hlen : program.length = 32) :
    witnessSigOps 0 program (rest ++ [wscript]) = getSigOpCount true wscript := by
  simp [witnessSigOps, hlen]

theorem witness_sigops_v0_p2wsh_empty (program : List UInt8) (hlen : program.length = 32) :
    witnessSigOps 0 program [] = 0 := by
  simp [witnessSigOps, hlen]

theorem witness_sigops_v1_taproot_zero (program : List UInt8) (witness : List (List UInt8)) :
    witnessSigOps 1 program witness = 0 := by
  rfl

theorem witness_sigops_future_zero (witVer : Nat) (program : List UInt8)
    (witness : List (List UInt8)) (hne : witVer ≠ 0) :
    witnessSigOps witVer program witness = 0 := by
  unfold witnessSigOps
  have hbeq : (witVer == 0) = false := beq_false_of_ne hne
  simp [hbeq]

def sumLegacyScripts : List (List UInt8) → Nat
  | [] => 0
  | s :: rest => getSigOpCount false s + sumLegacyScripts rest

def legacySigOpCount (scriptSigs scriptPubKeys : List (List UInt8)) : Nat :=
  sumLegacyScripts scriptSigs + sumLegacyScripts scriptPubKeys

def countWitnessSigOpsIf (witnessEnabled : Bool) (scriptSig scriptPubKey : List UInt8)
    (witness : List (List UInt8)) : Nat :=
  if !witnessEnabled then 0 else countWitnessSigOpsRaw scriptSig scriptPubKey witness

def txSigOpCost (isCoinbase p2shEnabled : Bool) (legacyOps p2shOps witnessOps : Nat) : Nat :=
  let base := legacyOps * WITNESS_SCALE_FACTOR
  if isCoinbase then base
  else base + (if p2shEnabled then p2shOps * WITNESS_SCALE_FACTOR else 0) + witnessOps

theorem countWitnessSigOpsIf_false (ss spk : List UInt8) (witness : List (List UInt8)) :
    countWitnessSigOpsIf false ss spk witness = 0 := rfl

theorem countWitnessSigOpsIf_mono (ss spk : List UInt8) (witness : List (List UInt8))
    {w1 w2 : Bool} (hw : w1 = true → w2 = true) :
    countWitnessSigOpsIf w1 ss spk witness ≤ countWitnessSigOpsIf w2 ss spk witness := by
  cases w1 with
  | false => simp [countWitnessSigOpsIf]
  | true => simp [countWitnessSigOpsIf, hw rfl]

theorem txSigOpCost_coinbase (p2shEnabled : Bool) (legacyOps p2shOps witnessOps : Nat) :
    txSigOpCost true p2shEnabled legacyOps p2shOps witnessOps =
      legacyOps * WITNESS_SCALE_FACTOR := rfl

theorem txSigOpCost_nonCoinbase (p2shEnabled : Bool) (legacyOps p2shOps witnessOps : Nat) :
    txSigOpCost false p2shEnabled legacyOps p2shOps witnessOps =
      legacyOps * WITNESS_SCALE_FACTOR +
      (if p2shEnabled then p2shOps * WITNESS_SCALE_FACTOR else 0) +
      witnessOps := rfl

theorem txSigOpCost_mono (isCoinbase : Bool) {p1 p2 : Bool} (hp : p1 = true → p2 = true)
    (legacyOps p2shOps : Nat) {w1 w2 : Nat} (hw : w1 ≤ w2) :
    txSigOpCost isCoinbase p1 legacyOps p2shOps w1 ≤
      txSigOpCost isCoinbase p2 legacyOps p2shOps w2 := by
  unfold txSigOpCost
  cases isCoinbase with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases p1 with
    | false => simp; omega
    | true => simp [hp rfl]; omega

theorem txSigOpCost_witness_discount (isCoinbase p2shEnabled : Bool)
    (legacyOps p2shOps witnessOps witnessRaw : Nat) (hw : witnessOps ≤ witnessRaw) :
    txSigOpCost isCoinbase p2shEnabled legacyOps p2shOps witnessOps ≤
      WITNESS_SCALE_FACTOR * (legacyOps + p2shOps + witnessRaw) := by
  unfold txSigOpCost WITNESS_SCALE_FACTOR
  cases isCoinbase with
  | true => simp; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases p2shEnabled <;> simp <;> omega

theorem foldl_add_mono {α : Type} (f g : α → Nat) (hfg : ∀ x, f x ≤ g x)
    (l : List α) (a1 a2 : Nat) (ha : a1 ≤ a2) :
    l.foldl (fun acc x => acc + f x) a1 ≤ l.foldl (fun acc x => acc + g x) a2 := by
  induction l generalizing a1 a2 with
  | nil => exact ha
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hx := hfg x
    exact ih (a1 + f x) (a2 + g x) (by omega)

end SigOps
