import Psbt.Types

namespace Psbt

open Bytes
open ConsensusSer

def computeTimeLockLoop : List PSBTInput → Option UInt32 → Option UInt32 → Option (Option UInt32 × Option UInt32)
  | [], tl, hl => some (tl, hl)
  | inp :: rest, tl, hl =>
    let res : Option (Option UInt32 × Option UInt32) :=
      if inp.timeLocktime.isSome && inp.heightLocktime.isNone then
        if tl.isNone then none else some (tl, none)
      else if inp.timeLocktime.isNone && inp.heightLocktime.isSome then
        if hl.isNone then none else some (none, hl)
      else
        some (tl, hl)
    match res with
    | none => none
    | some (tl1, hl1) =>
      let tl2 := match inp.timeLocktime, tl1 with
        | some itl, some cur => some (if cur < itl then itl else cur)
        | _, _ => tl1
      let hl2 := match inp.heightLocktime, hl1 with
        | some ihl, some cur => some (if cur < ihl then ihl else cur)
        | _, _ => hl1
      computeTimeLockLoop rest tl2 hl2

def PartiallySignedTransaction.computeTimeLock (psbt : PartiallySignedTransaction) : Option UInt32 :=
  if psbt.getVersion ≥ 2 then
    match computeTimeLockLoop psbt.inputs (some 0) (some 0) with
    | none => none
    | some (tl, hl) =>
      match hl with
      | some h =>
        if h > 0 then some h
        else
          match tl with
          | some t => if t > 0 then some t else some (psbt.fallbackLocktime.getD 0)
          | none => some (psbt.fallbackLocktime.getD 0)
      | none =>
        match tl with
        | some t => if t > 0 then some t else some (psbt.fallbackLocktime.getD 0)
        | none => some (psbt.fallbackLocktime.getD 0)
  else
    some (psbt.fallbackLocktime.getD 0)

def PartiallySignedTransaction.getUnsignedTx (psbt : PartiallySignedTransaction) : Option Transaction := do
  let lockTime ← psbt.computeTimeLock
  let vin := psbt.inputs.map fun inp =>
    { prevout := { hash := inp.prevTxid, n := inp.prevOut }
      scriptSig := []
      nSequence := inp.sequence.getD SEQUENCE_FINAL
      witness := [] }
  let vout := psbt.outputs.map fun out =>
    { nValue := out.amount, scriptPubKey := out.script }
  some { version := psbt.txVersion, vin, vout, lockTime }

def PartiallySignedTransaction.getUniqueID (psbt : PartiallySignedTransaction) : Option (List UInt8) := do
  let mtx ← psbt.getUnsignedTx
  let mtx' :=
    if psbt.getVersion ≥ 2 then
      { mtx with vin := mtx.vin.map (fun inp => { inp with nSequence := 0 }) }
    else
      mtx
  some (txidOf mtx')

def optMerge {α : Type} (a b : Option α) : Option α :=
  match a with
  | some x => some x
  | none => b

def listMerge {α : Type} (a b : List α) : List α :=
  if a.isEmpty then b else a

def hash32Merge (a b : List UInt8) : List UInt8 :=
  if isAllZeros a then b else a

def txOutMerge (a b : TxOut) : TxOut :=
  if txOutIsNull a then b else a

def mergeTxModifiable (a b : Option UInt8) : Option UInt8 :=
  match a, b with
  | none, none => none
  | _, _ =>
    let av := a.getD 0
    let bv := b.getD 0
    let andBits := (av &&& bv) &&& (0xfb : UInt8)
    let bit2 := (av ||| bv) &&& (0x04 : UInt8)
    some (andBits ||| bit2)

def PSBTInput.merge (a b : PSBTInput) : PSBTInput :=
  { psbtVersion := a.psbtVersion
    nonWitnessUtxo := optMerge a.nonWitnessUtxo b.nonWitnessUtxo
    witnessUtxo := txOutMerge a.witnessUtxo b.witnessUtxo
    redeemScript := listMerge a.redeemScript b.redeemScript
    witnessScript := listMerge a.witnessScript b.witnessScript
    finalScriptSig := listMerge a.finalScriptSig b.finalScriptSig
    finalScriptWitness := listMerge a.finalScriptWitness b.finalScriptWitness
    sighashType := optMerge a.sighashType b.sighashType
    ripemd160Preimages := kvMerge a.ripemd160Preimages b.ripemd160Preimages
    sha256Preimages := kvMerge a.sha256Preimages b.sha256Preimages
    hash160Preimages := kvMerge a.hash160Preimages b.hash160Preimages
    hash256Preimages := kvMerge a.hash256Preimages b.hash256Preimages
    prevTxid := a.prevTxid
    prevOut := a.prevOut
    sequence := optMerge a.sequence b.sequence
    timeLocktime := optMerge a.timeLocktime b.timeLocktime
    heightLocktime := optMerge a.heightLocktime b.heightLocktime
    tapKeySig := listMerge a.tapKeySig b.tapKeySig
    tapInternalKey := hash32Merge a.tapInternalKey b.tapInternalKey
    tapMerkleRoot := hash32Merge a.tapMerkleRoot b.tapMerkleRoot
    proprietary := kvMerge a.proprietary b.proprietary
    unknown := kvMerge a.unknown b.unknown }

def PSBTOutput.merge (a b : PSBTOutput) : PSBTOutput :=
  { psbtVersion := a.psbtVersion
    redeemScript := listMerge a.redeemScript b.redeemScript
    witnessScript := listMerge a.witnessScript b.witnessScript
    tapInternalKey := hash32Merge a.tapInternalKey b.tapInternalKey
    amount := a.amount
    script := a.script
    proprietary := kvMerge a.proprietary b.proprietary
    unknown := kvMerge a.unknown b.unknown }

def mergeInputs : List PSBTInput → List PSBTInput → List PSBTInput
  | [], _ => []
  | a :: as, [] => a :: as
  | a :: as, b :: bs => a.merge b :: mergeInputs as bs

def mergeOutputs : List PSBTOutput → List PSBTOutput → List PSBTOutput
  | [], _ => []
  | a :: as, [] => a :: as
  | a :: as, b :: bs => a.merge b :: mergeOutputs as bs

def PartiallySignedTransaction.merge (a b : PartiallySignedTransaction) :
    Option PartiallySignedTransaction :=
  match a.getUniqueID, b.getUniqueID with
  | some idA, some idB =>
    if idA != idB then none
    else if a.getVersion != b.getVersion then none
    else if a.inputs.length != b.inputs.length || a.outputs.length != b.outputs.length then none
    else
      some {
        version := a.version
        txVersion := a.txVersion
        fallbackLocktime := optMerge a.fallbackLocktime b.fallbackLocktime
        txModifiable := mergeTxModifiable a.txModifiable b.txModifiable
        inputs := mergeInputs a.inputs b.inputs
        outputs := mergeOutputs a.outputs b.outputs
        proprietary := kvMerge a.proprietary b.proprietary
        unknown := kvMerge a.unknown b.unknown
      }
  | _, _ => none

def combinePSBTsLoop (acc : PartiallySignedTransaction) :
    List PartiallySignedTransaction → Option PartiallySignedTransaction
  | [] => some acc
  | p :: rest =>
    match acc.merge p with
    | none => none
    | some acc' => combinePSBTsLoop acc' rest

def combinePSBTs : List PartiallySignedTransaction → Option PartiallySignedTransaction
  | [] => none
  | p :: rest => combinePSBTsLoop p rest

def PSBTInput.MapsSorted (inp : PSBTInput) : Prop :=
  kvSorted inp.ripemd160Preimages ∧
  kvSorted inp.sha256Preimages ∧
  kvSorted inp.hash160Preimages ∧
  kvSorted inp.hash256Preimages ∧
  kvSorted inp.proprietary ∧
  kvSorted inp.unknown

def PSBTOutput.MapsSorted (out : PSBTOutput) : Prop :=
  kvSorted out.proprietary ∧ kvSorted out.unknown

def PartiallySignedTransaction.MapsSorted (psbt : PartiallySignedTransaction) : Prop :=
  kvSorted psbt.proprietary ∧
  kvSorted psbt.unknown ∧
  (∀ inp ∈ psbt.inputs, inp.MapsSorted) ∧
  (∀ out ∈ psbt.outputs, out.MapsSorted)

def OptNoConflict {α : Type} (a b : Option α) : Prop :=
  ∀ x y, a = some x → b = some y → x = y

def ListNoConflict {α : Type} (a b : List α) : Prop :=
  a.isEmpty = false → b.isEmpty = false → a = b

def Hash32NoConflict (a b : List UInt8) : Prop :=
  isAllZeros a = false → isAllZeros b = false → a = b

def TxOutNoConflict (a b : TxOut) : Prop :=
  txOutIsNull a = false → txOutIsNull b = false → a = b

def PSBTInput.NonConflicting (a b : PSBTInput) : Prop :=
  a.psbtVersion = b.psbtVersion ∧
  a.prevTxid = b.prevTxid ∧
  a.prevOut = b.prevOut ∧
  OptNoConflict a.nonWitnessUtxo b.nonWitnessUtxo ∧
  (txOutIsNull a.witnessUtxo = true → txOutIsNull b.witnessUtxo = true → a.witnessUtxo = b.witnessUtxo) ∧
  TxOutNoConflict a.witnessUtxo b.witnessUtxo ∧
  ListNoConflict a.redeemScript b.redeemScript ∧
  ListNoConflict a.witnessScript b.witnessScript ∧
  ListNoConflict a.finalScriptSig b.finalScriptSig ∧
  ListNoConflict a.finalScriptWitness b.finalScriptWitness ∧
  OptNoConflict a.sighashType b.sighashType ∧
  kvNoConflict a.ripemd160Preimages b.ripemd160Preimages ∧
  kvNoConflict a.sha256Preimages b.sha256Preimages ∧
  kvNoConflict a.hash160Preimages b.hash160Preimages ∧
  kvNoConflict a.hash256Preimages b.hash256Preimages ∧
  OptNoConflict a.sequence b.sequence ∧
  OptNoConflict a.timeLocktime b.timeLocktime ∧
  OptNoConflict a.heightLocktime b.heightLocktime ∧
  ListNoConflict a.tapKeySig b.tapKeySig ∧
  (isAllZeros a.tapInternalKey = true → isAllZeros b.tapInternalKey = true → a.tapInternalKey = b.tapInternalKey) ∧
  Hash32NoConflict a.tapInternalKey b.tapInternalKey ∧
  (isAllZeros a.tapMerkleRoot = true → isAllZeros b.tapMerkleRoot = true → a.tapMerkleRoot = b.tapMerkleRoot) ∧
  Hash32NoConflict a.tapMerkleRoot b.tapMerkleRoot ∧
  kvNoConflict a.proprietary b.proprietary ∧
  kvNoConflict a.unknown b.unknown

def PSBTOutput.NonConflicting (a b : PSBTOutput) : Prop :=
  a.psbtVersion = b.psbtVersion ∧
  a.amount = b.amount ∧
  a.script = b.script ∧
  ListNoConflict a.redeemScript b.redeemScript ∧
  ListNoConflict a.witnessScript b.witnessScript ∧
  (isAllZeros a.tapInternalKey = true → isAllZeros b.tapInternalKey = true → a.tapInternalKey = b.tapInternalKey) ∧
  Hash32NoConflict a.tapInternalKey b.tapInternalKey ∧
  kvNoConflict a.proprietary b.proprietary ∧
  kvNoConflict a.unknown b.unknown

theorem computeTimeLock_v0 (psbt : PartiallySignedTransaction) (hv : psbt.getVersion < 2) :
    psbt.computeTimeLock = some (psbt.fallbackLocktime.getD 0) := by
  unfold PartiallySignedTransaction.computeTimeLock
  have h : ¬ (psbt.getVersion ≥ 2) := by
    intro hge
    have h1 := UInt32.lt_iff_toNat_lt.mp hv
    have h2 := UInt32.le_iff_toNat_le.mp hge
    omega
  simp [h]

theorem computeTimeLock_conflict_none (psbt : PartiallySignedTransaction)
    (hv : psbt.getVersion ≥ 2)
    (i1 i2 : PSBTInput) (rest : List PSBTInput)
    (hins : psbt.inputs = i1 :: i2 :: rest)
    (h1 : i1.timeLocktime.isSome = true ∧ i1.heightLocktime = none)
    (h2 : i2.timeLocktime = none ∧ i2.heightLocktime.isSome = true) :
    psbt.computeTimeLock = none := by
  unfold PartiallySignedTransaction.computeTimeLock
  simp only [hv, ↓reduceIte, hins, computeTimeLockLoop, h1.1, h1.2, h2.1, h2.2,
    Option.isNone_none, Option.isSome_none, Option.isNone_some, Bool.and_true, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

theorem getUniqueID_length {psbt : PartiallySignedTransaction} {h : List UInt8}
    (hid : psbt.getUniqueID = some h) : h.length = 32 := by
  unfold PartiallySignedTransaction.getUniqueID at hid
  cases htx : psbt.getUnsignedTx with
  | none => simp [htx] at hid
  | some tx =>
    simp only [htx, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hid
    subst hid
    exact Sha256.hash256_length _

theorem optMerge_idem {α : Type} (a : Option α) : optMerge a a = a := by
  cases a <;> rfl

theorem listMerge_idem {α : Type} (a : List α) : listMerge a a = a := by
  unfold listMerge
  cases a <;> rfl

theorem hash32Merge_idem (a : List UInt8) : hash32Merge a a = a := by
  unfold hash32Merge
  split <;> rfl

theorem txOutMerge_idem (a : TxOut) : txOutMerge a a = a := by
  unfold txOutMerge
  split <;> rfl

theorem mergeTxModifiable_idem (a : Option UInt8) : mergeTxModifiable a a = a := by
  cases a with
  | none => rfl
  | some x =>
    simp only [mergeTxModifiable, Option.getD_some, Option.some.injEq]
    apply UInt8.toNat_inj.mp
    have hx := x.toNat_lt
    simp only [UInt8.toNat_or, UInt8.toNat_and]
    change (((x.toNat &&& x.toNat) &&& 0xfb) ||| ((x.toNat ||| x.toNat) &&& 0x04)) = x.toNat
    have h1 : x.toNat &&& x.toNat = x.toNat := Nat.and_self x.toNat
    have h2 : x.toNat ||| x.toNat = x.toNat := Nat.or_self x.toNat
    rw [h1, h2]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    by_cases hi : i < 8
    · have : (251 : Nat).testBit i = !(4 : Nat).testBit i := by
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
      rw [this]
      cases x.toNat.testBit i <;> cases (4 : Nat).testBit i <;> rfl
    · have hx0 : x.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
        have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      simp [hx0]

theorem mergeTxModifiable_comm (a b : Option UInt8) :
    mergeTxModifiable a b = mergeTxModifiable b a := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y =>
      simp only [mergeTxModifiable, Option.getD_none, Option.getD_some, Option.some.injEq]
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_or, UInt8.toNat_and]
      rw [Nat.and_comm (0 : UInt8).toNat y.toNat, Nat.or_comm (0 : UInt8).toNat y.toNat]
  | some x =>
    cases b with
    | none =>
      simp only [mergeTxModifiable, Option.getD_none, Option.getD_some, Option.some.injEq]
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_or, UInt8.toNat_and]
      rw [Nat.and_comm x.toNat (0 : UInt8).toNat, Nat.or_comm x.toNat (0 : UInt8).toNat]
    | some y =>
      simp only [mergeTxModifiable, Option.getD_some, Option.some.injEq]
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_or, UInt8.toNat_and]
      rw [Nat.and_comm x.toNat y.toNat, Nat.or_comm x.toNat y.toNat]

theorem psbtInput_merge_idem (a : PSBTInput) (hs : a.MapsSorted) : a.merge a = a := by
  rcases hs with ⟨h1, h2, h3, h4, h5, h6⟩
  cases a
  simp only [PSBTInput.merge, optMerge_idem, txOutMerge_idem, listMerge_idem, hash32Merge_idem,
    kvMerge_idem h1, kvMerge_idem h2, kvMerge_idem h3, kvMerge_idem h4, kvMerge_idem h5,
    kvMerge_idem h6]

theorem psbtOutput_merge_idem (a : PSBTOutput) (hs : a.MapsSorted) : a.merge a = a := by
  rcases hs with ⟨h1, h2⟩
  cases a
  simp only [PSBTOutput.merge, listMerge_idem, hash32Merge_idem,
    kvMerge_idem h1, kvMerge_idem h2]

theorem mergeInputs_idem (xs : List PSBTInput) (hs : ∀ x ∈ xs, x.MapsSorted) :
    mergeInputs xs xs = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [mergeInputs]
    rw [psbtInput_merge_idem x (hs x (List.mem_cons_self ..)),
        ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))]

theorem mergeOutputs_idem (xs : List PSBTOutput) (hs : ∀ x ∈ xs, x.MapsSorted) :
    mergeOutputs xs xs = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [mergeOutputs]
    rw [psbtOutput_merge_idem x (hs x (List.mem_cons_self ..)),
        ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))]

theorem psbt_merge_idem (a : PartiallySignedTransaction) (hs : a.MapsSorted)
    (hid : a.getUniqueID.isSome = true) :
    a.merge a = some a := by
  rcases hs with ⟨hp, hu, hins, houts⟩
  unfold PartiallySignedTransaction.merge
  cases h : a.getUniqueID with
  | none => simp [h] at hid
  | some idA =>
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.or_self, Option.some.injEq]
    cases a with
    | mk version txVersion fallbackLocktime txModifiable inputs outputs proprietary unknown =>
      simp only [optMerge_idem, mergeTxModifiable_idem,
        mergeInputs_idem inputs hins, mergeOutputs_idem outputs houts,
        kvMerge_idem hp, kvMerge_idem hu]

theorem psbt_merge_version_mismatch (a b : PartiallySignedTransaction)
    (hne : a.getVersion ≠ b.getVersion) : a.merge b = none := by
  unfold PartiallySignedTransaction.merge
  cases a.getUniqueID with
  | none => rfl
  | some idA =>
    cases b.getUniqueID with
    | none => rfl
    | some idB =>
      have hb : (a.getVersion != b.getVersion) = true := bne_iff_ne.mpr hne
      simp only [hb, ↓reduceIte]
      split <;> rfl

theorem psbt_merge_txid_mismatch (a b : PartiallySignedTransaction)
    (hne : a.getUniqueID ≠ b.getUniqueID) : a.merge b = none := by
  unfold PartiallySignedTransaction.merge
  cases ha : a.getUniqueID with
  | none => rfl
  | some idA =>
    cases hb : b.getUniqueID with
    | none => rfl
    | some idB =>
      have hne' : idA ≠ idB := fun h => hne (by rw [ha, hb, h])
      have hbn : (idA != idB) = true := bne_iff_ne.mpr hne'
      simp [hbn]

theorem psbt_merge_conflict_symm (a b : PartiallySignedTransaction) :
    (a.merge b).isSome = (b.merge a).isSome := by
  unfold PartiallySignedTransaction.merge
  cases ha : a.getUniqueID with
  | none =>
    cases hb : b.getUniqueID <;> rfl
  | some idA =>
    cases hb : b.getUniqueID with
    | none => rfl
    | some idB =>
      by_cases hid : idA = idB
      · subst hid
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hv : a.getVersion = b.getVersion
        · rw [hv]
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hi : a.inputs.length = b.inputs.length
          · rw [hi]
            simp only [bne_self_eq_false, Bool.false_or]
            by_cases ho : a.outputs.length = b.outputs.length
            · rw [ho]; simp
            · have h1 : (a.outputs.length != b.outputs.length) = true := bne_iff_ne.mpr ho
              have h2 : (b.outputs.length != a.outputs.length) = true := bne_iff_ne.mpr (Ne.symm ho)
              simp [h1, h2]
          · have h1 : (a.inputs.length != b.inputs.length) = true := bne_iff_ne.mpr hi
            have h2 : (b.inputs.length != a.inputs.length) = true := bne_iff_ne.mpr (Ne.symm hi)
            simp [h1, h2]
        · have h1 : (a.getVersion != b.getVersion) = true := bne_iff_ne.mpr hv
          have h2 : (b.getVersion != a.getVersion) = true := bne_iff_ne.mpr (Ne.symm hv)
          simp [h1, h2]
      · have h1 : (idA != idB) = true := bne_iff_ne.mpr hid
        have h2 : (idB != idA) = true := bne_iff_ne.mpr (Ne.symm hid)
        simp [h1, h2]

theorem psbtInput_merge_preserves_existing (a b : PSBTInput) (hs : a.MapsSorted) :
    (∀ u, a.nonWitnessUtxo = some u → (a.merge b).nonWitnessUtxo = some u) ∧
    (txOutIsNull a.witnessUtxo = false → (a.merge b).witnessUtxo = a.witnessUtxo) ∧
    (a.redeemScript.isEmpty = false → (a.merge b).redeemScript = a.redeemScript) ∧
    (a.witnessScript.isEmpty = false → (a.merge b).witnessScript = a.witnessScript) ∧
    (a.finalScriptSig.isEmpty = false → (a.merge b).finalScriptSig = a.finalScriptSig) ∧
    (a.finalScriptWitness.isEmpty = false → (a.merge b).finalScriptWitness = a.finalScriptWitness) ∧
    (∀ s, a.sighashType = some s → (a.merge b).sighashType = some s) ∧
    (∀ k v, kvLookup a.unknown k = some v → kvLookup (a.merge b).unknown k = some v) ∧
    (∀ k v, kvLookup a.proprietary k = some v → kvLookup (a.merge b).proprietary k = some v) := by
  rcases hs with ⟨_, _, _, _, hprop, hunk⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; simp [PSBTInput.merge, optMerge, hu]
  · intro h; simp [PSBTInput.merge, txOutMerge, h]
  · intro h; simp [PSBTInput.merge, listMerge, h]
  · intro h; simp [PSBTInput.merge, listMerge, h]
  · intro h; simp [PSBTInput.merge, listMerge, h]
  · intro h; simp [PSBTInput.merge, listMerge, h]
  · intro s hs'; simp [PSBTInput.merge, optMerge, hs']
  · intro k v hv; exact kvMerge_preserves hunk hv
  · intro k v hv; exact kvMerge_preserves hprop hv

theorem psbtOutput_merge_preserves_existing (a b : PSBTOutput) (hs : a.MapsSorted) :
    (a.redeemScript.isEmpty = false → (a.merge b).redeemScript = a.redeemScript) ∧
    (a.witnessScript.isEmpty = false → (a.merge b).witnessScript = a.witnessScript) ∧
    (∀ k v, kvLookup a.unknown k = some v → kvLookup (a.merge b).unknown k = some v) ∧
    (∀ k v, kvLookup a.proprietary k = some v → kvLookup (a.merge b).proprietary k = some v) := by
  rcases hs with ⟨hprop, hunk⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [PSBTOutput.merge, listMerge, h]
  · intro h; simp [PSBTOutput.merge, listMerge, h]
  · intro k v hv; exact kvMerge_preserves hunk hv
  · intro k v hv; exact kvMerge_preserves hprop hv

theorem optMerge_comm {α : Type} {a b : Option α} (h : OptNoConflict a b) :
    optMerge a b = optMerge b a := by
  cases a with
  | none => cases b <;> rfl
  | some x =>
    cases b with
    | none => rfl
    | some y => exact congrArg some (h x y rfl rfl)

theorem listMerge_comm {α : Type} {a b : List α} (h : ListNoConflict a b) :
    listMerge a b = listMerge b a := by
  unfold listMerge
  cases ha : a.isEmpty with
  | true =>
    cases hb : b.isEmpty with
    | true =>
      have ha' : a = [] := List.isEmpty_iff.mp ha
      have hb' : b = [] := List.isEmpty_iff.mp hb
      simp [ha', hb']
    | false => simp
  | false =>
    cases hb : b.isEmpty with
    | true => simp
    | false => exact h ha hb

theorem hash32Merge_comm {a b : List UInt8}
    (hz : isAllZeros a = true → isAllZeros b = true → a = b)
    (h : Hash32NoConflict a b) : hash32Merge a b = hash32Merge b a := by
  unfold hash32Merge
  cases ha : isAllZeros a with
  | true =>
    cases hb : isAllZeros b with
    | true => simp [(hz ha hb).symm]
    | false => simp
  | false =>
    cases hb : isAllZeros b with
    | true => simp
    | false => exact h ha hb

theorem txOutMerge_comm {a b : TxOut}
    (hn : txOutIsNull a = true → txOutIsNull b = true → a = b)
    (h : TxOutNoConflict a b) : txOutMerge a b = txOutMerge b a := by
  unfold txOutMerge
  cases ha : txOutIsNull a with
  | true =>
    cases hb : txOutIsNull b with
    | true => simp [(hn ha hb).symm]
    | false => simp
  | false =>
    cases hb : txOutIsNull b with
    | true => simp
    | false => exact h ha hb

theorem psbtInput_merge_comm_nonconflicting {a b : PSBTInput}
    (ha : a.MapsSorted) (hb : b.MapsSorted) (hnc : a.NonConflicting b) :
    a.merge b = b.merge a := by
  rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩
  rcases hb with ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩
  rcases hnc with ⟨hv, hpt, hpo, hnwu, hwn, hwu, hrs, hws, hfs, hfw, hsh,
    hr160, hs256, hh160, hh256, hseq, htl, hhl, htks, htik0, htik, htmr0, htmr, hpr, hunk⟩
  unfold PSBTInput.merge
  rw [hv, hpt, hpo, optMerge_comm hnwu, txOutMerge_comm hwn hwu,
      listMerge_comm hrs, listMerge_comm hws, listMerge_comm hfs, listMerge_comm hfw,
      optMerge_comm hsh, kvMerge_comm ha1 hb1 hr160, kvMerge_comm ha2 hb2 hs256,
      kvMerge_comm ha3 hb3 hh160, kvMerge_comm ha4 hb4 hh256,
      optMerge_comm hseq, optMerge_comm htl, optMerge_comm hhl,
      listMerge_comm htks, hash32Merge_comm htik0 htik, hash32Merge_comm htmr0 htmr,
      kvMerge_comm ha5 hb5 hpr, kvMerge_comm ha6 hb6 hunk]

theorem psbtOutput_merge_comm_nonconflicting {a b : PSBTOutput}
    (ha : a.MapsSorted) (hb : b.MapsSorted) (hnc : a.NonConflicting b) :
    a.merge b = b.merge a := by
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  rcases hnc with ⟨hv, hamt, hscr, hrs, hws, htik0, htik, hpr, hunk⟩
  unfold PSBTOutput.merge
  rw [hv, hamt, hscr, listMerge_comm hrs, listMerge_comm hws,
      hash32Merge_comm htik0 htik, kvMerge_comm ha1 hb1 hpr, kvMerge_comm ha2 hb2 hunk]

theorem combinePSBTs_nil : combinePSBTs [] = none := rfl

theorem combinePSBTs_singleton (p : PartiallySignedTransaction) :
    combinePSBTs [p] = some p := rfl

theorem combinePSBTs_pair (a b : PartiallySignedTransaction) :
    combinePSBTs [a, b] = a.merge b := by
  simp only [combinePSBTs, combinePSBTsLoop]
  cases a.merge b <;> rfl

theorem mergeInputs_length (a b : List PSBTInput) (h : a.length = b.length) :
    (mergeInputs a b).length = a.length := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [mergeInputs, List.length_cons]
      rw [ih ys (by simpa using h)]

theorem mergeOutputs_length (a b : List PSBTOutput) (h : a.length = b.length) :
    (mergeOutputs a b).length = a.length := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [mergeOutputs, List.length_cons]
      rw [ih ys (by simpa using h)]

theorem psbt_merge_preserves_shape {a b c : PartiallySignedTransaction}
    (hm : a.merge b = some c) :
    c.getVersion = a.getVersion ∧
    c.inputs.length = a.inputs.length ∧
    c.outputs.length = a.outputs.length := by
  unfold PartiallySignedTransaction.merge at hm
  cases ha : a.getUniqueID with
  | none => simp [ha] at hm
  | some idA =>
    cases hb : b.getUniqueID with
    | none => simp [ha, hb] at hm
    | some idB =>
      simp only [ha, hb] at hm
      split at hm
      · cases hm
      · split at hm
        · cases hm
        · split at hm
          · cases hm
          · next _ _ hlen =>
            injection hm with hc
            subst hc
            have h1 : a.inputs.length = b.inputs.length := by
              cases h : (a.inputs.length == b.inputs.length)
              · exfalso
                have : (a.inputs.length != b.inputs.length) = true := by simp [bne, h]
                simp [this] at hlen
              · exact beq_iff_eq.mp h
            have h2 : a.outputs.length = b.outputs.length := by
              cases h : (a.outputs.length == b.outputs.length)
              · exfalso
                have : (a.outputs.length != b.outputs.length) = true := by simp [bne, h]
                simp [this] at hlen
              · exact beq_iff_eq.mp h
            exact ⟨rfl, mergeInputs_length _ _ h1, mergeOutputs_length _ _ h2⟩

theorem getUniqueID_eq_hash256_v0 (psbt : PartiallySignedTransaction) (hv : psbt.getVersion < 2) :
    psbt.getUniqueID =
      some (Sha256.hash256 (ConsensusSer.serializeTransaction
        { version := psbt.txVersion
          vin := psbt.inputs.map fun inp =>
            { prevout := { hash := inp.prevTxid, n := inp.prevOut }
              scriptSig := []
              nSequence := inp.sequence.getD SEQUENCE_FINAL
              witness := [] }
          vout := psbt.outputs.map fun out =>
            { nValue := out.amount, scriptPubKey := out.script }
          lockTime := psbt.fallbackLocktime.getD 0 } false)) := by
  have hnotge : ¬ (psbt.getVersion ≥ 2) := by
    intro hge
    have h1 := UInt32.lt_iff_toNat_lt.mp hv
    have h2 := UInt32.le_iff_toNat_le.mp hge
    omega
  unfold PartiallySignedTransaction.getUniqueID PartiallySignedTransaction.getUnsignedTx txidOf
  rw [computeTimeLock_v0 psbt hv]
  simp [hnotge]

theorem getUniqueID_eq_hash256_v2 (psbt : PartiallySignedTransaction) (hv : psbt.getVersion ≥ 2) :
    psbt.getUniqueID =
      psbt.getUnsignedTx.map (fun tx =>
        Sha256.hash256 (ConsensusSer.serializeTransaction
          { tx with vin := tx.vin.map (fun inp => { inp with nSequence := 0 }) } false)) := by
  unfold PartiallySignedTransaction.getUniqueID txidOf
  cases psbt.getUnsignedTx with
  | none => rfl
  | some tx => simp [hv]

theorem getUniqueID_isSome_iff (psbt : PartiallySignedTransaction) :
    psbt.getUniqueID.isSome = psbt.computeTimeLock.isSome := by
  unfold PartiallySignedTransaction.getUniqueID PartiallySignedTransaction.getUnsignedTx
  cases psbt.computeTimeLock <;> rfl

private theorem getUniqueID_v0_isSome (psbt : PartiallySignedTransaction) (hv : psbt.getVersion < 2) :
    psbt.getUniqueID.isSome = true := by
  rw [getUniqueID_isSome_iff, computeTimeLock_v0 psbt hv]
  rfl

private theorem getUniqueID_eq_of_same_unsignedTx (a b : PartiallySignedTransaction)
    (hv : a.getVersion = b.getVersion) (htx : a.getUnsignedTx = b.getUnsignedTx) :
    a.getUniqueID = b.getUniqueID := by
  unfold PartiallySignedTransaction.getUniqueID
  rw [htx, hv]

private theorem computeTimeLockLoop_eq_of_locktimes :
    ∀ (xs ys : List PSBTInput) (tl hl : Option UInt32),
      xs.map (fun i => (i.timeLocktime, i.heightLocktime)) =
      ys.map (fun i => (i.timeLocktime, i.heightLocktime)) →
      computeTimeLockLoop xs tl hl = computeTimeLockLoop ys tl hl
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, tl, hl, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨ht, hh⟩, hrest⟩
    simp only [computeTimeLockLoop, ht, hh]
    split
    · rfl
    · exact computeTimeLockLoop_eq_of_locktimes xs ys _ _ hrest

theorem getUniqueID_invariant_under_metadata (a b : PartiallySignedTransaction)
    (hver : a.version = b.version)
    (htxver : a.txVersion = b.txVersion)
    (hfb : a.fallbackLocktime = b.fallbackLocktime)
    (hins : a.inputs.map (fun i => (i.prevTxid, i.prevOut, i.sequence, i.timeLocktime, i.heightLocktime)) =
            b.inputs.map (fun i => (i.prevTxid, i.prevOut, i.sequence, i.timeLocktime, i.heightLocktime)))
    (houts : a.outputs.map (fun o => (o.amount, o.script)) =
             b.outputs.map (fun o => (o.amount, o.script))) :
    a.getUnsignedTx = b.getUnsignedTx ∧ a.getUniqueID = b.getUniqueID := by
  have hlt_map : a.inputs.map (fun i => (i.timeLocktime, i.heightLocktime)) =
      b.inputs.map (fun i => (i.timeLocktime, i.heightLocktime)) := by
    have h1 := congrArg (List.map (fun t => (t.2.2.2.1, t.2.2.2.2))) hins
    simpa [List.map_map, Function.comp_def] using h1
  have htl : a.computeTimeLock = b.computeTimeLock := by
    unfold PartiallySignedTransaction.computeTimeLock PartiallySignedTransaction.getVersion
    rw [hver, hfb, computeTimeLockLoop_eq_of_locktimes a.inputs b.inputs (some 0) (some 0) hlt_map]
  have hvin :
      a.inputs.map (fun inp =>
        ({ prevout := { hash := inp.prevTxid, n := inp.prevOut }
           scriptSig := []
           nSequence := inp.sequence.getD SEQUENCE_FINAL
           witness := [] } : TxIn)) =
      b.inputs.map (fun inp =>
        ({ prevout := { hash := inp.prevTxid, n := inp.prevOut }
           scriptSig := []
           nSequence := inp.sequence.getD SEQUENCE_FINAL
           witness := [] } : TxIn)) := by
    have h1 := congrArg (List.map (fun t =>
      ({ prevout := { hash := t.1, n := t.2.1 }
         scriptSig := []
         nSequence := t.2.2.1.getD SEQUENCE_FINAL
         witness := [] } : TxIn))) hins
    simpa [List.map_map, Function.comp_def] using h1
  have hvout :
      a.outputs.map (fun out => ({ nValue := out.amount, scriptPubKey := out.script } : TxOut)) =
      b.outputs.map (fun out => ({ nValue := out.amount, scriptPubKey := out.script } : TxOut)) := by
    have h1 := congrArg (List.map (fun t => ({ nValue := t.1, scriptPubKey := t.2 } : TxOut))) houts
    simpa [List.map_map, Function.comp_def] using h1
  have htx : a.getUnsignedTx = b.getUnsignedTx := by
    unfold PartiallySignedTransaction.getUnsignedTx
    rw [htl, htxver, hvin, hvout]
  exact ⟨htx, getUniqueID_eq_of_same_unsignedTx a b hver htx⟩

theorem getUniqueID_v2_invariant_under_sequence (a b : PartiallySignedTransaction)
    (hv : a.getVersion ≥ 2)
    (hver : a.version = b.version)
    (htxver : a.txVersion = b.txVersion)
    (hfb : a.fallbackLocktime = b.fallbackLocktime)
    (hins : a.inputs.map (fun i => (i.prevTxid, i.prevOut, i.timeLocktime, i.heightLocktime)) =
            b.inputs.map (fun i => (i.prevTxid, i.prevOut, i.timeLocktime, i.heightLocktime)))
    (houts : a.outputs.map (fun o => (o.amount, o.script)) =
             b.outputs.map (fun o => (o.amount, o.script))) :
    a.getUniqueID = b.getUniqueID := by
  have hlt_map : a.inputs.map (fun i => (i.timeLocktime, i.heightLocktime)) =
      b.inputs.map (fun i => (i.timeLocktime, i.heightLocktime)) := by
    have h1 := congrArg (List.map (fun t => (t.2.2.1, t.2.2.2))) hins
    simpa [List.map_map, Function.comp_def] using h1
  have htl : a.computeTimeLock = b.computeTimeLock := by
    unfold PartiallySignedTransaction.computeTimeLock PartiallySignedTransaction.getVersion
    rw [hver, hfb, computeTimeLockLoop_eq_of_locktimes a.inputs b.inputs (some 0) (some 0) hlt_map]
  have hvin0 :
      (a.inputs.map (fun inp =>
        ({ prevout := { hash := inp.prevTxid, n := inp.prevOut }
           scriptSig := []
           nSequence := inp.sequence.getD SEQUENCE_FINAL
           witness := [] } : TxIn))).map (fun inp => { inp with nSequence := 0 }) =
      (b.inputs.map (fun inp =>
        ({ prevout := { hash := inp.prevTxid, n := inp.prevOut }
           scriptSig := []
           nSequence := inp.sequence.getD SEQUENCE_FINAL
           witness := [] } : TxIn))).map (fun inp => { inp with nSequence := 0 }) := by
    simp only [List.map_map, Function.comp_def]
    have h1 := congrArg (List.map (fun t =>
      ({ prevout := { hash := t.1, n := t.2.1 }
         scriptSig := []
         nSequence := 0
         witness := [] } : TxIn))) hins
    simpa [List.map_map, Function.comp_def] using h1
  have hvout :
      a.outputs.map (fun out => ({ nValue := out.amount, scriptPubKey := out.script } : TxOut)) =
      b.outputs.map (fun out => ({ nValue := out.amount, scriptPubKey := out.script } : TxOut)) := by
    have h1 := congrArg (List.map (fun t => ({ nValue := t.1, scriptPubKey := t.2 } : TxOut))) houts
    simpa [List.map_map, Function.comp_def] using h1
  have hvb : b.getVersion ≥ 2 := by
    unfold PartiallySignedTransaction.getVersion at hv ⊢
    rw [← hver]; exact hv
  rw [getUniqueID_eq_hash256_v2 a hv, getUniqueID_eq_hash256_v2 b hvb]
  unfold PartiallySignedTransaction.getUnsignedTx
  rw [htl]
  cases b.computeTimeLock with
  | none => rfl
  | some lt =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, htxver, hvin0, hvout]

private theorem psbtInput_merge_sorted {a b : PSBTInput} (ha : a.MapsSorted) :
    (a.merge b).MapsSorted := by
  rcases ha with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨kvMerge_sorted h1 _, kvMerge_sorted h2 _, kvMerge_sorted h3 _,
    kvMerge_sorted h4 _, kvMerge_sorted h5 _, kvMerge_sorted h6 _⟩

private theorem psbtOutput_merge_sorted {a b : PSBTOutput} (ha : a.MapsSorted) :
    (a.merge b).MapsSorted := by
  rcases ha with ⟨h1, h2⟩
  exact ⟨kvMerge_sorted h1 _, kvMerge_sorted h2 _⟩

private theorem mergeInputs_sorted {xs ys : List PSBTInput}
    (hx : ∀ x ∈ xs, x.MapsSorted) :
    ∀ z ∈ mergeInputs xs ys, z.MapsSorted := by
  induction xs generalizing ys with
  | nil => intro z hz; cases hz
  | cons a rest ih =>
    cases ys with
    | nil => exact hx
    | cons b bs =>
      intro z hz
      simp only [mergeInputs, List.mem_cons] at hz
      rcases hz with rfl | hmem
      · exact psbtInput_merge_sorted (hx a (List.mem_cons_self ..))
      · exact ih (fun x h => hx x (List.mem_cons_of_mem _ h)) z hmem

private theorem mergeOutputs_sorted {xs ys : List PSBTOutput}
    (hx : ∀ x ∈ xs, x.MapsSorted) :
    ∀ z ∈ mergeOutputs xs ys, z.MapsSorted := by
  induction xs generalizing ys with
  | nil => intro z hz; cases hz
  | cons a rest ih =>
    cases ys with
    | nil => exact hx
    | cons b bs =>
      intro z hz
      simp only [mergeOutputs, List.mem_cons] at hz
      rcases hz with rfl | hmem
      · exact psbtOutput_merge_sorted (hx a (List.mem_cons_self ..))
      · exact ih (fun x h => hx x (List.mem_cons_of_mem _ h)) z hmem

theorem psbt_merge_preserves_mapsSorted {a b c : PartiallySignedTransaction}
    (ha : a.MapsSorted) (hm : a.merge b = some c) :
    c.MapsSorted := by
  rcases ha with ⟨hp, hu, hins, houts⟩
  unfold PartiallySignedTransaction.merge at hm
  cases haid : a.getUniqueID with
  | none => simp [haid] at hm
  | some idA =>
    cases hbid : b.getUniqueID with
    | none => simp [haid, hbid] at hm
    | some idB =>
      simp only [haid, hbid] at hm
      split at hm
      · cases hm
      · split at hm
        · cases hm
        · split at hm
          · cases hm
          · injection hm with hc
            subst hc
            exact ⟨kvMerge_sorted hp _, kvMerge_sorted hu _,
              mergeInputs_sorted hins, mergeOutputs_sorted houts⟩

private theorem psbt_merge_preserves_txVersion {a b c : PartiallySignedTransaction}
    (hm : a.merge b = some c) :
    c.txVersion = a.txVersion := by
  unfold PartiallySignedTransaction.merge at hm
  cases haid : a.getUniqueID with
  | none => simp [haid] at hm
  | some idA =>
    cases hbid : b.getUniqueID with
    | none => simp [haid, hbid] at hm
    | some idB =>
      simp only [haid, hbid] at hm
      split at hm
      · cases hm
      · split at hm
        · cases hm
        · split at hm
          · cases hm
          · injection hm with hc
            subst hc
            rfl

theorem psbt_merge_compatible {a b c : PartiallySignedTransaction}
    (hm : a.merge b = some c) :
    ∃ uid,
      a.getUniqueID = some uid ∧
      b.getUniqueID = some uid ∧
      a.getVersion = b.getVersion ∧
      a.inputs.length = b.inputs.length ∧
      a.outputs.length = b.outputs.length := by
  unfold PartiallySignedTransaction.merge at hm
  cases haid : a.getUniqueID with
  | none => simp [haid] at hm
  | some idA =>
    cases hbid : b.getUniqueID with
    | none => simp [haid, hbid] at hm
    | some idB =>
      simp only [haid, hbid] at hm
      split at hm
      · cases hm
      · rename_i hid_eq
        have hid : idA = idB := by
          cases h : (idA == idB)
          · exfalso; apply hid_eq; simp [bne, h]
          · exact beq_iff_eq.mp h
        subst hid
        split at hm
        · cases hm
        · rename_i hv_eq
          have hv : a.getVersion = b.getVersion := by
            cases h : (a.getVersion == b.getVersion)
            · exfalso; apply hv_eq; simp [bne, h]
            · exact beq_iff_eq.mp h
          split at hm
          · cases hm
          · rename_i hlen_eq
            have hi : a.inputs.length = b.inputs.length := by
              cases h : (a.inputs.length == b.inputs.length)
              · exfalso
                have : (a.inputs.length != b.inputs.length) = true := by simp [bne, h]
                simp [this] at hlen_eq
              · exact beq_iff_eq.mp h
            have ho : a.outputs.length = b.outputs.length := by
              cases h : (a.outputs.length == b.outputs.length)
              · exfalso
                have : (a.outputs.length != b.outputs.length) = true := by simp [bne, h]
                simp [this] at hlen_eq
              · exact beq_iff_eq.mp h
            exact ⟨idA, rfl, rfl, hv, hi, ho⟩

private theorem mergeInputs_preserves_tx_fields (xs ys : List PSBTInput)
    (hseq : ∀ i ∈ xs, i.sequence.isSome = true) :
    (mergeInputs xs ys).map (fun i => (i.prevTxid, i.prevOut, i.sequence)) =
      xs.map (fun i => (i.prevTxid, i.prevOut, i.sequence)) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a rest ih =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      have ha : a.sequence.isSome = true := hseq a (List.mem_cons_self ..)
      cases hs : a.sequence with
      | none => simp [hs] at ha
      | some sv =>
        simp only [mergeInputs, List.map_cons, PSBTInput.merge, optMerge, hs, List.cons.injEq, true_and]
        exact ih bs (fun i hi => hseq i (List.mem_cons_of_mem _ hi))

private theorem mergeInputs_preserves_seq_isSome (xs ys : List PSBTInput)
    (hseq : ∀ i ∈ xs, i.sequence.isSome = true) :
    ∀ i ∈ mergeInputs xs ys, i.sequence.isSome = true := by
  induction xs generalizing ys with
  | nil => intro i hi; cases hi
  | cons a rest ih =>
    cases ys with
    | nil => exact hseq
    | cons b bs =>
      intro i hi
      simp only [mergeInputs, List.mem_cons] at hi
      rcases hi with rfl | hmem
      · have ha : a.sequence.isSome = true := hseq a (List.mem_cons_self ..)
        cases hs : a.sequence with
        | none => simp [hs] at ha
        | some sv => simp [PSBTInput.merge, optMerge, hs]
      · exact ih bs (fun x hx => hseq x (List.mem_cons_of_mem _ hx)) i hmem

private theorem mergeOutputs_preserves_tx_fields (xs ys : List PSBTOutput) :
    (mergeOutputs xs ys).map (fun o => (o.amount, o.script)) =
      xs.map (fun o => (o.amount, o.script)) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a rest ih =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      simp only [mergeOutputs, List.map_cons, PSBTOutput.merge, List.cons.injEq, true_and]
      exact ih bs

theorem psbt_merge_preserves_unsignedTx_and_uniqueID_v0
    {a b c : PartiallySignedTransaction}
    (hv : a.getVersion < 2)
    (hfb : a.fallbackLocktime.isSome = true)
    (hseq : ∀ i ∈ a.inputs, i.sequence.isSome = true)
    (hm : a.merge b = some c) :
    c.getUnsignedTx = a.getUnsignedTx ∧
    c.getUniqueID = a.getUniqueID ∧
    c.fallbackLocktime.isSome = true ∧
    (∀ i ∈ c.inputs, i.sequence.isSome = true) := by
  unfold PartiallySignedTransaction.merge at hm
  cases haid : a.getUniqueID with
  | none => simp [haid] at hm
  | some idA =>
    cases hbid : b.getUniqueID with
    | none => simp [haid, hbid] at hm
    | some idB =>
      simp only [haid, hbid] at hm
      split at hm
      · cases hm
      · split at hm
        · cases hm
        · split at hm
          · cases hm
          · injection hm with hc
            subst hc
            have hfb_eq : optMerge a.fallbackLocktime b.fallbackLocktime = a.fallbackLocktime := by
              cases hfl : a.fallbackLocktime with
              | none => simp [hfl] at hfb
              | some lt => rfl
            let c0 : PartiallySignedTransaction :=
              { version := a.version
                txVersion := a.txVersion
                fallbackLocktime := optMerge a.fallbackLocktime b.fallbackLocktime
                txModifiable := mergeTxModifiable a.txModifiable b.txModifiable
                inputs := mergeInputs a.inputs b.inputs
                outputs := mergeOutputs a.outputs b.outputs
                proprietary := kvMerge a.proprietary b.proprietary
                unknown := kvMerge a.unknown b.unknown }
            have hvin :
                c0.inputs.map (fun inp =>
                  ({ prevout := { hash := inp.prevTxid, n := inp.prevOut }
                     scriptSig := []
                     nSequence := inp.sequence.getD SEQUENCE_FINAL
                     witness := [] } : TxIn)) =
                a.inputs.map (fun inp =>
                  ({ prevout := { hash := inp.prevTxid, n := inp.prevOut }
                     scriptSig := []
                     nSequence := inp.sequence.getD SEQUENCE_FINAL
                     witness := [] } : TxIn)) := by
              have h1 := congrArg (List.map (fun t =>
                ({ prevout := { hash := t.1, n := t.2.1 }
                   scriptSig := []
                   nSequence := t.2.2.getD SEQUENCE_FINAL
                   witness := [] } : TxIn))) (mergeInputs_preserves_tx_fields a.inputs b.inputs hseq)
              simpa [c0, List.map_map, Function.comp_def] using h1
            have hvout :
                c0.outputs.map (fun out =>
                  ({ nValue := out.amount, scriptPubKey := out.script } : TxOut)) =
                a.outputs.map (fun out =>
                  ({ nValue := out.amount, scriptPubKey := out.script } : TxOut)) := by
              have h1 := congrArg (List.map (fun t =>
                ({ nValue := t.1, scriptPubKey := t.2 } : TxOut))) (mergeOutputs_preserves_tx_fields a.outputs b.outputs)
              simpa [c0, List.map_map, Function.comp_def] using h1
            have htx : c0.getUnsignedTx = a.getUnsignedTx := by
              unfold PartiallySignedTransaction.getUnsignedTx
              have htl1 : c0.computeTimeLock = some (a.fallbackLocktime.getD 0) := by
                rw [computeTimeLock_v0 c0 hv]
                simp [c0, hfb_eq]
              have htl2 : a.computeTimeLock = some (a.fallbackLocktime.getD 0) :=
                computeTimeLock_v0 a hv
              rw [htl1, htl2, hvin, hvout]
            have huid : c0.getUniqueID = some idA := by
              rw [getUniqueID_eq_of_same_unsignedTx c0 a rfl htx, haid]
            refine ⟨htx, huid, ?_,
              mergeInputs_preserves_seq_isSome a.inputs b.inputs hseq⟩
            change (optMerge a.fallbackLocktime b.fallbackLocktime).isSome = true
            rw [hfb_eq]
            exact hfb

theorem combinePSBTsLoop_eq_foldlM (acc : PartiallySignedTransaction)
    (xs : List PartiallySignedTransaction) :
    combinePSBTsLoop acc xs = xs.foldlM PartiallySignedTransaction.merge acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    simp only [combinePSBTsLoop, List.foldlM_cons]
    cases hm : acc.merge p with
    | none => rfl
    | some acc' => exact ih acc'

theorem combinePSBTsLoop_append (acc : PartiallySignedTransaction)
    (xs ys : List PartiallySignedTransaction) :
    combinePSBTsLoop acc (xs ++ ys) =
      (combinePSBTsLoop acc xs).bind (fun mid => combinePSBTsLoop mid ys) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.cons_append, combinePSBTsLoop]
    cases hm : acc.merge p with
    | none => rfl
    | some acc' => exact ih acc'

theorem combinePSBTs_append (xs ys : List PartiallySignedTransaction) (hxs : xs ≠ []) :
    combinePSBTs (xs ++ ys) =
      (combinePSBTs xs).bind (fun mid => combinePSBTsLoop mid ys) := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons p rest =>
    simp only [List.cons_append, combinePSBTs]
    exact combinePSBTsLoop_append p rest ys

theorem combinePSBTsLoop_preserves_shape (acc : PartiallySignedTransaction)
    (xs : List PartiallySignedTransaction) (res : PartiallySignedTransaction)
    (h : combinePSBTsLoop acc xs = some res) :
    res.getVersion = acc.getVersion ∧
    res.txVersion = acc.txVersion ∧
    res.inputs.length = acc.inputs.length ∧
    res.outputs.length = acc.outputs.length := by
  induction xs generalizing acc with
  | nil =>
    simp only [combinePSBTsLoop, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl⟩
  | cons p rest ih =>
    simp only [combinePSBTsLoop] at h
    cases hm : acc.merge p with
    | none => rw [hm] at h; cases h
    | some acc' =>
      rw [hm] at h
      have hsh := psbt_merge_preserves_shape hm
      have htxv := psbt_merge_preserves_txVersion hm
      have hrec := ih acc' h
      exact ⟨hrec.1.trans hsh.1, hrec.2.1.trans htxv,
        hrec.2.2.1.trans hsh.2.1, hrec.2.2.2.trans hsh.2.2⟩

theorem combinePSBTs_preserves_shape (p : PartiallySignedTransaction)
    (rest : List PartiallySignedTransaction) (res : PartiallySignedTransaction)
    (h : combinePSBTs (p :: rest) = some res) :
    res.getVersion = p.getVersion ∧
    res.txVersion = p.txVersion ∧
    res.inputs.length = p.inputs.length ∧
    res.outputs.length = p.outputs.length :=
  combinePSBTsLoop_preserves_shape p rest res h

theorem combinePSBTsLoop_preserves_mapsSorted (acc : PartiallySignedTransaction)
    (xs : List PartiallySignedTransaction) (res : PartiallySignedTransaction)
    (hs : acc.MapsSorted) (h : combinePSBTsLoop acc xs = some res) :
    res.MapsSorted := by
  induction xs generalizing acc with
  | nil =>
    simp only [combinePSBTsLoop, Option.some.injEq] at h
    subst h
    exact hs
  | cons p rest ih =>
    simp only [combinePSBTsLoop] at h
    cases hm : acc.merge p with
    | none => rw [hm] at h; cases h
    | some acc' =>
      rw [hm] at h
      exact ih acc' (psbt_merge_preserves_mapsSorted hs hm) h

theorem combinePSBTs_preserves_mapsSorted (p : PartiallySignedTransaction)
    (rest : List PartiallySignedTransaction) (res : PartiallySignedTransaction)
    (hs : p.MapsSorted) (h : combinePSBTs (p :: rest) = some res) :
    res.MapsSorted :=
  combinePSBTsLoop_preserves_mapsSorted p rest res hs h

theorem combinePSBTsLoop_preserves_uniqueID_v0 (acc : PartiallySignedTransaction)
    (xs : List PartiallySignedTransaction) (res : PartiallySignedTransaction)
    (hv : acc.getVersion < 2)
    (hfb : acc.fallbackLocktime.isSome = true)
    (hseq : ∀ i ∈ acc.inputs, i.sequence.isSome = true)
    (h : combinePSBTsLoop acc xs = some res) :
    res.getUnsignedTx = acc.getUnsignedTx ∧ res.getUniqueID = acc.getUniqueID := by
  induction xs generalizing acc with
  | nil =>
    simp only [combinePSBTsLoop, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    simp only [combinePSBTsLoop] at h
    cases hm : acc.merge p with
    | none => rw [hm] at h; cases h
    | some acc' =>
      rw [hm] at h
      have hsh := psbt_merge_preserves_shape hm
      have hv' : acc'.getVersion < 2 := by rw [hsh.1]; exact hv
      have hm' := psbt_merge_preserves_unsignedTx_and_uniqueID_v0 hv hfb hseq hm
      have hrec := ih acc' hv' hm'.2.2.1 hm'.2.2.2 h
      exact ⟨hrec.1.trans hm'.1, hrec.2.trans hm'.2.1⟩

theorem combinePSBTs_preserves_uniqueID_v0 (p : PartiallySignedTransaction)
    (rest : List PartiallySignedTransaction) (res : PartiallySignedTransaction)
    (hv : p.getVersion < 2)
    (hfb : p.fallbackLocktime.isSome = true)
    (hseq : ∀ i ∈ p.inputs, i.sequence.isSome = true)
    (h : combinePSBTs (p :: rest) = some res) :
    res.getUnsignedTx = p.getUnsignedTx ∧ res.getUniqueID = p.getUniqueID :=
  combinePSBTsLoop_preserves_uniqueID_v0 p rest res hv hfb hseq h

theorem combinePSBTsLoop_mem_compatible (acc : PartiallySignedTransaction)
    (xs : List PartiallySignedTransaction) (res : PartiallySignedTransaction)
    (h : combinePSBTsLoop acc xs = some res) :
    ∀ q ∈ xs,
      q.getVersion = acc.getVersion ∧
      q.inputs.length = acc.inputs.length ∧
      q.outputs.length = acc.outputs.length ∧
      q.getUniqueID.isSome = true := by
  induction xs generalizing acc with
  | nil => intro q hq; cases hq
  | cons p rest ih =>
    simp only [combinePSBTsLoop] at h
    cases hm : acc.merge p with
    | none => rw [hm] at h; cases h
    | some acc' =>
      rw [hm] at h
      obtain ⟨uid, _, hpid, hpv, hpi, hpo⟩ := psbt_merge_compatible hm
      have hsh := psbt_merge_preserves_shape hm
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact ⟨hpv.symm, hpi.symm, hpo.symm, by simp [hpid]⟩
      · have hqrec := ih acc' h q hmem
        exact ⟨hqrec.1.trans hsh.1, hqrec.2.1.trans hsh.2.1,
          hqrec.2.2.1.trans hsh.2.2, hqrec.2.2.2⟩

theorem combinePSBTs_none_of_incompatible_mem (p : PartiallySignedTransaction)
    (rest : List PartiallySignedTransaction) (q : PartiallySignedTransaction)
    (hq : q ∈ rest)
    (hbad : q.getVersion ≠ p.getVersion ∨
            q.inputs.length ≠ p.inputs.length ∨
            q.outputs.length ≠ p.outputs.length ∨
            q.getUniqueID = none) :
    combinePSBTs (p :: rest) = none := by
  cases h : combinePSBTs (p :: rest) with
  | none => rfl
  | some res =>
    exfalso
    have hcomp := combinePSBTsLoop_mem_compatible p rest res h q hq
    rcases hbad with h1 | h2 | h3 | h4
    · exact h1 hcomp.1
    · exact h2 hcomp.2.1
    · exact h3 hcomp.2.2.1
    · simp [h4] at hcomp

theorem combinePSBTsLoop_mem_uniqueID_v0 (acc : PartiallySignedTransaction)
    (xs : List PartiallySignedTransaction) (res : PartiallySignedTransaction)
    (hv : acc.getVersion < 2)
    (hfb : acc.fallbackLocktime.isSome = true)
    (hseq : ∀ i ∈ acc.inputs, i.sequence.isSome = true)
    (h : combinePSBTsLoop acc xs = some res) :
    ∀ q ∈ xs, q.getUniqueID = acc.getUniqueID := by
  induction xs generalizing acc with
  | nil => intro q hq; cases hq
  | cons p rest ih =>
    simp only [combinePSBTsLoop] at h
    cases hm : acc.merge p with
    | none => rw [hm] at h; cases h
    | some acc' =>
      rw [hm] at h
      obtain ⟨uid, haid, hpid, _, _, _⟩ := psbt_merge_compatible hm
      have hsh := psbt_merge_preserves_shape hm
      have hv' : acc'.getVersion < 2 := by rw [hsh.1]; exact hv
      have hm' := psbt_merge_preserves_unsignedTx_and_uniqueID_v0 hv hfb hseq hm
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · rw [hpid, haid]
      · exact (ih acc' hv' hm'.2.2.1 hm'.2.2.2 h q hmem).trans hm'.2.1

theorem combinePSBTs_none_of_mismatched_uniqueID_v0 (p : PartiallySignedTransaction)
    (rest : List PartiallySignedTransaction) (q : PartiallySignedTransaction)
    (uid : List UInt8)
    (hv : p.getVersion < 2)
    (hfb : p.fallbackLocktime.isSome = true)
    (hseq : ∀ i ∈ p.inputs, i.sequence.isSome = true)
    (hpid : p.getUniqueID = some uid)
    (hq : q ∈ rest)
    (hmis : q.getUniqueID ≠ some uid) :
    combinePSBTs (p :: rest) = none := by
  cases h : combinePSBTs (p :: rest) with
  | none => rfl
  | some res =>
    exfalso
    have heq := combinePSBTsLoop_mem_uniqueID_v0 p rest res hv hfb hseq h q hq
    rw [hpid] at heq
    exact hmis heq

theorem combinePSBTs_none_of_head_mismatch (p q : PartiallySignedTransaction)
    (rest : List PartiallySignedTransaction)
    (hmis : q.getUniqueID ≠ p.getUniqueID) :
    combinePSBTs (p :: q :: rest) = none := by
  simp only [combinePSBTs, combinePSBTsLoop]
  have hm : p.merge q = none := by
    cases h : p.merge q with
    | none => rfl
    | some c =>
      exfalso
      obtain ⟨uid, hp, hq, _, _, _⟩ := psbt_merge_compatible h
      exact hmis (hq.trans hp.symm)
  rw [hm]

private theorem mergeInputs_preserves_prevouts (xs ys : List PSBTInput) :
    (mergeInputs xs ys).map (fun i => (i.prevTxid, i.prevOut)) =
      xs.map (fun i => (i.prevTxid, i.prevOut)) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a rest ih =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      simp only [mergeInputs, List.map_cons, PSBTInput.merge, List.cons.injEq, true_and]
      exact ih bs

def InputsLocktimeSubsumes : List PSBTInput → List PSBTInput → Prop
  | [], [] => True
  | ia :: as, ib :: bs =>
    (ia.timeLocktime = none → ib.timeLocktime = none) ∧
    (ia.heightLocktime = none → ib.heightLocktime = none) ∧
    InputsLocktimeSubsumes as bs
  | _, _ => False

def LocktimeSubsumes (a b : PartiallySignedTransaction) : Prop :=
  (a.fallbackLocktime = none → b.fallbackLocktime = none) ∧
  InputsLocktimeSubsumes a.inputs b.inputs

private theorem optMerge_eq_left_of_subsumes {α : Type} {x y : Option α}
    (h : x = none → y = none) : optMerge x y = x := by
  cases x with
  | none => rw [h rfl]; rfl
  | some _ => rfl

private theorem mergeInputs_preserves_locktimes_of_subsumes :
    ∀ {xs ys : List PSBTInput},
      InputsLocktimeSubsumes xs ys →
      (mergeInputs xs ys).map (fun i => (i.timeLocktime, i.heightLocktime)) =
        xs.map (fun i => (i.timeLocktime, i.heightLocktime))
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | ia :: as, ib :: bs, ⟨ht, hh, hrest⟩ => by
    simp only [mergeInputs, List.map_cons, PSBTInput.merge,
      optMerge_eq_left_of_subsumes ht, optMerge_eq_left_of_subsumes hh,
      List.cons.injEq, true_and]
    exact mergeInputs_preserves_locktimes_of_subsumes hrest

private theorem locktimeSubsumes_of_eq_locktimes {a c q : PartiallySignedTransaction}
    (hfb : c.fallbackLocktime = a.fallbackLocktime)
    (hin : c.inputs.map (fun i => (i.timeLocktime, i.heightLocktime)) =
           a.inputs.map (fun i => (i.timeLocktime, i.heightLocktime)))
    (hsub : LocktimeSubsumes a q) :
    LocktimeSubsumes c q := by
  refine ⟨by rw [hfb]; exact hsub.1, ?_⟩
  have haux : ∀ (cs as qs : List PSBTInput),
      cs.map (fun i => (i.timeLocktime, i.heightLocktime)) =
        as.map (fun i => (i.timeLocktime, i.heightLocktime)) →
      InputsLocktimeSubsumes as qs →
      InputsLocktimeSubsumes cs qs := by
    intro cs
    induction cs with
    | nil =>
      intro as qs hmap hf
      cases as with
      | nil => exact hf
      | cons _ _ => simp at hmap
    | cons c0 ct ih =>
      intro as qs hmap hf
      cases as with
      | nil => simp at hmap
      | cons a0 at' =>
        cases qs with
        | nil => exact False.elim hf
        | cons q0 qt =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmap
          rcases hmap with ⟨⟨ht, hh⟩, hrest⟩
          rcases hf with ⟨h1, h2, h3⟩
          exact ⟨by rw [ht]; exact h1, by rw [hh]; exact h2, ih at' qt hrest h3⟩
  exact haux c.inputs a.inputs q.inputs hin hsub.2

theorem psbt_merge_preserves_uniqueID_v2 {a b c : PartiallySignedTransaction}
    (hv : a.getVersion ≥ 2)
    (hm : a.merge b = some c)
    (htl : c.computeTimeLock = a.computeTimeLock) :
    c.getUniqueID = a.getUniqueID := by
  have hsh := psbt_merge_preserves_shape hm
  have hvc : c.getVersion ≥ 2 := by rw [hsh.1]; exact hv
  unfold PartiallySignedTransaction.merge at hm
  cases haid : a.getUniqueID with
  | none => simp [haid] at hm
  | some idA =>
    cases hbid : b.getUniqueID with
    | none => simp [haid, hbid] at hm
    | some idB =>
      simp only [haid, hbid] at hm
      split at hm
      · cases hm
      · split at hm
        · cases hm
        · split at hm
          · cases hm
          · injection hm with hc
            subst hc
            rw [← haid, getUniqueID_eq_hash256_v2 _ hvc, getUniqueID_eq_hash256_v2 a hv]
            unfold PartiallySignedTransaction.getUnsignedTx
            rw [htl]
            cases a.computeTimeLock with
            | none => rfl
            | some lt =>
              have hvin0 :
                  ((mergeInputs a.inputs b.inputs).map (fun inp =>
                    ({ prevout := { hash := inp.prevTxid, n := inp.prevOut }
                       scriptSig := []
                       nSequence := inp.sequence.getD SEQUENCE_FINAL
                       witness := [] } : TxIn))).map (fun inp => { inp with nSequence := 0 }) =
                  (a.inputs.map (fun inp =>
                    ({ prevout := { hash := inp.prevTxid, n := inp.prevOut }
                       scriptSig := []
                       nSequence := inp.sequence.getD SEQUENCE_FINAL
                       witness := [] } : TxIn))).map (fun inp => { inp with nSequence := 0 }) := by
                simp only [List.map_map, Function.comp_def]
                have h1 := congrArg (List.map (fun t =>
                  ({ prevout := { hash := t.1, n := t.2 }
                     scriptSig := []
                     nSequence := 0
                     witness := [] } : TxIn))) (mergeInputs_preserves_prevouts a.inputs b.inputs)
                simpa [List.map_map, Function.comp_def] using h1
              have hvout :
                  (mergeOutputs a.outputs b.outputs).map (fun out =>
                    ({ nValue := out.amount, scriptPubKey := out.script } : TxOut)) =
                  a.outputs.map (fun out =>
                    ({ nValue := out.amount, scriptPubKey := out.script } : TxOut)) := by
                have h1 := congrArg (List.map (fun t =>
                  ({ nValue := t.1, scriptPubKey := t.2 } : TxOut))) (mergeOutputs_preserves_tx_fields a.outputs b.outputs)
                simpa [List.map_map, Function.comp_def] using h1
              simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, hvin0, hvout]

theorem psbt_merge_preserves_uniqueID_v2_of_subsumes {a b c : PartiallySignedTransaction}
    (hv : a.getVersion ≥ 2)
    (hsub : LocktimeSubsumes a b)
    (hm : a.merge b = some c) :
    c.fallbackLocktime = a.fallbackLocktime ∧
    c.inputs.map (fun i => (i.timeLocktime, i.heightLocktime)) =
      a.inputs.map (fun i => (i.timeLocktime, i.heightLocktime)) ∧
    c.computeTimeLock = a.computeTimeLock ∧
    c.getUniqueID = a.getUniqueID := by
  have hcm : c.fallbackLocktime = a.fallbackLocktime ∧
      c.inputs.map (fun i => (i.timeLocktime, i.heightLocktime)) =
        a.inputs.map (fun i => (i.timeLocktime, i.heightLocktime)) ∧
      c.version = a.version := by
    unfold PartiallySignedTransaction.merge at hm
    cases haid : a.getUniqueID with
    | none => simp [haid] at hm
    | some idA =>
      cases hbid : b.getUniqueID with
      | none => simp [haid, hbid] at hm
      | some idB =>
        simp only [haid, hbid] at hm
        split at hm
        · cases hm
        · split at hm
          · cases hm
          · split at hm
            · cases hm
            · injection hm with hc
              subst hc
              exact ⟨optMerge_eq_left_of_subsumes hsub.1,
                mergeInputs_preserves_locktimes_of_subsumes hsub.2, rfl⟩
  have htl : c.computeTimeLock = a.computeTimeLock := by
    unfold PartiallySignedTransaction.computeTimeLock PartiallySignedTransaction.getVersion
    rw [hcm.2.2, hcm.1, computeTimeLockLoop_eq_of_locktimes c.inputs a.inputs (some 0) (some 0) hcm.2.1]
  exact ⟨hcm.1, hcm.2.1, htl, psbt_merge_preserves_uniqueID_v2 hv hm htl⟩

theorem combinePSBTs_preserves_uniqueID_v2 (p : PartiallySignedTransaction)
    (rest : List PartiallySignedTransaction) (res : PartiallySignedTransaction)
    (hv : p.getVersion ≥ 2)
    (hsub : ∀ q ∈ rest, LocktimeSubsumes p q)
    (h : combinePSBTs (p :: rest) = some res) :
    res.computeTimeLock = p.computeTimeLock ∧ res.getUniqueID = p.getUniqueID := by
  have hloop : ∀ (acc : PartiallySignedTransaction) (xs : List PartiallySignedTransaction),
      acc.getVersion ≥ 2 →
      (∀ q ∈ xs, LocktimeSubsumes acc q) →
      combinePSBTsLoop acc xs = some res →
      res.computeTimeLock = acc.computeTimeLock ∧ res.getUniqueID = acc.getUniqueID := by
    intro acc xs
    induction xs generalizing acc with
    | nil =>
      intro _ _ hl
      simp only [combinePSBTsLoop, Option.some.injEq] at hl
      subst hl
      exact ⟨rfl, rfl⟩
    | cons x tail ih =>
      intro hva hsubx hl
      simp only [combinePSBTsLoop] at hl
      cases hm : acc.merge x with
      | none => rw [hm] at hl; cases hl
      | some acc' =>
        rw [hm] at hl
        have hsh := psbt_merge_preserves_shape hm
        have hva' : acc'.getVersion ≥ 2 := by rw [hsh.1]; exact hva
        have hm2 := psbt_merge_preserves_uniqueID_v2_of_subsumes hva
          (hsubx x (List.mem_cons_self ..)) hm
        have hsub' : ∀ q ∈ tail, LocktimeSubsumes acc' q := fun q hq =>
          locktimeSubsumes_of_eq_locktimes hm2.1 hm2.2.1 (hsubx q (List.mem_cons_of_mem _ hq))
        have hrec := ih acc' hva' hsub' hl
        exact ⟨hrec.1.trans hm2.2.2.1, hrec.2.trans hm2.2.2.2⟩
  exact hloop p rest hv hsub h

theorem combinePSBTs_none_of_mismatched_uniqueID_v2 (p : PartiallySignedTransaction)
    (rest : List PartiallySignedTransaction) (q : PartiallySignedTransaction)
    (hv : p.getVersion ≥ 2)
    (hsub : ∀ x ∈ rest, LocktimeSubsumes p x)
    (hq : q ∈ rest)
    (hmis : q.getUniqueID ≠ p.getUniqueID) :
    combinePSBTs (p :: rest) = none := by
  have hloop : ∀ (acc : PartiallySignedTransaction) (xs : List PartiallySignedTransaction),
      acc.getVersion ≥ 2 →
      (∀ x ∈ xs, LocktimeSubsumes acc x) →
      q ∈ xs →
      q.getUniqueID ≠ acc.getUniqueID →
      combinePSBTsLoop acc xs = none := by
    intro acc xs
    induction xs generalizing acc with
    | nil => intro _ _ hmem; cases hmem
    | cons x tail ih =>
      intro hva hsubx hmem hne
      simp only [combinePSBTsLoop]
      cases hm : acc.merge x with
      | none => rfl
      | some acc' =>
        rcases List.mem_cons.mp hmem with rfl | htail
        · exfalso
          obtain ⟨uid, ha, hq', _, _, _⟩ := psbt_merge_compatible hm
          exact hne (hq'.trans ha.symm)
        · have hsh := psbt_merge_preserves_shape hm
          have hva' : acc'.getVersion ≥ 2 := by rw [hsh.1]; exact hva
          have hm2 := psbt_merge_preserves_uniqueID_v2_of_subsumes hva
            (hsubx x (List.mem_cons_self ..)) hm
          have hsub' : ∀ y ∈ tail, LocktimeSubsumes acc' y := fun y hy =>
            locktimeSubsumes_of_eq_locktimes hm2.1 hm2.2.1 (hsubx y (List.mem_cons_of_mem _ hy))
          exact ih acc' hva' hsub' htail (by rw [hm2.2.2.2]; exact hne)
  exact hloop p rest hv hsub hq hmis

theorem psbt_v2_merge_locktime_conflict_witness :
    ∃ a b : PartiallySignedTransaction,
      a.getVersion = 2 ∧
      b.getVersion = 2 ∧
      a.getUniqueID = b.getUniqueID ∧
      a.getUniqueID.isSome = true ∧
      ∃ c, a.merge b = some c ∧
        c.getUniqueID = none ∧
        combinePSBTs [a, b, a] = none := by
  let inpT : PSBTInput := { psbtVersion := 2, timeLocktime := some LOCKTIME_THRESHOLD }
  let inpH : PSBTInput := { psbtVersion := 2, heightLocktime := some 0 }
  let inp0 : PSBTInput := { psbtVersion := 2 }
  let a : PartiallySignedTransaction :=
    { version := 2, txVersion := 2, fallbackLocktime := some LOCKTIME_THRESHOLD, inputs := [inpT, inp0] }
  let b : PartiallySignedTransaction :=
    { version := 2, txVersion := 2, fallbackLocktime := some LOCKTIME_THRESHOLD, inputs := [inp0, inpH] }
  have htlA : a.computeTimeLock = some LOCKTIME_THRESHOLD := by decide
  have htlB : b.computeTimeLock = some LOCKTIME_THRESHOLD := by decide
  have htxAB : a.getUnsignedTx = b.getUnsignedTx := by
    unfold PartiallySignedTransaction.getUnsignedTx
    rw [htlA, htlB]
    rfl
  have hidAB : a.getUniqueID = b.getUniqueID :=
    getUniqueID_eq_of_same_unsignedTx a b rfl htxAB
  have hidSome : a.getUniqueID.isSome = true := by
    rw [getUniqueID_isSome_iff, htlA]
    rfl
  cases haid : a.getUniqueID with
  | none => simp [haid] at hidSome
  | some uid =>
    have hbid : b.getUniqueID = some uid := hidAB.symm.trans haid
    let c : PartiallySignedTransaction :=
      { version := a.version
        txVersion := a.txVersion
        fallbackLocktime := optMerge a.fallbackLocktime b.fallbackLocktime
        txModifiable := mergeTxModifiable a.txModifiable b.txModifiable
        inputs := mergeInputs a.inputs b.inputs
        outputs := mergeOutputs a.outputs b.outputs
        proprietary := kvMerge a.proprietary b.proprietary
        unknown := kvMerge a.unknown b.unknown }
    have hmerge : a.merge b = some c := by
      unfold PartiallySignedTransaction.merge
      rw [haid, hbid]
      simp [c, a, b, PartiallySignedTransaction.getVersion]
    have htlC : c.computeTimeLock = none := by decide
    have hidC : c.getUniqueID = none := by
      unfold PartiallySignedTransaction.getUniqueID PartiallySignedTransaction.getUnsignedTx
      rw [htlC]
      rfl
    have hcomb : combinePSBTs [a, b, a] = none := by
      simp only [combinePSBTs, combinePSBTsLoop, hmerge]
      unfold PartiallySignedTransaction.merge
      rw [hidC]
    exact ⟨a, b, rfl, rfl, hidAB, hidSome, c, hmerge, hidC, hcomb⟩

theorem combinePSBTs_preserves_maps_and_fallback (p : PartiallySignedTransaction)
    (rest : List PartiallySignedTransaction) (res : PartiallySignedTransaction)
    (hs : p.MapsSorted) (h : combinePSBTs (p :: rest) = some res) :
    (∀ k v, kvLookup p.proprietary k = some v → kvLookup res.proprietary k = some v) ∧
    (∀ k v, kvLookup p.unknown k = some v → kvLookup res.unknown k = some v) ∧
    (∀ lt, p.fallbackLocktime = some lt → res.fallbackLocktime = some lt) := by
  have hloop : ∀ (acc : PartiallySignedTransaction) (xs : List PartiallySignedTransaction),
      acc.MapsSorted →
      combinePSBTsLoop acc xs = some res →
      (∀ k v, kvLookup acc.proprietary k = some v → kvLookup res.proprietary k = some v) ∧
      (∀ k v, kvLookup acc.unknown k = some v → kvLookup res.unknown k = some v) ∧
      (∀ lt, acc.fallbackLocktime = some lt → res.fallbackLocktime = some lt) := by
    intro acc xs
    induction xs generalizing acc with
    | nil =>
      intro _ hl
      simp only [combinePSBTsLoop, Option.some.injEq] at hl
      subst hl
      exact ⟨fun _ _ hv => hv, fun _ _ hv => hv, fun _ hv => hv⟩
    | cons x tail ih =>
      intro hsa hl
      simp only [combinePSBTsLoop] at hl
      cases hm : acc.merge x with
      | none => rw [hm] at hl; cases hl
      | some acc' =>
        rw [hm] at hl
        have hstep :
            (∀ k v, kvLookup acc.proprietary k = some v → kvLookup acc'.proprietary k = some v) ∧
            (∀ k v, kvLookup acc.unknown k = some v → kvLookup acc'.unknown k = some v) ∧
            (∀ lt, acc.fallbackLocktime = some lt → acc'.fallbackLocktime = some lt) := by
          unfold PartiallySignedTransaction.merge at hm
          cases haid : acc.getUniqueID with
          | none => simp [haid] at hm
          | some idA =>
            cases hxid : x.getUniqueID with
            | none => simp [haid, hxid] at hm
            | some idX =>
              simp only [haid, hxid] at hm
              split at hm
              · cases hm
              · split at hm
                · cases hm
                · split at hm
                  · cases hm
                  · injection hm with hc
                    subst hc
                    exact ⟨fun k v hv => kvMerge_preserves hsa.1 hv,
                      fun k v hv => kvMerge_preserves hsa.2.1 hv,
                      fun lt hlt => by simp [optMerge, hlt]⟩
        have hrec := ih acc' (psbt_merge_preserves_mapsSorted hsa hm) hl
        exact ⟨fun k v hv => hrec.1 k v (hstep.1 k v hv),
          fun k v hv => hrec.2.1 k v (hstep.2.1 k v hv),
          fun lt hlt => hrec.2.2 lt (hstep.2.2 lt hlt)⟩
  exact hloop p rest hs h

theorem combinePSBTs_replicate_idem (p : PartiallySignedTransaction) (n : Nat)
    (hn : n ≥ 1) (hs : p.MapsSorted) (hid : p.getUniqueID.isSome = true) :
    combinePSBTs (List.replicate n p) = some p := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [List.replicate_succ, combinePSBTs]
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [List.replicate_succ, combinePSBTsLoop, psbt_merge_idem p hs hid]
      exact ih (by omega)

end Psbt
