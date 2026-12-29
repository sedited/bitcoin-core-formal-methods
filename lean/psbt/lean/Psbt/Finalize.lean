import Psbt.Types
import Psbt.Combiner

namespace Psbt

open Bytes
open ConsensusSer

def PSBTInput.getUTXO (inp : PSBTInput) : Option TxOut :=
  match inp.nonWitnessUtxo with
  | some tx =>
    if inp.prevOut.toNat ≥ tx.vout.length then none
    else if txidOf tx != inp.prevTxid then none
    else tx.vout[inp.prevOut.toNat]?
  | none =>
    if !txOutIsNull inp.witnessUtxo then some inp.witnessUtxo
    else none

def PSBTInput.hasSignatures (inp : PSBTInput) : Bool :=
  !inp.finalScriptSig.isEmpty ||
  !inp.finalScriptWitness.isEmpty ||
  !inp.tapKeySig.isEmpty

def psbtInputSigned (inp : PSBTInput) : Bool :=
  !inp.finalScriptSig.isEmpty || !inp.finalScriptWitness.isEmpty

def countPSBTUnsignedInputs (psbt : PartiallySignedTransaction) : Nat :=
  (psbt.inputs.filter (fun inp => !psbtInputSigned inp)).length

/-! ### Script templates & verification matching Core `VerifyScript` / `SignPSBTInput` -/

def isPayToAnchorScript (spk : List UInt8) : Bool :=
  spk == [0x51, 0x02, 0x4e, 0x73]

def isPayToTaprootScript (spk : List UInt8) : Bool :=
  spk.length == 34 && spk.getD 0 0 == 0x51 && spk.getD 1 0 == 0x20

def matchP2WSH (spk : List UInt8) : Option (List UInt8) :=
  if spk.length == 34 && spk.getD 0 0 == 0x00 && spk.getD 1 0 == 0x20 then
    some (spk.drop 2)
  else
    none

def matchP2WPKH (spk : List UInt8) : Option (List UInt8) :=
  if spk.length == 22 && spk.getD 0 0 == 0x00 && spk.getD 1 0 == 0x14 then
    some (spk.drop 2)
  else
    none

def matchP2PKH (spk : List UInt8) : Option (List UInt8) :=
  if spk.length == 25 && spk.getD 0 0 == 0x76 && spk.getD 1 0 == 0xa9 &&
     spk.getD 2 0 == 0x14 && spk.getD 23 0 == 0x88 && spk.getD 24 0 == 0xac then
    some ((spk.drop 3).take 20)
  else
    none

def matchP2SH (spk : List UInt8) : Option (List UInt8) :=
  if spk.length == 23 && spk.getD 0 0 == 0xa9 && spk.getD 1 0 == 0x14 && spk.getD 22 0 == 0x87 then
    some ((spk.drop 2).take 20)
  else
    none

def matchP2PKCompressed (spk : List UInt8) : Option (List UInt8) :=
  if spk.length == 35 && spk.getD 0 0 == 0x21 && spk.getD 34 0 == 0xac &&
     (spk.getD 1 0 == 0x02 || spk.getD 1 0 == 0x03) then
    some ((spk.drop 1).take 33)
  else
    none

def matchSha256Miniscript (ws : List UInt8) : Option (List UInt8) :=
  if ws.length == 39 && ws.take 6 == [0x82, 0x01, 0x20, 0x88, 0xa8, 0x20] && ws.getD 38 0 == 0x87 then
    some ((ws.drop 6).take 32)
  else
    none

def verifyInputScript (scriptSig : List UInt8) (scriptPubKey : List UInt8)
    (witness : List (List UInt8)) : Bool :=
  if isPayToAnchorScript scriptPubKey then
    scriptSig.isEmpty
  else
    match matchP2WSH scriptPubKey with
    | some prog =>
      if !scriptSig.isEmpty then false
      else
        match witness with
        | [pre, ws] =>
          if Sha256.sha256 ws != prog then false
          else
            match matchSha256Miniscript ws with
            | some h => pre.length == 32 && Sha256.sha256 pre == h
            | none => false
        | _ => false
    | none => false

def psbtInputSignedAndVerified (psbt : PartiallySignedTransaction) (idx : Nat) : Bool :=
  match psbt.inputs[idx]? with
  | none => false
  | some inp =>
    match inp.getUTXO with
    | none => false
    | some utxo =>
      match psbt.getUnsignedTx with
      | none => false
      | some _ => verifyInputScript inp.finalScriptSig utxo.scriptPubKey inp.finalScriptWitness

structure SignMissing where
  hasMissingPubkeys : Bool := false
  hasMissingSigs : Bool := false
  missingRedeemScript : List UInt8 := []
  missingWitnessScript : List UInt8 := []
  deriving DecidableEq, Repr

structure SignResult where
  ok : Bool
  inp : PSBTInput
  missing : SignMissing := {}
  deriving DecidableEq, Repr

def dummyDerSig71 : List UInt8 :=
  [0x30, 0x44, 0x02, 0x20, 0x01] ++ List.replicate 31 0 ++
  [0x02, 0x20, 0x01] ++ List.replicate 31 0 ++ [0x01]

def produceInputSig (inp : PSBTInput) (spk : List UInt8) (dummy : Bool) :
    Bool × Bool × List UInt8 × List (List UInt8) × SignMissing :=
  if !inp.finalScriptSig.isEmpty || !inp.finalScriptWitness.isEmpty then
    (true, false, inp.finalScriptSig, inp.finalScriptWitness, {})
  else if isPayToAnchorScript spk then
    (true, false, [], [], {})
  else
    match matchP2WSH spk with
    | some prog =>
      if !inp.witnessScript.isEmpty && Sha256.sha256 inp.witnessScript == prog then
        (false, true, [], [inp.witnessScript], {})
      else
        (false, false, [], [], { missingWitnessScript := if isAllZeros prog then [] else prog })
    | none =>
      match matchP2PKCompressed spk with
      | some _ =>
        if dummy then
          (true, false, Bytes.scriptPush dummyDerSig71, [], {})
        else
          (false, false, [], [], { hasMissingSigs := true })
      | none =>
        match matchP2PKH spk with
        | some _ => (false, false, [], [], { hasMissingPubkeys := true })
        | none =>
          match matchP2WPKH spk with
          | some _ => (false, true, [], [], { hasMissingPubkeys := true })
          | none =>
            match matchP2SH spk with
            | some h20 =>
              (false, false, [], [], { missingRedeemScript := if isAllZeros h20 then [] else h20 })
            | none => (false, false, [], [], {})

private def signPSBTInputBody2 (inp1 : PSBTInput) (utxo : TxOut) (requireWitnessSig : Bool)
    (sighash : Int) (finalize : Bool) (dummy : Bool) : SignResult :=
  let sigHashBad :=
    if sighash == SIGHASH_DEFAULT then
      !inp1.tapKeySig.isEmpty && inp1.tapKeySig.length != 64
    else
      !inp1.tapKeySig.isEmpty &&
        (inp1.tapKeySig.length != 65 ||
         inp1.tapKeySig.getLastD 0 != (Int32.ofInt sighash).toUInt32.toUInt8)
  if sigHashBad then { ok := false, inp := inp1 }
  else
    let (complete, isWit, sSig, sWit, missing) := produceInputSig inp1 utxo.scriptPubKey dummy
    if requireWitnessSig && !isWit then
      { ok := false, inp := inp1 }
    else
      let doComplete := finalize && complete
      let inp2 :=
        if doComplete then
          { inp1 with
            redeemScript := []
            witnessScript := []
            finalScriptSig := if !sSig.isEmpty then sSig else inp1.finalScriptSig
            finalScriptWitness := if !sWit.isEmpty then sWit else inp1.finalScriptWitness }
        else inp1
      let inp3 := if isWit then { inp2 with witnessUtxo := utxo } else inp2
      { ok := complete, inp := inp3, missing }

private def signPSBTInputBody (inp : PSBTInput) (utxo : TxOut) (requireWitnessSig : Bool)
    (optSighash : Option Int) (finalize : Bool) (dummy : Bool) : SignResult :=
  let isTap := isPayToTaprootScript utxo.scriptPubKey
  let sighash := optSighash.getD (if isTap then SIGHASH_DEFAULT else SIGHASH_ALL)
  let shMismatch := match inp.sighashType with
    | some sh => sh != sighash
    | none => false
  if shMismatch then
    { ok := false, inp }
  else
    let setSh := if isTap then sighash != SIGHASH_DEFAULT
                 else sighash != SIGHASH_DEFAULT && sighash != SIGHASH_ALL
    let inp1 := if setSh then { inp with sighashType := some sighash } else inp
    signPSBTInputBody2 inp1 utxo requireWitnessSig sighash finalize dummy

def signPSBTInputAt (psbt : PartiallySignedTransaction) (idx : Nat)
    (optSighash : Option Int) (finalize : Bool) (dummy : Bool) : SignResult :=
  match psbt.inputs[idx]? with
  | none => { ok := false, inp := { psbtVersion := psbt.version } }
  | some inp =>
    match psbt.getUnsignedTx with
    | none => { ok := false, inp }
    | some _ =>
      if psbtInputSignedAndVerified psbt idx then
        { ok := true, inp }
      else
        let utxoInfo : Option (TxOut × Bool) :=
          match inp.nonWitnessUtxo with
          | some tx =>
            if inp.prevOut.toNat ≥ tx.vout.length || txidOf tx != inp.prevTxid then none
            else (tx.vout[inp.prevOut.toNat]?).map (fun u => (u, false))
          | none =>
            if !txOutIsNull inp.witnessUtxo then some (inp.witnessUtxo, true)
            else none
        match utxoInfo with
        | none => { ok := false, inp }
        | some (utxo, requireWitnessSig) =>
          signPSBTInputBody inp utxo requireWitnessSig optSighash finalize dummy

def finalizeLoop (psbt : PartiallySignedTransaction) :
    Nat → List PSBTInput → Bool → Bool × List PSBTInput
  | _, [], complete => (complete, [])
  | idx, inp :: rest, complete =>
    let sr := signPSBTInputAt psbt idx inp.sighashType true false
    let (done, rest') := finalizeLoop psbt (idx + 1) rest (complete && sr.ok)
    (done, sr.inp :: rest')

def finalizePSBT (psbt : PartiallySignedTransaction) : Bool × PartiallySignedTransaction :=
  match psbt.getUnsignedTx with
  | none => (false, psbt)
  | some _ =>
    let (ok, newInputs) := finalizeLoop psbt 0 psbt.inputs true
    (ok, { psbt with inputs := newInputs })

def attachFinalScripts : List TxIn → List PSBTInput → List TxIn
  | [], _ => []
  | txin :: restTx, [] => txin :: restTx
  | txin :: restTx, inp :: restInp =>
    { txin with scriptSig := inp.finalScriptSig, witness := inp.finalScriptWitness } ::
      attachFinalScripts restTx restInp

def finalizeAndExtractPSBT (psbt : PartiallySignedTransaction) :
    Option (PartiallySignedTransaction × Transaction) :=
  let (ok, psbt') := finalizePSBT psbt
  if !ok then none
  else
    match psbt'.getUnsignedTx with
    | none => none
    | some utx =>
      let finalTx := { utx with vin := attachFinalScripts utx.vin psbt'.inputs }
      some (psbt', finalTx)

/-! ### Finalizer & Extractor Theorems -/

theorem psbtInputSigned_iff (inp : PSBTInput) :
    psbtInputSigned inp = true ↔ inp.finalScriptSig ≠ [] ∨ inp.finalScriptWitness ≠ [] := by
  unfold psbtInputSigned
  cases inp.finalScriptSig <;> cases inp.finalScriptWitness <;> simp

theorem psbtInputSigned_implies_hasSignatures (inp : PSBTInput)
    (h : psbtInputSigned inp = true) : inp.hasSignatures = true := by
  unfold psbtInputSigned at h
  unfold PSBTInput.hasSignatures
  simp [h]

theorem countPSBTUnsignedInputs_le (psbt : PartiallySignedTransaction) :
    countPSBTUnsignedInputs psbt ≤ psbt.inputs.length := by
  unfold countPSBTUnsignedInputs
  exact List.length_filter_le _ _

theorem countPSBTUnsignedInputs_zero_iff (psbt : PartiallySignedTransaction) :
    countPSBTUnsignedInputs psbt = 0 ↔ ∀ inp ∈ psbt.inputs, psbtInputSigned inp = true := by
  unfold countPSBTUnsignedInputs
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h inp hinp
    have := h inp hinp
    simpa using this
  · intro h inp hinp
    simp [h inp hinp]

theorem getUTXO_nonWitness_checks_hash (inp : PSBTInput) (tx : Transaction)
    (hnw : inp.nonWitnessUtxo = some tx) (hne : txidOf tx ≠ inp.prevTxid) :
    inp.getUTXO = none := by
  unfold PSBTInput.getUTXO
  have hb : (txidOf tx != inp.prevTxid) = true := bne_iff_ne.mpr hne
  simp only [hnw, hb]
  split <;> simp

theorem getUTXO_nonWitness_checks_bounds (inp : PSBTInput) (tx : Transaction)
    (hnw : inp.nonWitnessUtxo = some tx) (hge : inp.prevOut.toNat ≥ tx.vout.length) :
    inp.getUTXO = none := by
  unfold PSBTInput.getUTXO
  simp [hnw, hge]

private theorem signPSBTInputBody2_preserves_tx_fields (inp1 : PSBTInput) (utxo : TxOut)
    (rw : Bool) (sighash : Int) (fin dum : Bool) :
    let r := signPSBTInputBody2 inp1 utxo rw sighash fin dum
    r.inp.psbtVersion = inp1.psbtVersion ∧
    r.inp.prevTxid = inp1.prevTxid ∧
    r.inp.prevOut = inp1.prevOut ∧
    r.inp.sequence = inp1.sequence ∧
    r.inp.timeLocktime = inp1.timeLocktime ∧
    r.inp.heightLocktime = inp1.heightLocktime := by
  unfold signPSBTInputBody2
  dsimp only
  by_cases hbad : (if sighash == SIGHASH_DEFAULT then
      !inp1.tapKeySig.isEmpty && inp1.tapKeySig.length != 64
    else
      !inp1.tapKeySig.isEmpty &&
        (inp1.tapKeySig.length != 65 ||
         inp1.tapKeySig.getLastD 0 != (Int32.ofInt sighash).toUInt32.toUInt8)) = true
  · simp only [hbad, ↓reduceIte]
    simp
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    by_cases hrw : (rw && !(produceInputSig inp1 utxo.scriptPubKey dum).2.1) = true
    · simp only [hrw, ↓reduceIte]
      simp
    · simp only [hrw, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (fin && (produceInputSig inp1 utxo.scriptPubKey dum).1) = true <;>
      by_cases h2 : (produceInputSig inp1 utxo.scriptPubKey dum).2.1 = true <;>
      simp [h1, h2]

private theorem signPSBTInputBody_preserves_tx_fields (inp : PSBTInput) (utxo : TxOut)
    (rw : Bool) (optSh : Option Int) (fin dum : Bool) :
    let r := signPSBTInputBody inp utxo rw optSh fin dum
    r.inp.psbtVersion = inp.psbtVersion ∧
    r.inp.prevTxid = inp.prevTxid ∧
    r.inp.prevOut = inp.prevOut ∧
    r.inp.sequence = inp.sequence ∧
    r.inp.timeLocktime = inp.timeLocktime ∧
    r.inp.heightLocktime = inp.heightLocktime := by
  unfold signPSBTInputBody
  dsimp only
  by_cases hmis : (match inp.sighashType with
      | some sh => sh != optSh.getD (if isPayToTaprootScript utxo.scriptPubKey then SIGHASH_DEFAULT else SIGHASH_ALL)
      | none => false) = true
  · simp [hmis]
  · simp only [hmis, Bool.false_eq_true, ↓reduceIte]
    by_cases hset : (if isPayToTaprootScript utxo.scriptPubKey = true then
        optSh.getD (if isPayToTaprootScript utxo.scriptPubKey = true then SIGHASH_DEFAULT else SIGHASH_ALL) != SIGHASH_DEFAULT
        else optSh.getD (if isPayToTaprootScript utxo.scriptPubKey = true then SIGHASH_DEFAULT else SIGHASH_ALL) != SIGHASH_DEFAULT &&
          optSh.getD (if isPayToTaprootScript utxo.scriptPubKey = true then SIGHASH_DEFAULT else SIGHASH_ALL) != SIGHASH_ALL) = true
    · simp only [hset, ↓reduceIte]
      exact signPSBTInputBody2_preserves_tx_fields _ utxo rw _ fin dum
    · simp only [hset, Bool.false_eq_true, ↓reduceIte]
      exact signPSBTInputBody2_preserves_tx_fields inp utxo rw _ fin dum

theorem signPSBTInputAt_preserves_tx_fields (psbt : PartiallySignedTransaction)
    (idx : Nat) (inp : PSBTInput) (hget : psbt.inputs[idx]? = some inp)
    (optSh : Option Int) (fin : Bool) (dum : Bool) :
    let r := signPSBTInputAt psbt idx optSh fin dum
    r.inp.psbtVersion = inp.psbtVersion ∧
    r.inp.prevTxid = inp.prevTxid ∧
    r.inp.prevOut = inp.prevOut ∧
    r.inp.sequence = inp.sequence ∧
    r.inp.timeLocktime = inp.timeLocktime ∧
    r.inp.heightLocktime = inp.heightLocktime := by
  unfold signPSBTInputAt
  simp only [hget]
  cases psbt.getUnsignedTx with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some _ =>
    by_cases hv : psbtInputSignedAndVerified psbt idx = true
    · simp [hv]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact signPSBTInputBody_preserves_tx_fields inp _ _ optSh fin dum

private theorem finalizeLoop_length (psbt : PartiallySignedTransaction) (idx : Nat)
    (xs : List PSBTInput) (c : Bool) :
    (finalizeLoop psbt idx xs c).2.length = xs.length := by
  induction xs generalizing idx c with
  | nil => rfl
  | cons x rest ih =>
    simp only [finalizeLoop, List.length_cons]
    rw [ih]

theorem finalizePSBT_preserves_counts (psbt : PartiallySignedTransaction) :
    let r := finalizePSBT psbt
    r.2.inputs.length = psbt.inputs.length ∧ r.2.outputs.length = psbt.outputs.length := by
  unfold finalizePSBT
  cases psbt.getUnsignedTx with
  | none => exact ⟨rfl, rfl⟩
  | some _ => exact ⟨finalizeLoop_length psbt 0 psbt.inputs true, rfl⟩

theorem finalizeAndExtractPSBT_none_if_not_final (psbt : PartiallySignedTransaction)
    (h : (finalizePSBT psbt).1 = false) :
    finalizeAndExtractPSBT psbt = none := by
  unfold finalizeAndExtractPSBT
  simp [h]

private theorem attachFinalScripts_length (txins : List TxIn) (inps : List PSBTInput)
    (h : txins.length = inps.length) :
    (attachFinalScripts txins inps).length = txins.length := by
  induction txins generalizing inps with
  | nil => rfl
  | cons t restT ih =>
    cases inps with
    | nil => simp at h
    | cons i restI =>
      simp only [attachFinalScripts, List.length_cons]
      rw [ih restI (by simpa using h)]

private theorem attachFinalScripts_getElem? (txins : List TxIn) (inps : List PSBTInput)
    (h : txins.length = inps.length) (k : Nat) :
    (attachFinalScripts txins inps)[k]? =
      match txins[k]?, inps[k]? with
      | some tin, some inp => some { tin with scriptSig := inp.finalScriptSig, witness := inp.finalScriptWitness }
      | _, _ => none := by
  induction txins generalizing inps k with
  | nil =>
    cases inps with
    | nil => simp [attachFinalScripts]
    | cons _ _ => simp at h
  | cons t restT ih =>
    cases inps with
    | nil => simp at h
    | cons i restI =>
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [attachFinalScripts, List.getElem?_cons_succ]
        exact ih restI (by simpa using h) k'

theorem finalizeAndExtractPSBT_preserves_unsigned_structure
    {psbt psbt' : PartiallySignedTransaction} {tx : Transaction}
    (h : finalizeAndExtractPSBT psbt = some (psbt', tx)) :
    tx.version = psbt'.txVersion ∧
    tx.vin.length = psbt'.inputs.length ∧
    tx.vout.length = psbt'.outputs.length ∧
    (∀ (k : Nat) (inp : PSBTInput) (tin : TxIn),
      psbt'.inputs[k]? = some inp →
      tx.vin[k]? = some tin →
      tin.prevout.hash = inp.prevTxid ∧
      tin.prevout.n = inp.prevOut ∧
      tin.nSequence = inp.sequence.getD SEQUENCE_FINAL ∧
      tin.scriptSig = inp.finalScriptSig ∧
      tin.witness = inp.finalScriptWitness) := by
  unfold finalizeAndExtractPSBT at h
  rcases hfin : finalizePSBT psbt with ⟨ok, p'⟩
  simp only [hfin] at h
  cases ok with
  | false => simp at h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hutx : p'.getUnsignedTx with
    | none => simp [hutx] at h
    | some utx =>
      simp only [hutx, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      unfold PartiallySignedTransaction.getUnsignedTx at hutx
      cases htl : p'.computeTimeLock with
      | none => simp [htl] at hutx
      | some lt =>
        simp only [htl, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hutx
        subst hutx
        refine ⟨rfl, by rw [attachFinalScripts_length _ _ (by simp)]; simp, by simp, ?_⟩
        intro k inp tin hinp htin
        dsimp only at htin
        rw [attachFinalScripts_getElem? _ _ (by simp) k] at htin
        simp only [List.getElem?_map, hinp, Option.map_some, Option.some.injEq] at htin
        subst htin
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem finalizeLoop_all_verified_id (psbt : PartiallySignedTransaction) :
    ∀ (idx : Nat) (xs : List PSBTInput),
      (∀ k, k < xs.length → psbt.inputs[idx + k]? = xs[k]? ∧ psbtInputSignedAndVerified psbt (idx + k) = true) →
      finalizeLoop psbt idx xs true = (true, xs)
  | _, [], _ => rfl
  | idx, x :: rest, hall => by
    have h0 := hall 0 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero] at h0
    have hsr : signPSBTInputAt psbt idx x.sighashType true false = { ok := true, inp := x } := by
      unfold signPSBTInputAt
      simp only [h0.1]
      cases htx : psbt.getUnsignedTx with
      | none =>
        exfalso
        have hv := h0.2
        unfold psbtInputSignedAndVerified at hv
        simp only [h0.1] at hv
        cases hx : x.getUTXO <;> simp [hx, htx] at hv
      | some _ =>
        simp [h0.2]
    simp only [finalizeLoop, hsr, Bool.and_true]
    have hrec := finalizeLoop_all_verified_id psbt (idx + 1) rest (fun k hk => by
      have hk' := hall (k + 1) (by simp; omega)
      simp only [List.getElem?_cons_succ] at hk'
      rwa [show idx + (k + 1) = idx + 1 + k by omega] at hk')
    rw [hrec]

theorem finalizePSBT_already_verified (psbt : PartiallySignedTransaction)
    (hutx : psbt.getUnsignedTx.isSome = true)
    (hall : ∀ k, k < psbt.inputs.length → psbtInputSignedAndVerified psbt k = true) :
    finalizePSBT psbt = (true, psbt) := by
  unfold finalizePSBT
  cases htx : psbt.getUnsignedTx with
  | none => simp [htx] at hutx
  | some tx =>
    have hloop := finalizeLoop_all_verified_id psbt 0 psbt.inputs (fun k hk => by
      exact ⟨by simp, by simpa using hall k hk⟩)
    rw [hloop]

theorem produceInputSig_null_p2sh_missing (inp : PSBTInput) (dummy : Bool)
    (hss : inp.finalScriptSig = []) (hsw : inp.finalScriptWitness = []) :
    let spk := [0xa9, 0x14] ++ List.replicate 20 0 ++ [0x87]
    (produceInputSig inp spk dummy).2.2.2.2.missingRedeemScript = [] := by
  simp [produceInputSig, hss, hsw, isPayToAnchorScript, matchP2WSH, matchP2PKCompressed,
    matchP2PKH, matchP2WPKH, matchP2SH, isAllZeros]

theorem produceInputSig_null_p2wsh_missing (inp : PSBTInput) (dummy : Bool)
    (hss : inp.finalScriptSig = []) (hsw : inp.finalScriptWitness = [])
    (hws : inp.witnessScript = []) :
    let spk := [0x00, 0x20] ++ List.replicate 32 0
    (produceInputSig inp spk dummy).2.2.2.2.missingWitnessScript = [] := by
  simp [produceInputSig, hss, hsw, hws, isPayToAnchorScript, matchP2WSH, isAllZeros]

end Psbt
