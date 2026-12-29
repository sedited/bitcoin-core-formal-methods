import Common.Bytes
import Ripemd160Sha1
import Solver
import Verify
import Bip352.Types
import Bip352.Crypto

namespace Bip352

def dummyChecker : Verify.Checker :=
  { checkECDSA := fun sig _ _ _ => !sig.isEmpty
    checkLowS := fun _ => true
    checkSchnorr := fun sig _ _ ed => if !sig.isEmpty then .ok ed else .error .schnorrSig
    checkLockTime := fun _ => true
    checkSequence := fun _ => true
    verifyTaprootCommitment := fun _ _ _ => false }

def scanP2PKHScriptSig (s : List UInt8) (pubkeyHash : List UInt8) : Option (List UInt8) :=
  if s.isEmpty then none
  else
    match h : Bytes.getScriptOp s with
    | .err _ => none
    | .ok _ candidate rest =>
      if candidate.length == COMPRESSED_PUBKEY_SIZE &&
         Sha256.hash160 candidate == pubkeyHash &&
         isValidCompressedPubKey candidate then
        some candidate
      else
        have _ := Bytes.getScriptOp_rest_lt h
        scanP2PKHScriptSig rest pubkeyHash
termination_by s.length

def getPubKeyFromInput (txin : TxIn) (spk : List UInt8) : Option PubKey :=
  let (txoutType, solutions) := Solver.solver spk
  match txoutType with
  | .witnessV1Taproot =>
    let stack := txin.scriptWitness
    match stack.getLast? with
    | none => none
    | some last =>
      let hasAnnex := !last.isEmpty && last.getD 0 0 == ANNEX_TAG
      let effectiveSize := stack.length - (if hasAnnex then 1 else 0)
      let controlOk :=
        if effectiveSize > 1 then
          match stack[effectiveSize - 1]? with
          | none => false
          | some control =>
            if control.length < TAPROOT_CONTROL_BASE_SIZE ||
               control.length > TAPROOT_CONTROL_MAX_SIZE ||
               (control.length - TAPROOT_CONTROL_BASE_SIZE) % TAPROOT_CONTROL_NODE_SIZE != 0 then
              false
            else
              (control.drop 1).take 32 != NUMS_H
        else true
      if !controlOk then none
      else
        match solutions with
        | xonly :: _ =>
          if isValidXOnlyPubKey xonly then some (.xonly xonly) else none
        | [] => none
  | .witnessV0Keyhash =>
    match txin.scriptWitness.getLast? with
    | none => none
    | some key =>
      if isValidCompressedPubKey key then some (.compressed key) else none
  | .pubkeyhash =>
    match solutions with
    | pkh :: _ =>
      match scanP2PKHScriptSig txin.scriptSig pkh with
      | none => none
      | some key => some (.compressed key)
    | [] => none
  | .scripthash =>
    match Verify.evalScript [] txin.scriptSig (Verify.VerifyFlags.ofUInt64 0) dummyChecker .base {} with
    | .error _ => none
    | .ok (stack, _) =>
      match stack with
      | [] => none
      | redeem :: _ =>
        let (redeemType, _) := Solver.solver redeem
        if redeemType != .witnessV0Keyhash then none
        else
          match txin.scriptWitness.getLast? with
          | none => none
          | some key =>
            if isValidCompressedPubKey key then some (.compressed key) else none
  | _ => none

def lookupCoin (coins : List (OutPoint × Coin)) (op : OutPoint) : Option Coin :=
  match coins with
  | [] => none
  | (k, c) :: rest => if k == op then some c else lookupCoin rest op

def collectPrevoutsAux
    (coins : List (OutPoint × Coin))
    (plainAcc : List (List UInt8))
    (taprootAcc : List (List UInt8))
    (outpointsAcc : List OutPoint) :
    List TxIn → Except PrevoutsSummaryError (List (List UInt8) × List (List UInt8) × List OutPoint)
  | [] => .ok (plainAcc.reverse, taprootAcc.reverse, outpointsAcc.reverse)
  | txin :: rest =>
    match lookupCoin coins txin.prevout with
    | none => .error .missingCoin
    | some coin =>
      match Bytes.isWitnessProgram coin.scriptPubKey with
      | some (wv, _) =>
        if wv > 1 then .error .notEligible
        else
          let (plainAcc', taprootAcc') :=
            match getPubKeyFromInput txin coin.scriptPubKey with
            | none => (plainAcc, taprootAcc)
            | some (.compressed pk) => (pk :: plainAcc, taprootAcc)
            | some (.xonly pk) => (plainAcc, pk :: taprootAcc)
          collectPrevoutsAux coins plainAcc' taprootAcc' (txin.prevout :: outpointsAcc) rest
      | none =>
        let (plainAcc', taprootAcc') :=
          match getPubKeyFromInput txin coin.scriptPubKey with
          | none => (plainAcc, taprootAcc)
          | some (.compressed pk) => (pk :: plainAcc, taprootAcc)
          | some (.xonly pk) => (plainAcc, pk :: taprootAcc)
        collectPrevoutsAux coins plainAcc' taprootAcc' (txin.prevout :: outpointsAcc) rest

def getSilentPaymentsPrevoutsSummary
    (vin : List TxIn)
    (coins : List (OutPoint × Coin)) : Except PrevoutsSummaryError PrevoutsSummary := do
  let (plainPubkeys, taprootPubkeys, outpoints) ← collectPrevoutsAux coins [] [] [] vin
  if plainPubkeys.length + taprootPubkeys.length == 0 then
    .error .notEligible
  else
    match smallestOutpoint outpoints with
    | none => .error .notEligible
    | some smallestOp =>
      match createInputPubkeysTweak plainPubkeys taprootPubkeys smallestOp with
      | none => .error .notEligible
      | some summary => .ok summary

end Bip352
