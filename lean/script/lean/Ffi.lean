import Common.Bytes
import Ripemd160Sha1
import ScriptNum
import Timelock
import SigHash
import Secp256k1
import Verify
import SigOps
import SigCache
import Solver
import Sign
import Descriptor
import Cost
import ScriptCost.Core
import ScriptCost.Unserialize
import ScriptCost.OpSuite
import Common.Wire

open Wire
open Bytes Sha256 ScriptNum Timelock SigHash Secp256k1 Verify SigOps SigCache Solver Sign Descriptor Cost ScriptCost

namespace Ffi

def _root_.Wire.Wr.optBytes (w : Wr) (o : Option (List UInt8)) : Wr :=
  match o with
  | none => w.u64 0
  | some v => (w.u64 1).lenList64 v

def bytesToAscii (bs : List UInt8) : String :=
  String.ofList (bs.map fun b => Char.ofNat b.toNat)

def asciiToBytes (s : String) : List UInt8 :=
  s.toList.map fun c => UInt8.ofNat c.toNat

def doScriptNum (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (vch1, r) := r.lenList64
  let (vch2, r) := r.lenList64
  let (rawU64, r) := r.u64
  let (reqMinU, r) := r.u64
  let (maxNU, _) := r.u64
  let reqMin := reqMinU != 0
  let rawInt : Int := (Int64.ofUInt64 rawU64).toInt
  let mut w := Wr.mk ByteArray.empty
  match ScriptNum.decode vch1 reqMin 4 with
  | none =>
    w := w.u64 0
    w := w.u64 0
    w := w.u64 0
  | some v =>
    w := w.u64 1
    w := w.u64 (Int64.ofInt v).toUInt64
    w := w.u64 (Int64.ofInt (ScriptNum.getInt v)).toUInt64
  match ScriptNum.decode vch1 reqMin maxNU.toNat with
  | none =>
    w := w.u64 0
    w := w.u64 0
  | some v =>
    w := w.u64 1
    w := w.u64 (Int64.ofInt v).toUInt64
  w := w.lenList64 (ScriptNum.serialize rawInt)
  w := w.optBytes (ScriptNum.op1Add vch1 reqMin)
  w := w.optBytes (ScriptNum.op1Sub vch1 reqMin)
  w := w.optBytes (ScriptNum.opNegate vch1 reqMin)
  w := w.optBytes (ScriptNum.opAbs vch1 reqMin)
  w := w.optBytes (ScriptNum.opAdd vch1 vch2 reqMin)
  w := w.optBytes (ScriptNum.opSub vch1 vch2 reqMin)
  return w

def tlErrToScriptErr : TimelockErr → ScriptError
  | .ok => .ok
  | .invalidStackOp => .invalidStackOperation
  | .scriptNum => .scriptNum
  | .negativeLocktime => .negativeLocktime
  | .unsatisfiedLocktime => .unsatisfiedLocktime

def doTimelock (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (txVerU, r) := r.u64
  let (txLTU, r) := r.u64
  let (txSeqU, r) := r.u64
  let (flagsU, r) := r.u64
  let (stackBotTop, r) := r.list64 Rd.lenList64
  let (directU64, _) := r.u64
  let txVer := txVerU.toUInt32
  let txLT := txLTU.toUInt32
  let txSeq := txSeqU.toUInt32
  let directInt : Int := (Int64.ofUInt64 directU64).toInt
  let vf := VerifyFlags.ofUInt64 flagsU
  let tlf : TimelockFlags :=
    { cltv := vf.checkLockTimeVerify
      csv := vf.checkSequenceVerify
      minimalData := vf.minimalData
      discourageUpgradableNops := vf.discourageUpgradableNops }
  let cltvOk := Timelock.checkLockTime txLT txSeq directInt
  let csvOk := Timelock.checkSequence txVer txSeq directInt
  let (cltvErr, cltvStk) := Timelock.evalCLTV stackBotTop tlf txLT txSeq
  let (csvErr, csvStk) := Timelock.evalCSV stackBotTop tlf txVer txSeq
  let mut w := Wr.mk ByteArray.empty
  w := w.u64 (if cltvOk then 1 else 0)
  w := w.u64 (if csvOk then 1 else 0)
  w := w.u64 (UInt64.ofNat (tlErrToScriptErr cltvErr).toNat)
  w := w.u64 (UInt64.ofNat cltvStk.length)
  w := w.u64 (UInt64.ofNat (tlErrToScriptErr csvErr).toNat)
  w := w.u64 (UInt64.ofNat csvStk.length)
  return w

def readTx (r : Rd) : Tx × Rd := Id.run do
  let (verU, r) := r.u64
  let (ltU, r) := r.u64
  let (nIn, r0) := r.u64
  let mut r := r0
  let mut vin : Array TxIn := #[]
  for _ in [0:nIn.toNat] do
    let (h, r1) := r.rawList 32
    let (n, r1) := r1.u64
    let (ss, r1) := r1.lenList64
    let (seq, r1) := r1.u64
    let (wit, r1) := r1.list64 Rd.lenList64
    vin := vin.push ⟨⟨h, n.toUInt32⟩, ss, seq.toUInt32, wit⟩
    r := r1
  let (nOut, r1) := r.u64
  r := r1
  let mut vout : Array TxOut := #[]
  for _ in [0:nOut.toNat] do
    let (valU, r2) := r.u64
    let (spk, r2) := r2.lenList64
    vout := vout.push ⟨Int64.ofUInt64 valU, spk⟩
    r := r2
  return (⟨verU.toUInt32, vin.toList, vout.toList, ltU.toUInt32⟩, r)

def readTxOuts (r : Rd) : List TxOut × Rd := Id.run do
  let (n, r0) := r.u64
  let mut r := r0
  let mut acc : Array TxOut := #[]
  for _ in [0:n.toNat] do
    let (valU, r1) := r.u64
    let (spk, r1) := r1.lenList64
    acc := acc.push ⟨Int64.ofUInt64 valU, spk⟩
    r := r1
  return (acc.toList, r)

def doSigHash (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (mode, r) := r.u64
  if mode == 2 then
    let (script, r) := r.lenList64
    let (sub, _) := r.lenList64
    let (found, res) := Bytes.findAndDelete script sub
    return ((Wr.mk ByteArray.empty).u64 (UInt64.ofNat found)).lenList64 res
  else
    let (tx, r) := readTx r
    let (spent, r) := readTxOuts r
    let (forceU, r) := r.u64
    let (usePreU, r) := r.u64
    let (nInU, r) := r.u64
    let (amtU, r) := r.u64
    let pre := PrecomputedTxData.init tx spent (forceU != 0)
    let optPre := if usePreU != 0 then some pre else none
    if mode == 0 then
      let (svU, r) := r.u64
      let sv : SigVersion := if svU == 1 then .witnessV0 else .base
      let (nq, r0) := r.u64
      let mut r := r0
      let mut qs : Array (List UInt8 × Int32) := #[]
      for _ in [0:nq.toNat] do
        let (sc, r1) := r.lenList64
        let (htU, r1) := r1.u64
        qs := qs.push (sc, Int32.ofInt (Int64.ofUInt64 htU).toInt)
        r := r1
      let uncached := SigHash.runUncachedSeq tx nInU.toNat (Int64.ofUInt64 amtU) sv optPre qs.toList
      let cached := SigHash.runCachedSeq tx nInU.toNat (Int64.ofUInt64 amtU) sv optPre SigHashCache.empty qs.toList
      let mut w := Wr.mk ByteArray.empty
      for d in uncached do
        w := w.lenList64 d
      for d in cached do
        w := w.lenList64 d
      return w
    else
      let (svU, r) := r.u64
      let sv : SigVersion := if svU == 3 then .tapscript else .taproot
      let (annexPresU, r) := r.u64
      let (annexData, r) := r.lenList64
      let (leafVerU, r) := r.u64
      let (leafScript, r) := r.lenList64
      let (csepU, r) := r.u64
      let (sigBytes, r) := r.lenList64
      let (directHtU, r) := r.u64
      let (ctrl, _) := r.lenList64
      let tapleafHash := SigHash.computeTapleafHash leafVerU.toUInt8 leafScript
      let annexHash := Sha256.sha256 (Bytes.serBytes annexData)
      let ed : ExecData :=
        { tapleafHashInit := sv == .tapscript
          tapleafHash := tapleafHash
          codeseparatorPosInit := sv == .tapscript
          codeseparatorPos := csepU.toUInt32
          annexInit := true
          annexPresent := annexPresU != 0
          annexHash := annexHash }
      let mut w := Wr.mk ByteArray.empty
      w := w.lenList64 tapleafHash
      if ctrl.length ≥ 33 && ctrl.length ≤ 33 + 32 * 128 && (ctrl.length - 33) % 32 == 0 then
        w := w.optBytes (some (SigHash.computeTaprootMerkleRoot ctrl tapleafHash))
      else
        w := w.optBytes none
      match SigHash.signatureHashSchnorr ed tx nInU.toNat directHtU.toUInt8 sv pre with
      | none => w := w.optBytes none
      | some (h, _) => w := w.optBytes (some h)
      let checker := transactionChecker (fun _ _ _ => false) (fun _ _ _ => true) tx nInU.toNat
        (Int64.ofUInt64 amtU) (some pre)
      match checker.checkSchnorr sigBytes (List.replicate 32 0x02) sv ed with
      | .error e =>
        w := w.u64 (UInt64.ofNat e.toNat)
        w := w.optBytes none
      | .ok _ =>
        match SigHash.parseSchnorrSig sigBytes with
        | .ok _ ht =>
          match SigHash.signatureHashSchnorr ed tx nInU.toNat ht sv pre with
          | some (h, _) =>
            w := w.u64 0
            w := w.optBytes (some h)
          | none =>
            w := w.u64 0
            w := w.optBytes none
        | _ =>
          w := w.u64 0
          w := w.optBytes none
      return w

def stubVerify (mode : UInt64) : List UInt8 → List UInt8 → List UInt8 → Bool := fun _ _ sh =>
  if mode == 0 then false
  else if mode == 1 then true
  else (sh.headD 0 &&& 1) == 0

def verifyStubTx (txVer txLT txSeq : UInt32) : Tx :=
  ⟨txVer, [⟨⟨1 :: List.replicate 31 0, 0⟩, [], txSeq, []⟩], [⟨1000, []⟩], txLT⟩

def doVerify (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (scriptSig, r) := r.lenList64
  let (scriptPubKey, r) := r.lenList64
  let (witness, r) := r.list64 Rd.lenList64
  let (flagsU, r) := r.u64
  let (txVerU, r) := r.u64
  let (txLTU, r) := r.u64
  let (txSeqU, r) := r.u64
  let (ecdsaMode, r) := r.u64
  let (schnorrMode, _) := r.u64
  let flags := VerifyFlags.ofUInt64 flagsU
  let tx := verifyStubTx txVerU.toUInt32 txLTU.toUInt32 txSeqU.toUInt32
  let pre := PrecomputedTxData.init tx [⟨1000, scriptPubKey⟩] true
  let checker := transactionChecker (stubVerify ecdsaMode) (stubVerify schnorrMode) tx 0 1000 (some pre)
  let res := Verify.verifyScript scriptSig scriptPubKey witness flags checker
  let mut w := Wr.mk ByteArray.empty
  match res with
  | .ok () =>
    w := w.u64 1
    w := w.u64 0
  | .error e =>
    w := w.u64 0
    w := w.u64 (UInt64.ofNat e.toNat)
  return w

def doVerifyE2E (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (tx, r) := readTx r
  let (spent, r) := readTxOuts r
  let (nInU, r) := r.u64
  let (amtU, r) := r.u64
  let (flagsU, r) := r.u64
  let (usePreU, _) := r.u64
  let nIn := nInU.toNat
  let amount := Int64.ofUInt64 amtU
  let flags := VerifyFlags.ofUInt64 flagsU
  let txdata : Option PrecomputedTxData :=
    if usePreU != 0 then some (PrecomputedTxData.init tx spent true) else none
  let scriptSig := match tx.vin[nIn]? with | some ti => ti.scriptSig | none => []
  let witness := match tx.vin[nIn]? with | some ti => ti.scriptWitness | none => []
  let scriptPubKey := match spent[nIn]? with | some so => so.scriptPubKey | none => []
  let res := Verify.verifyScriptReal tx nIn amount txdata scriptSig scriptPubKey witness flags
  let mut w := Wr.mk ByteArray.empty
  match res with
  | .ok () =>
    w := w.u64 1
    w := w.u64 0
  | .error e =>
    w := w.u64 0
    w := w.u64 (UInt64.ofNat e.toNat)
  return w

def doSigOps (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (mode, r) := r.u64
  let mut w := Wr.mk ByteArray.empty
  if mode == 0 then
    let (ss, r) := r.lenList64
    let (spk, r) := r.lenList64
    let (wit, r) := r.list64 Rd.lenList64
    let (flagsU, _) := r.u64
    let flags := VerifyFlags.ofUInt64 flagsU
    w := w.u64 (UInt64.ofNat (SigOps.getSigOpCount false spk))
    w := w.u64 (UInt64.ofNat (SigOps.getSigOpCount true spk))
    w := w.u64 (UInt64.ofNat (SigOps.getP2SHScriptSigOpCount spk ss))
    w := w.u64 (UInt64.ofNat (SigOps.countWitnessSigOps ss spk wit flags))
    return w
  else
    let (tx, r) := readTx r
    let (spent, r) := readTxOuts r
    let (flagsU, _) := r.u64
    let flags := VerifyFlags.ofUInt64 flagsU
    w := w.u64 (UInt64.ofNat (SigOps.getLegacySigOpCount tx))
    w := w.u64 (UInt64.ofNat (SigOps.getP2SHSigOpCount tx spent))
    w := w.u64 (UInt64.ofNat (SigOps.getTransactionSigOpCost tx spent flags))
    return w

def doSigCache (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (tx, r) := readTx r
  let (spent, r) := readTxOuts r
  let (nInU, r) := r.u64
  let (amtU, r) := r.u64
  let (nStepsU, r0) := r.u64
  let nIn := nInU.toNat
  let amount := Int64.ofUInt64 amtU
  let pre := PrecomputedTxData.init tx spent true
  let mut r := r0
  let mut sc := SignatureCache.empty (List.replicate 32 0x42)
  let mut shc := SigHashCache.empty
  let mut w := Wr.mk ByteArray.empty
  for _ in [0:nStepsU.toNat] do
    let (kind, r1) := r.u64
    let (storeU, r1) := r1.u64
    let store := storeU != 0
    if kind == 0 then
      let (sig, r2) := r1.lenList64
      let (pk, r2) := r2.lenList64
      let (scriptCode, r2) := r2.lenList64
      let (svU, r2) := r2.u64
      let sv : SigVersion := if svU == 1 then .witnessV0 else .base
      let (ok, shc', sc') := SigCache.checkECDSACachedWithSigHash tx nIn amount (some pre) store shc sc sig pk scriptCode sv
      shc := shc'
      sc := sc'
      let inCache :=
        if !SigCache.validPubKeySize pk || sig.isEmpty then false
        else
          let ht : Int32 := Int32.ofInt (sig.getLastD 0).toNat
          let sh := signatureHashUncached scriptCode tx nIn ht amount sv (some pre)
          sc.contains (SigCache.computeEntryECDSA sc.nonce sh sig.dropLast pk)
      w := w.u64 (if ok then 1 else 0)
      w := w.u64 (if inCache then 1 else 0)
      r := r2
    else
      let (sig, r2) := r1.lenList64
      let (pk, r2) := r2.lenList64
      let (svU, r2) := r2.u64
      let (leafHash, r2) := r2.lenList64
      let sv : SigVersion := if svU == 3 then .tapscript else .taproot
      let ed : ExecData :=
        { tapleafHashInit := sv == .tapscript
          tapleafHash := leafHash
          codeseparatorPosInit := sv == .tapscript
          codeseparatorPos := 0xffffffff
          annexInit := true
          annexPresent := false }
      let (res, sc') := SigCache.checkSchnorrCached tx nIn (some pre) store sc sig pk sv ed
      sc := sc'
      let ok := match res with | .ok _ => true | .error _ => false
      let inCache :=
        match parseSchnorrSig sig with
        | .ok sig64 ht =>
          match signatureHashSchnorr ed tx nIn ht sv pre with
          | some (sh, _) => sc.contains (SigCache.computeEntrySchnorr sc.nonce sh sig64 pk)
          | none => false
        | _ => false
      w := w.u64 (if ok then 1 else 0)
      w := w.u64 (if inCache then 1 else 0)
      r := r2
  return w

def doSolver (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (mode, r) := r.u64
  let mut w := Wr.mk ByteArray.empty
  if mode == 0 then
    let (sc, _) := r.lenList64
    let (t, sols) := Solver.solver sc
    w := w.u64 (UInt64.ofNat t.toNat)
    w := w.list64 Wr.lenList64 sols
    match Solver.matchMultiA sc with
    | none => w := w.u64 0
    | some (thres, ks) =>
      w := w.u64 1
      w := w.u64 (UInt64.ofNat thres)
      w := w.list64 Wr.lenList64 ks
    return w
  else
    let (dk, r) := r.u64
    let (arg1, r) := r.lenList64
    let (arg2, r) := r.u64
    let (keys, _) := r.list64 Rd.lenList64
    let spk :=
      if dk == 0 then Solver.getScriptForDestination (.pkHash arg1)
      else if dk == 1 then Solver.getScriptForDestination (.scriptHash arg1)
      else if dk == 2 then Solver.getScriptForDestination (.witnessV0KeyHash arg1)
      else if dk == 3 then Solver.getScriptForDestination (.witnessV0ScriptHash arg1)
      else if dk == 4 then Solver.getScriptForDestination (.witnessV1Taproot arg1)
      else if dk == 5 then Solver.getScriptForDestination .payToAnchor
      else if dk == 6 then Solver.getScriptForRawPubKey arg1
      else if dk == 7 then Solver.getScriptForMultisig arg2.toNat keys
      else Solver.getScriptForDestination (.witnessUnknown arg2.toNat arg1)
    let (t, sols) := Solver.solver spk
    w := w.lenList64 spk
    w := w.u64 (UInt64.ofNat t.toNat)
    w := w.list64 Wr.lenList64 sols
    return w

def readSigMap (r : Rd) : List (List UInt8 × List UInt8 × List UInt8) × Rd := Id.run do
  let (n, r0) := r.u64
  let mut r := r0
  let mut acc : Array (List UInt8 × List UInt8 × List UInt8) := #[]
  for _ in [0:n.toNat] do
    let (pk, r1) := r.lenList64
    let (sig, r1) := r1.lenList64
    acc := acc.push (hash160 pk, pk, sig)
    r := r1
  return (acc.toList, r)

def bytesLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else bytesLt as bs

def insertSigEntry (e : List UInt8 × List UInt8 × List UInt8) :
    List (List UInt8 × List UInt8 × List UInt8) → List (List UInt8 × List UInt8 × List UInt8)
  | [] => [e]
  | x :: xs => if bytesLt e.1 x.1 then e :: x :: xs else x :: insertSigEntry e xs

def sortSigEntries (es : List (List UInt8 × List UInt8 × List UInt8)) :
    List (List UInt8 × List UInt8 × List UInt8) :=
  es.foldl (fun acc e => insertSigEntry e acc) []

def dummyCreator : SignatureCreator :=
  { checker :=
      { checkECDSA := fun sig _ _ _ => !sig.isEmpty
        checkLowS := Secp256k1.checkLowS
        checkSchnorr := fun sig _ _ ed => if !sig.isEmpty then .ok ed else .error .schnorrSig
        checkLockTime := fun _ => true
        checkSequence := fun _ => true
        verifyTaprootCommitment := Secp256k1.verifyTaprootCommitment }
    createSig := fun _ _ _ =>
      let rPart := (0x01 : UInt8) :: List.replicate 31 0x00
      let sPart := (0x01 : UInt8) :: List.replicate 31 0x00
      some ([0x30, 0x44, 0x02, 0x20] ++ rPart ++ [0x02, 0x20] ++ sPart ++ [0x01])
    createSchnorrSig := fun _ _ _ _ => some (List.replicate 64 0x00) }

def writeExtracted (w0 : Wr) (ex : Sign.SignatureData) : Wr := Id.run do
  let mut w := w0
  w := w.u64 (if ex.complete then 1 else 0)
  w := w.lenList64 ex.redeemScript
  w := w.lenList64 ex.witnessScript
  let sigs := sortSigEntries ex.signatures
  w := w.u64 (UInt64.ofNat sigs.length)
  for (kid, pk, sig) in sigs do
    w := w.lenList64 kid
    w := w.lenList64 pk
    w := w.lenList64 sig
  return w

def doSign (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (mode, r) := r.u64
  let (tx, r) := readTx r
  let (spent, r) := readTxOuts r
  let (nInU, r) := r.u64
  let (amtU, r) := r.u64
  let (pks, r) := r.list64 Rd.lenList64
  let (scripts, r) := r.list64 Rd.lenList64
  let (sigsA, r) := readSigMap r
  let (sigsB, r) := readSigMap r
  let (trKpSig, r) := r.lenList64
  let (trIntKey, r) := r.lenList64
  let (trMroot, r) := r.lenList64
  let (trLeafScript, r) := r.lenList64
  let (trCtrl, r) := r.lenList64
  let (trLeafPk, r) := r.lenList64
  let (trLeafSig, _) := r.lenList64
  let nIn := nInU.toNat
  let amount := Int64.ofUInt64 amtU
  let pre := PrecomputedTxData.init tx spent true
  let spk := match spent[nIn]? with | some so => so.scriptPubKey | none => []
  let trData : TaprootSpendData :=
    { internalKey := trIntKey
      merkleRoot := trMroot
      scripts := if trLeafScript.isEmpty then [] else [(trLeafScript, 0xc0, [trCtrl])] }
  let provider : SigningProvider :=
    { getPubKey := fun kid => pks.find? (fun pk => hash160 pk == kid)
      getCScript := fun sid => scripts.find? (fun sc => hash160 sc == sid)
      getTaprootSpendData := fun _ => if trIntKey.isEmpty then none else some trData }
  let mut w := Wr.mk ByteArray.empty
  if mode == 0 then
    let creator : SignatureCreator :=
      { checker := realTransactionChecker tx nIn amount (some pre)
        createSig := fun _ _ _ => none
        createSchnorrSig := fun _ _ _ _ => none }
    let leafHash := computeTapleafHash 0xc0 trLeafScript
    let sdA : SignatureData :=
      { signatures := sigsA
        taprootKeyPathSig := trKpSig
        taprootScriptSigs := if trLeafSig.isEmpty then [] else [((trLeafPk, leafHash), trLeafSig)] }
    let sdB : SignatureData := { signatures := sigsB }
    let merged := Sign.mergeSignatureData sdA sdB
    let (ok, sdOut) := Sign.produceSignature provider creator spk merged
    w := w.u64 (if ok then 1 else 0)
    w := w.u64 (if sdOut.complete then 1 else 0)
    w := w.u64 (if sdOut.witness then 1 else 0)
    w := w.lenList64 sdOut.scriptSig
    w := w.list64 Wr.lenList64 sdOut.scriptWitness
    let ti0 := tx.vin.getD nIn ⟨⟨zero32, 0⟩, [], 0, []⟩
    let ti1 := Sign.updateInput ti0 sdOut
    let tx' : Tx := { tx with vin := tx.vin.set nIn ti1 }
    let ex := Sign.dataFromTransaction tx' nIn ⟨amount, spk⟩ none
    return writeExtracted w ex
  else if mode == 3 then
    let txout : TxOut := spent.getD nIn ⟨0, []⟩
    return writeExtracted w (Sign.dataFromTransaction tx nIn txout none)
  else if mode == 2 then
    let sd0 : SignatureData := { complete := true }
    let (ok, sdOut) := Sign.produceSignature provider dummyCreator spk sd0
    w := w.u64 (if ok then 1 else 0)
    w := w.u64 (if sdOut.complete then 1 else 0)
    w := w.u64 (if sdOut.witness then 1 else 0)
    w := w.lenList64 sdOut.scriptSig
    w := w.list64 Wr.lenList64 sdOut.scriptWitness
    return w
  else
    let sd0 : SignatureData := {}
    let (ok, sdOut) := Sign.produceSignature provider dummyCreator spk sd0
    w := w.u64 (if ok then 1 else 0)
    w := w.u64 (if sdOut.complete then 1 else 0)
    w := w.u64 (if sdOut.witness then 1 else 0)
    w := w.lenList64 sdOut.scriptSig
    w := w.list64 Wr.lenList64 sdOut.scriptWitness
    return w

def doDescriptor (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (mode, r) := r.u64
  let (sBytes, _) := r.lenList64
  let s := bytesToAscii sBytes
  let mut w := Wr.mk ByteArray.empty
  if mode == 0 then
    w := w.lenList64 (asciiToBytes (Descriptor.getDescriptorChecksum s))
    return w
  else
    match Descriptor.parseDescriptor s with
    | none =>
      w := w.u64 0
      return w
    | some d =>
      w := w.u64 1
      w := w.lenList64 (asciiToBytes (Descriptor.descToStringWithChecksum d))
      w := w.list64 Wr.lenList64 (Descriptor.expandDesc d)
      return w

def writeCostOut (res : Except ScriptError Unit) (cost : Cost) : Wr :=
  let (okU, errU) : UInt64 × UInt64 := match res with
    | .ok () => (1, 0)
    | .error e => (0, UInt64.ofNat e.toNat)
  let w := Wr.mk ByteArray.empty
  let w := w.u64 okU
  let w := w.u64 errU
  let w := w.u64 (UInt64.ofNat cost.steps)
  let w := w.u64 (UInt64.ofNat cost.sha256Bytes)
  let w := w.u64 (UInt64.ofNat cost.ecdsaChecks)
  let w := w.u64 (UInt64.ofNat cost.schnorrChecks)
  let w := w.u64 (UInt64.ofNat cost.findAndDeleteBytes)
  let w := w.u64 (UInt64.ofNat cost.curAllocBytes)
  let w := w.u64 (UInt64.ofNat cost.peakAllocBytes)
  let w := w.u64 (UInt64.ofNat cost.ripemd160Bytes)
  w.u64 (UInt64.ofNat cost.sha1Bytes)

def writeCostOutExt (res : Except ScriptError Unit) (cost : Cost) : Wr :=
  let w := writeCostOut res cost
  let w := w.u64 (UInt64.ofNat cost.tapTweaks)
  let w := w.u64 (UInt64.ofNat cost.pubkeyParses)
  let w := w.u64 (UInt64.ofNat cost.sha256Calls)
  let w := w.u64 (UInt64.ofNat cost.ripemd160Calls)
  let w := w.u64 (UInt64.ofNat cost.sha1Calls)
  w.u64 (UInt64.ofNat cost.stackCopyBytes)

def doCost (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (mode, r) := r.u64
  if mode == 0 || mode == 3 then
    let (tx, r) := readTx r
    let (spent, r) := readTxOuts r
    let (nInU, r) := r.u64
    let (amtU, r) := r.u64
    let (flagsU, r) := r.u64
    let (usePreU, _) := r.u64
    let nIn := nInU.toNat
    let amount := Int64.ofUInt64 amtU
    let flags := VerifyFlags.ofUInt64 flagsU
    let scriptSig := match tx.vin[nIn]? with | some ti => ti.scriptSig | none => []
    let witness := match tx.vin[nIn]? with | some ti => ti.scriptWitness | none => []
    let scriptPubKey := match spent[nIn]? with | some so => so.scriptPubKey | none => []
    let m : CostM (Except ScriptError Unit) := do
      let optPre ←
        if usePreU != 0 then do
          let pre ← precomputeTxDataCost tx spent false
          pure (some pre)
        else pure none
      verifyScriptRealCost tx nIn amount optPre scriptSig scriptPubKey witness flags
    let (res, c) := m Cost.zero
    return if mode == 3 then writeCostOutExt res c else writeCostOut res c
  else if mode == 1 || mode == 4 then
    let (tx, r) := readTx r
    let (spent, r) := readTxOuts r
    let (flagsU, _) := r.u64
    let flags := VerifyFlags.ofUInt64 flagsU
    let (res, c) := verifyTxCost tx spent flags Cost.zero
    return if mode == 4 then writeCostOutExt res c else writeCostOut res c
  else
    let (tx, _) := readTx r
    let (_, c) := unserializeTxCost tx Cost.zero
    return if mode == 5 then writeCostOutExt (.ok ()) c else writeCostOut (.ok ()) c

@[export lean_script_num]
def leanScriptNum (rec : ByteArray) : ByteArray :=
  (doScriptNum rec).b

@[export lean_timelock]
def leanTimelock (rec : ByteArray) : ByteArray :=
  (doTimelock rec).b

@[export lean_sighash]
def leanSigHash (rec : ByteArray) : ByteArray :=
  (doSigHash rec).b

@[export lean_verify]
def leanVerify (rec : ByteArray) : ByteArray :=
  (doVerify rec).b

@[export lean_verify_e2e]
def leanVerifyE2E (rec : ByteArray) : ByteArray :=
  (doVerifyE2E rec).b

@[export lean_sigops]
def leanSigOps (rec : ByteArray) : ByteArray :=
  (doSigOps rec).b

@[export lean_sigcache]
def leanSigCache (rec : ByteArray) : ByteArray :=
  (doSigCache rec).b

@[export lean_solver]
def leanSolver (rec : ByteArray) : ByteArray :=
  (doSolver rec).b

@[export lean_sign]
def leanSign (rec : ByteArray) : ByteArray :=
  (doSign rec).b

@[export lean_descriptor]
def leanDescriptor (rec : ByteArray) : ByteArray :=
  (doDescriptor rec).b

def doOpSuite (_rec : ByteArray) : Wr := Id.run do
  let evals := evalOpSuite ()
  let rep := checkOpSuiteCompleteness evals
  let mut w := Wr.mk ByteArray.empty
  w := w.u64 (if rep.ok then 1 else 0)
  w := w.u64 (UInt64.ofNat rep.totalBytes)
  w := w.u64 (UInt64.ofNat rep.coveredBytes)
  w := w.u64 (UInt64.ofNat rep.rejectedBytes)
  w := w.u64 (UInt64.ofNat rep.failedCaseCount)
  w := w.lenList64 rep.missingBytes
  w := w.list64 Wr.lenList64 (rep.failedCaseIds.map asciiToBytes)
  w := w.u64 (UInt64.ofNat evals.length)
  for ev in evals do
    let c := ev.item
    w := w.lenList64 (asciiToBytes c.caseId)
    w := w.u64 (UInt64.ofNat c.opByte.toNat)
    w := w.lenList64 (asciiToBytes c.group)
    w := w.lenList64 (asciiToBytes c.variant)
    w := w.u64 (UInt64.ofNat c.reps)
    w := w.u64 (sigVersionToU64 c.sigVersion)
    w := w.u64 c.flagsU64
    w := w.list64 Wr.lenList64 c.initStack
    w := w.lenList64 c.script
    let costBytes := (writeCostOutExt ev.result ev.cost).b.toList
    w := w.lenList64 costBytes
  return w

@[export lean_cost]
def leanCost (rec : ByteArray) : ByteArray :=
  (doCost rec).b

@[export lean_op_suite]
def leanOpSuite (rec : ByteArray) : ByteArray :=
  (doOpSuite rec).b

end Ffi
