import Common.Bytes
import Common.SigOps
import TxCheck.Core

open TxCheck

namespace TxVerify

def isFinalTx (tx : Transaction) (blockHeight : Int) (blockTime : Int) : Bool :=
  if tx.lockTime == 0 then
    true
  else
    let lt : Int := tx.lockTime.toNat
    let bound : Int := if lt < LOCKTIME_THRESHOLD then blockHeight else blockTime
    if lt < bound then
      true
    else
      tx.vin.all (fun inp => inp.sequence == SEQUENCE_FINAL)

structure SeqLocks where
  minHeight : Int
  minTime : Int
  deriving Repr, DecidableEq

def insertSortedInt (x : Int) (xs : List Int) : List Int :=
  match xs with
  | [] => [x]
  | y :: ys =>
    if x ≤ y then x :: y :: ys
    else y :: insertSortedInt x ys

def sortInts (xs : List Int) : List Int :=
  match xs with
  | [] => []
  | x :: rest => insertSortedInt x (sortInts rest)

def medianTimePast (blockTimes : Array Int) (height : Int) : Int :=
  let h : Nat := if height < 0 then 0 else height.toNat
  let count : Nat := min 11 (h + 1)
  let rec collect (i : Nat) (acc : List Int) : List Int :=
    match i with
    | 0 => acc
    | k + 1 =>
      let idx := h - k
      let t := blockTimes.getD idx 0
      collect k (t :: acc)
  let sorted := sortInts (collect count [])
  sorted.getD (sorted.length / 2) 0

def calculateSequenceLocksAux (vin : List TxIn) (prevHeights : List Int)
    (getMtp : Int → Int) (minHeight : Int) (minTime : Int) : SeqLocks :=
  match vin, prevHeights with
  | [], _ => ⟨minHeight, minTime⟩
  | _, [] => ⟨minHeight, minTime⟩
  | inp :: restIn, coinHeight :: restH =>
    if (inp.sequence &&& SEQUENCE_LOCKTIME_DISABLE_FLAG) != 0 then
      calculateSequenceLocksAux restIn restH getMtp minHeight minTime
    else if (inp.sequence &&& SEQUENCE_LOCKTIME_TYPE_FLAG) != 0 then
      let ancHeight := if coinHeight - 1 < 0 then 0 else coinHeight - 1
      let coinTime := getMtp ancHeight
      let relTime : Int := ((inp.sequence &&& SEQUENCE_LOCKTIME_MASK).toNat <<< SEQUENCE_LOCKTIME_GRANULARITY)
      let cand := coinTime + relTime - 1
      let minTime' := if minTime < cand then cand else minTime
      calculateSequenceLocksAux restIn restH getMtp minHeight minTime'
    else
      let relHeight : Int := (inp.sequence &&& SEQUENCE_LOCKTIME_MASK).toNat
      let cand := coinHeight + relHeight - 1
      let minHeight' := if minHeight < cand then cand else minHeight
      calculateSequenceLocksAux restIn restH getMtp minHeight' minTime

def calculateSequenceLocks (tx : Transaction) (flags : UInt32)
    (prevHeights : List Int) (getMtp : Int → Int) : SeqLocks :=
  let enforceBIP68 := tx.version.toNat ≥ 2 && (flags &&& LOCKTIME_VERIFY_SEQUENCE) != 0
  if !enforceBIP68 then
    ⟨-1, -1⟩
  else
    calculateSequenceLocksAux tx.vin prevHeights getMtp (-1) (-1)

def evaluateSequenceLocks (blockHeight : Int) (prevBlockMtp : Int) (locks : SeqLocks) : Bool :=
  !(locks.minHeight ≥ blockHeight || locks.minTime ≥ prevBlockMtp)

def sequenceLocks (tx : Transaction) (flags : UInt32) (prevHeights : List Int)
    (blockHeight : Int) (prevBlockMtp : Int) (getMtp : Int → Int) : Bool :=
  evaluateSequenceLocks blockHeight prevBlockMtp
    (calculateSequenceLocks tx flags prevHeights getMtp)

def getSigOpCount (script : ByteArray) (fAccurate : Bool) : Nat :=
  SigOps.getSigOpCount fAccurate script.toList

def isPayToScriptHash (script : ByteArray) : Bool :=
  Bytes.isPayToScriptHash script.toList

def getP2SHScriptSigOpCount (scriptPubKey : ByteArray) (scriptSig : ByteArray) : Nat :=
  SigOps.getP2SHScriptSigOpCount scriptPubKey.toList scriptSig.toList

def hasP2SHFlag (flags : UInt64) : Bool :=
  (flags &&& SCRIPT_VERIFY_P2SH) != 0

def hasWitnessFlag (flags : UInt64) : Bool :=
  (flags &&& SCRIPT_VERIFY_WITNESS) != 0

def countWitnessSigOpsRaw (scriptSig : ByteArray) (scriptPubKey : ByteArray)
    (witness : List ByteArray) : Nat :=
  SigOps.countWitnessSigOpsRaw scriptSig.toList scriptPubKey.toList (witness.map ByteArray.toList)

def countWitnessSigOps (scriptSig : ByteArray) (scriptPubKey : ByteArray)
    (witness : List ByteArray) (flags : UInt64) : Nat :=
  SigOps.countWitnessSigOpsIf (hasWitnessFlag flags) scriptSig.toList scriptPubKey.toList
    (witness.map ByteArray.toList)

def getLegacySigOpCount (tx : Transaction) : Nat :=
  SigOps.legacySigOpCount (tx.vin.map (fun inp => inp.scriptSig.toList))
    (tx.vout.map (fun out => out.scriptPubKey.toList))

def sumP2SHVin (vin : List TxIn) (coins : OutPoint → Option Coin) : Nat :=
  match vin with
  | [] => 0
  | inp :: rest =>
    let cur :=
      match coins inp.prevout with
      | none => 0
      | some coin =>
        if !coin.isSpent && isPayToScriptHash coin.out.scriptPubKey then
          getP2SHScriptSigOpCount coin.out.scriptPubKey inp.scriptSig
        else
          0
    cur + sumP2SHVin rest coins

def getP2SHSigOpCount (tx : Transaction) (coins : OutPoint → Option Coin) : Nat :=
  if tx.isCoinBase then 0
  else sumP2SHVin tx.vin coins

def sumWitnessVinRaw (vin : List TxIn) (coins : OutPoint → Option Coin) : Nat :=
  match vin with
  | [] => 0
  | inp :: rest =>
    let cur :=
      match coins inp.prevout with
      | none => 0
      | some coin =>
        if !coin.isSpent then
          countWitnessSigOpsRaw inp.scriptSig coin.out.scriptPubKey inp.witness
        else
          0
    cur + sumWitnessVinRaw rest coins

def sumWitnessVin (vin : List TxIn) (coins : OutPoint → Option Coin) (flags : UInt64) : Nat :=
  match vin with
  | [] => 0
  | inp :: rest =>
    let cur :=
      match coins inp.prevout with
      | none => 0
      | some coin =>
        if !coin.isSpent then
          countWitnessSigOps inp.scriptSig coin.out.scriptPubKey inp.witness flags
        else
          0
    cur + sumWitnessVin rest coins flags

def getTransactionSigOpCost (tx : Transaction) (coins : OutPoint → Option Coin) (flags : UInt64) : Nat :=
  SigOps.txSigOpCost tx.isCoinBase (hasP2SHFlag flags)
    (getLegacySigOpCount tx) (getP2SHSigOpCount tx coins) (sumWitnessVin tx.vin coins flags)

def lookupCoin (entries : List (OutPoint × Coin)) (op : OutPoint) : Option Coin :=
  match entries with
  | [] => none
  | (k, v) :: rest => if k == op then some v else lookupCoin rest op

def haveCoin (coins : OutPoint → Option Coin) (op : OutPoint) : Bool :=
  match coins op with
  | some c => !c.isSpent
  | none => false

def haveInputs (coins : OutPoint → Option Coin) (tx : Transaction) : Bool :=
  if tx.isCoinBase then true
  else tx.vin.all (fun inp => haveCoin coins inp.prevout)

inductive CheckTxInputsError where
  | missingOrSpent
  | prematureSpend
  | inputValuesOutOfRange
  | voutOutOfRange
  | inBelowOut
  | feeOutOfRange
  deriving Repr, DecidableEq

inductive CheckTxInputsResult where
  | ok (fee : Int)
  | err (e : CheckTxInputsError)
  deriving Repr, DecidableEq

def getValueOutAux (vout : List TxOut) (acc : Int) : Option Int :=
  match vout with
  | [] => some acc
  | out :: rest =>
    if !moneyRange out.value || !moneyRange (acc + out.value) then
      none
    else
      getValueOutAux rest (acc + out.value)

def getValueOutOpt (vout : List TxOut) : Option Int :=
  getValueOutAux vout 0

def checkTxInputsLoop (vin : List TxIn) (coins : OutPoint → Option Coin)
    (spendHeight : Int) (acc : Int) : Sum CheckTxInputsError Int :=
  match vin with
  | [] => .inr acc
  | inp :: rest =>
    match coins inp.prevout with
    | none => .inl .missingOrSpent
    | some coin =>
      if coin.isSpent then
        .inl .missingOrSpent
      else if coin.isCoinBase && spendHeight - coin.height < COINBASE_MATURITY then
        .inl .prematureSpend
      else
        let acc' := acc + coin.out.value
        if !moneyRange coin.out.value || !moneyRange acc' then
          .inl .inputValuesOutOfRange
        else
          checkTxInputsLoop rest coins spendHeight acc'

def checkTxInputs (tx : Transaction) (coins : OutPoint → Option Coin)
    (spendHeight : Int) : CheckTxInputsResult :=
  if !haveInputs coins tx then
    .err .missingOrSpent
  else
    match checkTxInputsLoop tx.vin coins spendHeight 0 with
    | .inl e => .err e
    | .inr valueIn =>
      match getValueOutOpt tx.vout with
      | none => .err .voutOutOfRange
      | some valueOut =>
        if valueIn < valueOut then
          .err .inBelowOut
        else
          let fee := valueIn - valueOut
          if !moneyRange fee then
            .err .feeOutOfRange
          else
            .ok fee

def sumVinCoins (vin : List TxIn) (coins : OutPoint → Option Coin) : Int :=
  match vin with
  | [] => 0
  | inp :: rest =>
    let v := match coins inp.prevout with
      | some c => c.out.value
      | none => 0
    v + sumVinCoins rest coins

def haveInputsSteps (coins : OutPoint → Option Coin) (tx : Transaction) : Bool × Nat :=
  if tx.isCoinBase then
    (true, 1)
  else
    let rec go (vin : List TxIn) : Bool × Nat :=
      match vin with
      | [] => (true, 0)
      | inp :: rest =>
        if !haveCoin coins inp.prevout then
          (false, 1)
        else
          let (ok, s) := go rest
          (ok, s + 1)
    go tx.vin

def checkTxInputsLoopSteps (vin : List TxIn) (coins : OutPoint → Option Coin)
    (spendHeight : Int) (acc : Int) : Sum CheckTxInputsError Int × Nat :=
  match vin with
  | [] => (.inr acc, 0)
  | inp :: rest =>
    match coins inp.prevout with
    | none => (.inl .missingOrSpent, 1)
    | some coin =>
      if coin.isSpent then
        (.inl .missingOrSpent, 1)
      else if coin.isCoinBase && spendHeight - coin.height < COINBASE_MATURITY then
        (.inl .prematureSpend, 1)
      else
        let acc' := acc + coin.out.value
        if !moneyRange coin.out.value || !moneyRange acc' then
          (.inl .inputValuesOutOfRange, 1)
        else
          let (r, s) := checkTxInputsLoopSteps rest coins spendHeight acc'
          (r, s + 1)

def getValueOutSteps (vout : List TxOut) (acc : Int) : Option Int × Nat :=
  match vout with
  | [] => (some acc, 0)
  | out :: rest =>
    if !moneyRange out.value || !moneyRange (acc + out.value) then
      (none, 1)
    else
      let (r, s) := getValueOutSteps rest (acc + out.value)
      (r, s + 1)

def checkTxInputsWithSteps (tx : Transaction) (coins : OutPoint → Option Coin)
    (spendHeight : Int) : CheckTxInputsResult × Nat :=
  let (hasIn, hs) := haveInputsSteps coins tx
  if !hasIn then
    (.err .missingOrSpent, hs + 1)
  else
    let (lr, ls) := checkTxInputsLoopSteps tx.vin coins spendHeight 0
    match lr with
    | .inl e => (.err e, hs + ls + 1)
    | .inr valueIn =>
      let (vr, vs) := getValueOutSteps tx.vout 0
      match vr with
      | none => (.err .voutOutOfRange, hs + ls + vs + 2)
      | some valueOut =>
        if valueIn < valueOut then
          (.err .inBelowOut, hs + ls + vs + 2)
        else
          let fee := valueIn - valueOut
          if !moneyRange fee then
            (.err .feeOutOfRange, hs + ls + vs + 2)
          else
            (.ok fee, hs + ls + vs + 2)

end TxVerify
