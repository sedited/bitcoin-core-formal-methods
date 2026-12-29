import Common.CompactSize
import Common.Bytes

namespace TxCheck

def COIN : Int := 100000000

def MAX_MONEY : Int := 21000000 * COIN

def WITNESS_SCALE_FACTOR : Nat := 4

def MAX_BLOCK_WEIGHT : Nat := 4000000

def COINBASE_MATURITY : Int := 100

def LOCKTIME_THRESHOLD : Int := 500000000

def SEQUENCE_FINAL : UInt32 := 0xffffffff

def NULL_INDEX : UInt32 := 0xffffffff

def LOCKTIME_VERIFY_SEQUENCE : UInt32 := 1

def SEQUENCE_LOCKTIME_DISABLE_FLAG : UInt32 := 0x80000000

def SEQUENCE_LOCKTIME_TYPE_FLAG : UInt32 := 0x00400000

def SEQUENCE_LOCKTIME_MASK : UInt32 := 0x0000ffff

def SEQUENCE_LOCKTIME_GRANULARITY : Nat := 9

def SCRIPT_VERIFY_P2SH : UInt64 := 1

def SCRIPT_VERIFY_WITNESS : UInt64 := 2048

def MAX_PUBKEYS_PER_MULTISIG : Nat := 20

def OP_CHECKSIG : UInt8 := 0xac

def moneyRange (v : Int) : Bool :=
  decide (0 ≤ v ∧ v ≤ MAX_MONEY)

structure OutPoint where
  hash : Array UInt8
  n : UInt32
  deriving Repr, DecidableEq

def OutPoint.isNull (op : OutPoint) : Bool :=
  op.n == NULL_INDEX && op.hash.all (fun b => b == 0)

structure TxIn where
  prevout : OutPoint
  scriptSig : ByteArray
  sequence : UInt32
  witness : List ByteArray

structure TxOut where
  value : Int
  scriptPubKey : ByteArray

structure Transaction where
  version : UInt32
  vin : List TxIn
  vout : List TxOut
  lockTime : UInt32

def Transaction.isCoinBase (tx : Transaction) : Bool :=
  match tx.vin with
  | [inp] => inp.prevout.isNull
  | _ => false

structure Coin where
  out : TxOut
  height : Int
  isCoinBase : Bool
  spent : Bool

def Coin.isSpent (c : Coin) : Bool :=
  c.spent || c.out.value == -1

inductive CheckTxError where
  | vinEmpty
  | voutEmpty
  | oversize
  | voutNegative
  | voutTooLarge
  | txOutTotalTooLarge
  | inputsDuplicate
  | badCbLength
  | prevoutNull
  deriving Repr, DecidableEq

inductive CheckTxResult where
  | ok
  | err (e : CheckTxError)
  deriving Repr, DecidableEq

def txInSerializeSize (inp : TxIn) : Nat :=
  32 + 4 + Common.CompactSize.encodedLen inp.scriptSig.size + inp.scriptSig.size + 4

def txOutSerializeSize (out : TxOut) : Nat :=
  8 + Common.CompactSize.encodedLen out.scriptPubKey.size + out.scriptPubKey.size

def sumVinSize (vin : List TxIn) : Nat :=
  match vin with
  | [] => 0
  | inp :: rest => txInSerializeSize inp + sumVinSize rest

def sumVoutSize (vout : List TxOut) : Nat :=
  match vout with
  | [] => 0
  | out :: rest => txOutSerializeSize out + sumVoutSize rest

def baseSerializeSize (tx : Transaction) : Nat :=
  4 + Common.CompactSize.encodedLen tx.vin.length + sumVinSize tx.vin
    + Common.CompactSize.encodedLen tx.vout.length + sumVoutSize tx.vout + 4

def sumVout (vout : List TxOut) : Int :=
  match vout with
  | [] => 0
  | out :: rest => out.value + sumVout rest

def checkVoutLoop (vout : List TxOut) (acc : Int) : CheckTxResult :=
  match vout with
  | [] => .ok
  | out :: rest =>
    if out.value < 0 then
      .err .voutNegative
    else if out.value > MAX_MONEY then
      .err .voutTooLarge
    else
      let acc' := acc + out.value
      if !moneyRange acc' then
        .err .txOutTotalTooLarge
      else
        checkVoutLoop rest acc'

def checkNoDupPrevoutsAux (vin : List TxIn) (seen : List OutPoint) : Bool :=
  match vin with
  | [] => true
  | inp :: rest =>
    if seen.contains inp.prevout then
      false
    else
      checkNoDupPrevoutsAux rest (inp.prevout :: seen)

def checkNoDupPrevouts (vin : List TxIn) : Bool :=
  checkNoDupPrevoutsAux vin []

def checkNonNullPrevouts (vin : List TxIn) : Bool :=
  match vin with
  | [] => true
  | inp :: rest =>
    if inp.prevout.isNull then false
    else checkNonNullPrevouts rest

def checkTransaction (tx : Transaction) : CheckTxResult :=
  if tx.vin.isEmpty then
    .err .vinEmpty
  else if tx.vout.isEmpty then
    .err .voutEmpty
  else if baseSerializeSize tx * WITNESS_SCALE_FACTOR > MAX_BLOCK_WEIGHT then
    .err .oversize
  else
    match checkVoutLoop tx.vout 0 with
    | .err e => .err e
    | .ok =>
      if !checkNoDupPrevouts tx.vin then
        .err .inputsDuplicate
      else if tx.isCoinBase then
        match tx.vin with
        | [inp] =>
          if inp.scriptSig.size < 2 || inp.scriptSig.size > 100 then
            .err .badCbLength
          else
            .ok
        | _ => .err .badCbLength
      else if !checkNonNullPrevouts tx.vin then
        .err .prevoutNull
      else
        .ok

def checkVoutLoopSteps (vout : List TxOut) (acc : Int) : CheckTxResult × Nat :=
  match vout with
  | [] => (.ok, 0)
  | out :: rest =>
    if out.value < 0 then
      (.err .voutNegative, 1)
    else if out.value > MAX_MONEY then
      (.err .voutTooLarge, 1)
    else
      let acc' := acc + out.value
      if !moneyRange acc' then
        (.err .txOutTotalTooLarge, 1)
      else
        let (r, s) := checkVoutLoopSteps rest acc'
        (r, s + 1)

abbrev ceilLog2Aux : Nat → Nat → Nat := Common.ceilLog2Aux

abbrev ceilLog2 (n : Nat) : Nat := Common.ceilLog2 n

def setInsertCost (seenSize : Nat) : Nat :=
  ceilLog2 (seenSize + 2)

def checkNoDupPrevoutsStepsAux (vin : List TxIn) (seen : List OutPoint) : Bool × Nat :=
  match vin with
  | [] => (true, 0)
  | inp :: rest =>
    let step := setInsertCost seen.length
    if seen.contains inp.prevout then
      (false, step)
    else
      let (ok, s) := checkNoDupPrevoutsStepsAux rest (inp.prevout :: seen)
      (ok, s + step)

def checkNonNullPrevoutsSteps (vin : List TxIn) : Bool × Nat :=
  match vin with
  | [] => (true, 0)
  | inp :: rest =>
    if inp.prevout.isNull then
      (false, 1)
    else
      let (ok, s) := checkNonNullPrevoutsSteps rest
      (ok, s + 1)

def checkTransactionWithSteps (tx : Transaction) : CheckTxResult × Nat :=
  if tx.vin.isEmpty then
    (.err .vinEmpty, 1)
  else if tx.vout.isEmpty then
    (.err .voutEmpty, 2)
  else
    let sizeSteps := tx.vin.length + tx.vout.length + 3
    if baseSerializeSize tx * WITNESS_SCALE_FACTOR > MAX_BLOCK_WEIGHT then
      (.err .oversize, sizeSteps)
    else
      let (vr, vs) := checkVoutLoopSteps tx.vout 0
      match vr with
      | .err e => (.err e, sizeSteps + vs)
      | .ok =>
        let (dupOk, ds) := checkNoDupPrevoutsStepsAux tx.vin []
        if !dupOk then
          (.err .inputsDuplicate, sizeSteps + vs + ds)
        else if tx.isCoinBase then
          match tx.vin with
          | [inp] =>
            if inp.scriptSig.size < 2 || inp.scriptSig.size > 100 then
              (.err .badCbLength, sizeSteps + vs + ds + 1)
            else
              (.ok, sizeSteps + vs + ds + 1)
          | _ => (.err .badCbLength, sizeSteps + vs + ds + 1)
        else
          let (nnOk, nns) := checkNonNullPrevoutsSteps tx.vin
          if !nnOk then
            (.err .prevoutNull, sizeSteps + vs + ds + nns)
          else
            (.ok, sizeSteps + vs + ds + nns)

end TxCheck
