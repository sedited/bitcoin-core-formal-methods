import TxCheck.Core
import TxCheck.Verify
import Common.Wire

open Wire
open TxCheck TxVerify

namespace Ffi

def _root_.Wire.Rd.hash32 (r : Rd) : Array UInt8 × Rd :=
  let (ba, r1) := r.raw 32
  (ba.data, r1)

def readTxIn (r : Rd) : TxIn × Rd :=
  let (h, r) := r.hash32
  let (n, r) := r.u32
  let (scriptSig, r) := r.bytes
  let (seq, r) := r.u32
  let (wit, r) := r.list Rd.bytes
  ({ prevout := ⟨h, n⟩, scriptSig := scriptSig, sequence := seq, witness := wit }, r)

def readTxOut (r : Rd) : TxOut × Rd :=
  let (val, r) := r.i64
  let (spk, r) := r.bytes
  ({ value := val, scriptPubKey := spk }, r)

def readTx (r : Rd) : Transaction × Rd :=
  let (ver, r) := r.u32
  let (lockTime, r) := r.u32
  let (vin, r) := r.list readTxIn
  let (vout, r) := r.list readTxOut
  ({ version := ver, vin := vin, vout := vout, lockTime := lockTime }, r)

def readCoins (r : Rd) : List (OutPoint × Coin) × Rd :=
  r.list fun rCur =>
    let (h, r1) := rCur.hash32
    let (n, r2) := r1.u32
    let (val, r3) := r2.i64
    let (spk, r4) := r3.bytes
    let (height, r5) := r4.i64
    let (fl, r6) := r5.u8
    let coin : Coin := {
      out := { value := val, scriptPubKey := spk }
      height := height
      isCoinBase := (fl &&& 1) != 0
      spent := (fl &&& 2) != 0
    }
    ((⟨h, n⟩, coin), r6)

def encodeCheckTxResult (res : CheckTxResult) : UInt8 :=
  match res with
  | .ok => 0
  | .err .vinEmpty => 1
  | .err .voutEmpty => 2
  | .err .oversize => 3
  | .err .voutNegative => 4
  | .err .voutTooLarge => 5
  | .err .txOutTotalTooLarge => 6
  | .err .inputsDuplicate => 7
  | .err .badCbLength => 8
  | .err .prevoutNull => 9

def encodeCheckTxInputsError (e : CheckTxInputsError) : UInt8 :=
  match e with
  | .missingOrSpent => 1
  | .prematureSpend => 2
  | .inputValuesOutOfRange => 3
  | .voutOutOfRange => 4
  | .inBelowOut => 5
  | .feeOutOfRange => 6

def doCheckTx (rec : ByteArray) : Wr :=
  let (tx, _) := readTx (Rd.mk rec 0)
  let res := checkTransaction tx
  (Wr.mk ByteArray.empty).u8 (encodeCheckTxResult res)

def doIsFinal (rec : ByteArray) : Wr :=
  let (tx, r) := readTx (Rd.mk rec 0)
  let (blockHeight, r) := r.i64
  let (blockTime, _) := r.i64
  let ok := isFinalTx tx blockHeight blockTime
  (Wr.mk ByteArray.empty).bool ok

def doSeqLocks (rec : ByteArray) : Wr := Id.run do
  let (tx, r) := readTx (Rd.mk rec 0)
  let (flags, r) := r.u32
  let (phCount, r0) := r.u32
  let mut rCur := r0
  let mut prevHeights : Array Int := #[]
  for _ in [0:phCount.toNat] do
    let (h, r1) := rCur.i64
    prevHeights := prevHeights.push h
    rCur := r1
  let (chainLen, r2) := rCur.u32
  rCur := r2
  let mut blockTimes : Array Int := #[]
  for _ in [0:chainLen.toNat] do
    let (t, r1) := rCur.i64
    blockTimes := blockTimes.push t
    rCur := r1
  let getMtp := medianTimePast blockTimes
  let locks := calculateSequenceLocks tx flags prevHeights.toList getMtp
  let tipH : Int := Int.ofNat (blockTimes.size - 1)
  let prevMtp : Int := getMtp (tipH - 1)
  let evalOk := evaluateSequenceLocks tipH prevMtp locks
  let seqOk := sequenceLocks tx flags prevHeights.toList tipH prevMtp getMtp
  let mut w := Wr.mk ByteArray.empty
  w := w.i64 locks.minHeight
  w := w.i64 locks.minTime
  w := w.bool evalOk
  w := w.bool seqOk
  return w

def doCheckInputs (rec : ByteArray) : Wr := Id.run do
  let (tx, r) := readTx (Rd.mk rec 0)
  let (coins, r) := readCoins r
  let (spendHeight, _) := r.i64
  let view := lookupCoin coins
  let mut w := Wr.mk ByteArray.empty
  match checkTxInputs tx view spendHeight with
  | .ok fee =>
    w := w.u8 0
    w := w.i64 fee
  | .err e =>
    w := w.u8 (encodeCheckTxInputsError e)
    w := w.i64 0
  return w

@[export lean_txcheck_check_tx]
def leanTxcheckCheckTx (rec : ByteArray) : ByteArray :=
  (doCheckTx rec).b

@[export lean_txcheck_is_final]
def leanTxcheckIsFinal (rec : ByteArray) : ByteArray :=
  (doIsFinal rec).b

@[export lean_txcheck_seq_locks]
def leanTxcheckSeqLocks (rec : ByteArray) : ByteArray :=
  (doSeqLocks rec).b

@[export lean_txcheck_check_inputs]
def leanTxcheckCheckInputs (rec : ByteArray) : ByteArray :=
  (doCheckInputs rec).b

end Ffi
