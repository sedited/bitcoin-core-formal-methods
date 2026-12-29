import PowArith.Arith256
import PowArith.Pow
import Common.Wire

open Wire
open Arith256 Pow

namespace Ffi

def _root_.Wire.Rd.u256 (r : Rd) : Nat × Rd :=
  let (bs, r') := r.rawList 32
  (ofBytesLE bs, r')

def _root_.Wire.Wr.u256 (w : Wr) (v : Nat) : Wr :=
  w.rawList (toBytesLE v)

def readParams (r : Rd) : ConsensusParams × Rd :=
  let (powLimit, r) := r.u256
  let (timespanU, r) := r.u64
  let (spacingU, r) := r.u64
  let (flags, r) := r.u32
  let p : ConsensusParams := {
    powLimit := powLimit
    nPowTargetTimespan := (Int64.ofUInt64 timespanU).toInt
    nPowTargetSpacing := (Int64.ofUInt64 spacingU).toInt
    fPowAllowMinDifficultyBlocks := (flags &&& 1) != 0
    fPowNoRetargeting := (flags &&& 2) != 0
    enforceBIP94 := (flags &&& 4) != 0
  }
  (p, r)

def doCompact (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (nCompact, r) := r.u32
  let (a, r) := r.u256
  let (b, r) := r.u256
  let (shift, r) := r.u32
  let (fNegU, _) := r.u32
  let cr := setCompact nCompact
  let gcA := getCompact a (fNegU != 0)
  let gcCr := getCompact cr.val cr.negative
  let mut w := Wr.mk ByteArray.empty
  w := w.u256 cr.val
  w := w.bool cr.negative
  w := w.bool cr.overflow
  w := w.u32 gcA
  w := w.u32 gcCr
  w := w.u256 (add256 a b)
  w := w.u256 (sub256 a b)
  w := w.u256 (mul256 a b)
  w := w.u256 (if norm256 b == 0 then 0 else div256 a b)
  w := w.u256 (not256 a)
  w := w.u256 (shl256 a shift.toNat)
  w := w.u256 (shr256 a shift.toNat)
  w := w.u32 (UInt32.ofNat (bits256 a))
  return w

def doNextWork (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (params, r) := readParams r
  let (lastBits, r) := r.u32
  let (firstBits, r) := r.u32
  let (lastTimeU, r) := r.u64
  let (firstTimeU, r) := r.u64
  let (blockTimeU, r) := r.u64
  let (chainLen, r0) := r.u32
  let mut rCur := r0
  let mut chain : Array BlockNode := #[]
  for _ in [0:chainLen.toNat] do
    let (hU, r1) := rCur.u64
    let (tU, r2) := r1.u64
    let (bits, r3) := r2.u32
    chain := chain.push {
      height := (Int64.ofUInt64 hU).toInt
      time := (Int64.ofUInt64 tU).toInt
      bits := bits
    }
    rCur := r3
  let calcRes := calculateNextWorkRequired lastBits firstBits
    (Int64.ofUInt64 lastTimeU).toInt (Int64.ofUInt64 firstTimeU).toInt params
  let getRes := getNextWorkRequired chain.toList (Int64.ofUInt64 blockTimeU).toInt params
  let mut w := Wr.mk ByteArray.empty
  w := w.u32 calcRes
  w := w.u32 getRes
  return w

def doCheckPow (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (params, r) := readParams r
  let (hash, r) := r.u256
  let (nBits, r) := r.u32
  let (fuzzDet, _) := r.u8
  let dt := deriveTarget nBits params.powLimit
  let ok := checkProofOfWorkImpl hash nBits params
  let okPub := checkProofOfWork (fuzzDet != 0) hash nBits params
  let mut w := Wr.mk ByteArray.empty
  match dt with
  | none =>
    w := w.bool false
    w := w.u256 0
  | some t =>
    w := w.bool true
    w := w.u256 t
  w := w.bool ok
  w := w.bool okPub
  return w

def doPermittedDiff (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (params, r) := readParams r
  let (heightU, r) := r.u64
  let (oldBits, r) := r.u32
  let (newBits, _) := r.u32
  let ok := permittedDifficultyTransition params (Int64.ofUInt64 heightU).toInt oldBits newBits
  let mut w := Wr.mk ByteArray.empty
  w := w.bool ok
  return w

def doBlockProof (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (nBits, _) := r.u32
  let proof := getBitsProof nBits
  let mut w := Wr.mk ByteArray.empty
  w := w.u256 proof
  return w

@[export lean_pow_compact]
def leanPowCompact (rec : ByteArray) : ByteArray :=
  (doCompact rec).b

@[export lean_pow_next_work]
def leanPowNextWork (rec : ByteArray) : ByteArray :=
  (doNextWork rec).b

@[export lean_pow_check_pow]
def leanPowCheckPow (rec : ByteArray) : ByteArray :=
  (doCheckPow rec).b

@[export lean_pow_permitted_diff]
def leanPowPermittedDiff (rec : ByteArray) : ByteArray :=
  (doPermittedDiff rec).b

@[export lean_pow_block_proof]
def leanPowBlockProof (rec : ByteArray) : ByteArray :=
  (doBlockProof rec).b

end Ffi
