import GF2
import FalsePositives
import Codec
import Decode
import Common.Wire

open Wire
open Minisketch

namespace Ffi

def insertSorted (x : UInt64) : List UInt64 → List UInt64
  | [] => [x]
  | y :: ys => if x <= y then x :: y :: ys else y :: insertSorted x ys

def sortU64 (xs : List UInt64) : List UInt64 :=
  xs.foldl (fun acc x => insertSorted x acc) []

def doAddMergeSer (rec : ByteArray) : Wr :=
  let r := Rd.mk rec 0
  let (bitsU, r) := r.u32
  let (cap1U, r) := r.u32
  let (cap2U, r) := r.u32
  let (elems1, r) := r.list Rd.u64
  let (elems2, r) := r.list Rd.u64
  let (rawBytes, r) := r.bytes
  let (extraElem, _) := r.u64
  let bits := bitsU.toNat
  let cap1 := cap1U.toNat
  let cap2 := cap2U.toNat
  match fieldMod bits with
  | none => (Wr.mk ByteArray.empty).bool false
  | some mod =>
    let s1 := fromElements bits mod cap1 elems1
    let s2 := fromElements bits mod cap2 elems2
    let sz1 := serializedSize bits cap1
    let ser1 := serialize s1
    let ser2 := serialize s2
    let (mergedCap, serMerged) :=
      match merge s1 s2 with
      | none => (0, ByteArray.empty)
      | some sm => (sm.syndromes.size, serialize sm)
    let sDeser := deserialize bits mod cap1 rawBytes
    let sDeserAdd := addUint64 sDeser extraElem
    let serDeserAdd := serialize sDeserAdd
    let w := (Wr.mk ByteArray.empty).bool true
    let w := w.u32 (UInt32.ofNat sz1)
    let w := w.bytes ser1
    let w := w.bytes ser2
    let w := w.u32 (UInt32.ofNat mergedCap)
    let w := w.bytes serMerged
    w.bytes serDeserAdd

def doDecode (rec : ByteArray) : Wr :=
  let r := Rd.mk rec 0
  let (bitsU, r) := r.u32
  let (capU, r) := r.u32
  let (maxCountU, r) := r.u32
  let (submode, r) := r.u8
  let bits := bitsU.toNat
  let cap := capU.toNat
  let maxCount := maxCountU.toNat
  match fieldMod bits with
  | none => (Wr.mk ByteArray.empty).bool false
  | some mod =>
    let sk :=
      if submode == 0 then
        let (elems, _) := r.list Rd.u64
        fromElements bits mod cap elems
      else if submode == 1 then
        let (elems1, r) := r.list Rd.u64
        let (elems2, _) := r.list Rd.u64
        let s1 := fromElements bits mod cap elems1
        let s2 := fromElements bits mod cap elems2
        match merge s1 s2 with
        | some sm => sm
        | none => s1
      else
        let (rawBytes, _) := r.bytes
        deserialize bits mod cap rawBytes
    match decode sk maxCount with
    | none =>
      let w := (Wr.mk ByteArray.empty).bool false
      w.u32 0
    | some roots =>
      let sorted := sortU64 roots
      let w := (Wr.mk ByteArray.empty).bool true
      let w := w.u32 (UInt32.ofNat sorted.length)
      sorted.foldl (fun acc x => acc.u64 x) w

def doCapacity (rec : ByteArray) : Wr :=
  let r := Rd.mk rec 0
  let (bitsU, r) := r.u32
  let (maxElemsU, r) := r.u64
  let (capU, r) := r.u64
  let (fpbitsU, _) := r.u32
  let c := computeCapacity bitsU.toNat maxElemsU.toNat fpbitsU.toNat
  let m := computeMaxElements bitsU.toNat capU.toNat fpbitsU.toNat
  let w := (Wr.mk ByteArray.empty).u64 (UInt64.ofNat c)
  w.u64 (UInt64.ofNat m)

@[export lean_minisketch_add_merge_ser]
def leanMinisketchAddMergeSer (rec : ByteArray) : ByteArray :=
  (doAddMergeSer rec).b

@[export lean_minisketch_decode]
def leanMinisketchDecode (rec : ByteArray) : ByteArray :=
  (doDecode rec).b

@[export lean_minisketch_capacity]
def leanMinisketchCapacity (rec : ByteArray) : ByteArray :=
  (doCapacity rec).b

end Ffi
