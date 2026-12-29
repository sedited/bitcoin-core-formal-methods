import GF2

namespace Minisketch

structure Sketch where
  bits : Nat
  mod : UInt64
  syndromes : Array UInt64
  deriving Repr, DecidableEq

def emptySketch (bits : Nat) (mod : UInt64) (capacity : Nat) : Sketch :=
  { bits, mod, syndromes := Array.replicate capacity 0 }

def addToOddSyndromesList (bits : Nat) (mod : UInt64) (sqr : UInt64) :
    List UInt64 → UInt64 → List UInt64
  | [], _ => []
  | s :: ss, cur =>
    (s ^^^ cur) :: addToOddSyndromesList bits mod sqr ss (gfMul bits mod cur sqr)

def addToOddSyndromes (bits : Nat) (mod : UInt64) (osyndromes : Array UInt64) (elem : UInt64) : Array UInt64 :=
  let e := fromUint64 bits elem
  let sqr := gfSqr bits mod e
  (addToOddSyndromesList bits mod sqr osyndromes.toList e).toArray

def addUint64 (s : Sketch) (val : UInt64) : Sketch :=
  { s with syndromes := addToOddSyndromes s.bits s.mod s.syndromes val }

def fromElements (bits : Nat) (mod : UInt64) (capacity : Nat) (elems : List UInt64) : Sketch :=
  elems.foldl addUint64 (emptySketch bits mod capacity)

def xorArrays (a b : Array UInt64) : Array UInt64 :=
  let n := min a.size b.size
  Array.ofFn fun (i : Fin n) =>
    a[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)) ^^^
    b[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))

def merge (s1 s2 : Sketch) : Option Sketch :=
  if s1.bits != s2.bits || s1.mod != s2.mod then none
  else some { s1 with syndromes := xorArrays s1.syndromes s2.syndromes }

def serializedSize (bits capacity : Nat) : Nat :=
  (bits * capacity + 7) / 8

def getSyndromeBit (bits : Nat) (syndromes : Array UInt64) (pos : Nat) : UInt8 :=
  if bits == 0 then 0
  else
    let idx := pos / bits
    let bit := pos % bits
    if h : idx < syndromes.size then
      (((syndromes[idx]'h) >>> bit.toUInt64) &&& 1).toUInt8
    else 0

def packByte (bits : Nat) (syndromes : Array UInt64) (byteIdx : Nat) : UInt8 :=
  let base := byteIdx * 8
  let totalBits := bits * syndromes.size
  let b0 := if base < totalBits then getSyndromeBit bits syndromes base else 0
  let b1 := if base + 1 < totalBits then getSyndromeBit bits syndromes (base + 1) else 0
  let b2 := if base + 2 < totalBits then getSyndromeBit bits syndromes (base + 2) else 0
  let b3 := if base + 3 < totalBits then getSyndromeBit bits syndromes (base + 3) else 0
  let b4 := if base + 4 < totalBits then getSyndromeBit bits syndromes (base + 4) else 0
  let b5 := if base + 5 < totalBits then getSyndromeBit bits syndromes (base + 5) else 0
  let b6 := if base + 6 < totalBits then getSyndromeBit bits syndromes (base + 6) else 0
  let b7 := if base + 7 < totalBits then getSyndromeBit bits syndromes (base + 7) else 0
  b0 ||| (b1 <<< 1) ||| (b2 <<< 2) ||| (b3 <<< 3) |||
    (b4 <<< 4) ||| (b5 <<< 5) ||| (b6 <<< 6) ||| (b7 <<< 7)

def serialize (s : Sketch) : ByteArray :=
  let nBytes := serializedSize s.bits s.syndromes.size
  ByteArray.mk (Array.ofFn fun (i : Fin nBytes) => packByte s.bits s.syndromes i.val)

def getByteBit (input : ByteArray) (pos : Nat) : UInt64 :=
  let byteIdx := pos / 8
  let bitIdx := pos % 8
  if h : byteIdx < input.size then
    (((input.data[byteIdx]'h) >>> bitIdx.toUInt8) &&& 1).toUInt64
  else 0

def unpackSyndromeLoop (input : ByteArray) (base : Nat) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | k + 1, acc =>
    let b := getByteBit input (base + k)
    unpackSyndromeLoop input base k (acc ||| (b <<< k.toUInt64))

def unpackSyndrome (bits : Nat) (input : ByteArray) (idx : Nat) : UInt64 :=
  unpackSyndromeLoop input (idx * bits) bits 0

def deserialize (bits : Nat) (mod : UInt64) (capacity : Nat) (input : ByteArray) : Sketch :=
  { bits, mod, syndromes := Array.ofFn fun (i : Fin capacity) => unpackSyndrome bits input i.val }

def xorBytes (a b : ByteArray) : ByteArray :=
  let n := min a.size b.size
  ByteArray.mk (Array.ofFn fun (i : Fin n) =>
    a.data[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)) ^^^
    b.data[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)))

end Minisketch
