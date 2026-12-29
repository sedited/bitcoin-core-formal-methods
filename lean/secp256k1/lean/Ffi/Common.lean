import MagGen.Impl

namespace SecpArea

open Field Group Scalar MagGen

def getU64 (b : ByteArray) (o : Nat) : UInt64 := Id.run do
  let mut x : UInt64 := 0
  for i in [0:8] do
    x := x ||| ((b.get! (o + i)).toUInt64 <<< (8 * i).toUInt64)
  return x

def putU64 (b : ByteArray) (x : UInt64) : ByteArray := Id.run do
  let mut b := b
  for i in [0:8] do
    b := b.push (x >>> (8 * i).toUInt64).toUInt8
  return b

def getInt (b : ByteArray) (o : Nat) : Int := (getU64 b o).toInt64.toInt

def putInt (b : ByteArray) (x : Int) : ByteArray := putU64 b (Int64.ofInt x).toUInt64

def putBytes (b : ByteArray) (l : List UInt8) : ByteArray := l.foldl (fun a x => a.push x) b

def putFill (b : ByteArray) (n : Nat) (v : UInt8) : ByteArray := Id.run do
  let mut b := b
  for _ in [0:n] do
    b := b.push v
  return b

def slice (b : ByteArray) (o n : Nat) : List UInt8 := (b.extract o (o + n)).toList

def getFe (b : ByteArray) (o : Nat) : Fe :=
  ⟨⟨getU64 b o, getU64 b (o + 8), getU64 b (o + 16), getU64 b (o + 24), getU64 b (o + 32)⟩, getInt b (o + 40),
    getInt b (o + 48)⟩

def getGe (b : ByteArray) (o : Nat) : Ge := ⟨getFe b o, getFe b (o + 56), getInt b (o + 112)⟩

def getSc (b : ByteArray) (o : Nat) : Sc := ⟨getU64 b o, getU64 b (o + 8), getU64 b (o + 16), getU64 b (o + 24)⟩

def putSc (b : ByteArray) (s : Sc) : ByteArray := putU64 (putU64 (putU64 (putU64 b s.d0) s.d1) s.d2) s.d3

def getCtx (b : ByteArray) (o : Nat) : GenCtx := ⟨getInt b (o + 208), getSc b o, getGe b (o + 32), getFe b (o + 152)⟩

structure Req where
  sub : Nat
  chk : Bool
  body : ByteArray

def decode (b : ByteArray) : Req := ⟨(b.get! 0).toNat, b.get! 1 != 0, b.extract 2 b.size⟩

def reply : Option ByteArray → ByteArray
  | none => ByteArray.empty.push 0
  | some p => (ByteArray.empty.push 1).append p

end SecpArea
