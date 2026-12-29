import Common.SipHash

namespace SipProof

open Bytes Common.SipHash

inductive Op where
  | u64 (x : UInt64)
  | bytes (b : List UInt8)

def Op.toBytes : Op → List UInt8
  | .u64 x => le64bytes x
  | .bytes b => b

def runOps : CSipHasher → List Op → Option CSipHasher
  | h, [] => some h
  | h, .u64 x :: ops => (h.writeU64 x).bind fun h => runOps h ops
  | h, .bytes b :: ops => runOps (h.write b) ops

def opsBytes : List Op → List UInt8
  | [] => []
  | o :: ops => o.toBytes ++ opsBytes ops

def Aligned : Nat → List Op → Prop
  | _, [] => True
  | n, .u64 _ :: ops => n % 8 = 0 ∧ Aligned (n + 8) ops
  | n, .bytes b :: ops => Aligned (n + b.length) ops

end SipProof
