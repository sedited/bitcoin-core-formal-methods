import Common.SipHash
import Common.CompactSize

namespace Bip158

open Bytes

def hashToRange (key : List UInt8) (F : Nat) (item : List UInt8) : Nat :=
  (Common.SipHash.siphash24 key item).toNat * F / 2 ^ 64

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def sort : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sort xs)

def hashedSetConstruct (key : List UInt8) (M : Nat) (items : List (List UInt8)) : List Nat :=
  items.map (hashToRange key (items.length * M))

def bitsBE (x : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => x.testBit n :: bitsBE x n

def golombEncode (P : Nat) (x : Nat) : List Bool :=
  List.replicate (x / 2 ^ P) true ++ [false] ++ bitsBE x P

def deltas : Nat → List Nat → List Nat
  | _, [] => []
  | last, v :: vs => (v - last) :: deltas v vs

def byteOfBits (bs : List Bool) : UInt8 :=
  UInt8.ofNat (bs.foldl (fun a b => 2 * a + (if b then 1 else 0)) 0)

def pack : Nat → List Bool → List UInt8
  | 0, _ => []
  | fuel + 1, bs => if bs = [] then [] else
      byteOfBits (bs.take 8 ++ List.replicate (8 - (bs.take 8).length) false) :: pack fuel (bs.drop 8)

def packBits (bs : List Bool) : List UInt8 := pack bs.length bs

def constructGcs (key : List UInt8) (P M : Nat) (items : List (List UInt8)) : List UInt8 :=
  let T := sort (hashedSetConstruct key M items)
  Common.CompactSize.encode items.length ++ packBits ((deltas 0 T).flatMap (golombEncode P))

def OP_RETURN : UInt8 := 0x6a

def basicItems (outputScripts prevOutputScripts : List (List UInt8)) : List (List UInt8) :=
  outputScripts.filter (fun s => !s.isEmpty && s.head? != some OP_RETURN) ++
    prevOutputScripts.filter (fun s => !s.isEmpty)

def dedup : List (List UInt8) → List (List UInt8)
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

def basicP : Nat := 19
def basicM : Nat := 784931

def basicFilter (blockHash : List UInt8) (outputScripts prevOutputScripts : List (List UInt8)) : List UInt8 :=
  constructGcs (blockHash.take 16) basicP basicM (dedup (basicItems outputScripts prevOutputScripts))

end Bip158
