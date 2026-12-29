import Spec.Sha256
import Spec.Curve
import Ser.Pub

namespace MagGen

open Spec

def lenBytes (k v : Nat) : List UInt8 := (List.range k).reverse.map fun i => (v / 256 ^ i % 256).toUInt8

def bip327Rand (rand' : List UInt8) : Option (List UInt8) → List UInt8
  | some sk => xorB sk (taggedHash "MuSig/aux" rand')
  | none => rand'

def bip327MsgPrefixed : Option (List UInt8) → List UInt8
  | some m => [1] ++ lenBytes 8 m.length ++ m
  | none => [0]

def bip327NonceInput (rand' : List UInt8) (sk : Option (List UInt8)) (pk : List UInt8)
    (aggpk msg extra : Option (List UInt8)) (i : Nat) : List UInt8 :=
  let aggpk := aggpk.getD []
  let extra := extra.getD []
  bip327Rand rand' sk ++ lenBytes 1 pk.length ++ pk ++ lenBytes 1 aggpk.length ++ aggpk ++ bip327MsgPrefixed msg ++
    lenBytes 4 extra.length ++ extra ++ lenBytes 1 i

def bip327NonceK (rand' : List UInt8) (sk : Option (List UInt8)) (pk : List UInt8)
    (aggpk msg extra : Option (List UInt8)) (i : Nat) : Nat :=
  beNat (taggedHash "MuSig/nonce" (bip327NonceInput rand' sk pk aggpk msg extra i)) % n

def bip327HashKeys (pks : List (Pt 7)) : List UInt8 := taggedHash "KeyAgg list" (pks.flatMap Ser.ser33)

def secondPred (pks : List (Pt 7)) (p : Pt 7) : Bool := Ser.ser33 p != Ser.ser33 (pks.headD 0)

def bip327SecondKey (pks : List (Pt 7)) : List UInt8 :=
  match (pks.drop 1).find? (secondPred pks) with
  | some p => Ser.ser33 p
  | none => List.replicate 33 0

def bip327SecondPt (pks : List (Pt 7)) : Pt 7 :=
  match (pks.drop 1).find? (secondPred pks) with
  | some p => p
  | none => 0

def bip327KeyAggCoeff (pks : List (Pt 7)) (pk : Pt 7) : Nat :=
  if Ser.ser33 pk = bip327SecondKey pks then 1
  else beNat (taggedHash "KeyAgg coefficient" (bip327HashKeys pks ++ Ser.ser33 pk)) % n

def bip327KeyAgg (pks : List (Pt 7)) : Pt 7 := (pks.map fun p => bip327KeyAggCoeff pks p • p).sum

end MagGen
