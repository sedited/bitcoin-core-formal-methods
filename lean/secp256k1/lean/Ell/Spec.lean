import Spec.Std

namespace Spec

def sqrtB (a : F) : Option F :=
  let r := a ^ ((p + 1) / 4)
  if r ^ 2 = a then some r else none

def validX (x : F) : Bool := (sqrtB (x ^ 3 + 7)).isSome

def m3sqrt : F := (-3 : F) ^ ((p + 1) / 4)

def xswiftecO (u t : F) : Option F :=
  let u := if u = 0 then 1 else u
  let t := if t = 0 then 1 else t
  let t := if u ^ 3 + t ^ 2 + 7 = 0 then 2 * t else t
  let X := (u ^ 3 + 7 - t ^ 2) / (2 * t)
  let Y := (X + t) / (m3sqrt * u)
  let x1 := u + 4 * Y ^ 2
  let x2 := (-X / Y - u) / 2
  let x3 := (X / Y - u) / 2
  if validX x1 then some x1 else if validX x2 then some x2 else if validX x3 then some x3 else none

def xswiftec (u t : F) : F := (xswiftecO u t).getD 0

def xswiftecInv (x u : F) (c : ℕ) : Option F :=
  let vs : Option (F × F) :=
    if c &&& 2 = 0 then
      if validX (-x - u) then none
      else some (x, -(u ^ 3 + 7) / (u ^ 2 + u * x + x ^ 2))
    else
      let s := x - u
      if s = 0 then none
      else (sqrtB (-s * (4 * (u ^ 3 + 7) + 3 * s * u ^ 2))).bind fun r =>
        if c &&& 1 ≠ 0 ∧ r = 0 then none else some ((-u + r / s) / 2, s)
  vs.bind fun (v, s) => (sqrtB s).bind fun w =>
    if c &&& 5 = 0 then some (-w * (u * (1 - m3sqrt) / 2 + v))
    else if c &&& 5 = 1 then some (w * (u * (1 + m3sqrt) / 2 + v))
    else if c &&& 5 = 4 then some (w * (u * (1 - m3sqrt) / 2 + v))
    else if c &&& 5 = 5 then some (-w * (u * (1 + m3sqrt) / 2 + v))
    else none

def xelligatorswift (x : F) : List (F × ℕ) → Option (F × F)
  | [] => none
  | (u, c) :: rest =>
    match xswiftecInv x u c with
    | some t => some (u, t)
    | none => xelligatorswift x rest

def ellswiftEcdhXonly (theirs : List UInt8) (d : ℕ) : Option (List UInt8) :=
  match liftX (xswiftec (beNat (theirs.take 32) : F) (beNat (theirs.drop 32) : F)).val with
  | some P =>
    match d • P with
    | .zero => none
    | .some x _ _ => some (be32 x.val)
  | none => none

def bip324Tag : String := "bip324_ellswift_xonly_ecdh"

def v2Ecdh (d : ℕ) (theirs ours : List UInt8) (initiating : Bool) : Option (List UInt8) := do
  let x32 ← ellswiftEcdhXonly theirs d
  pure (if initiating then taggedHash bip324Tag (ours ++ theirs ++ x32)
    else taggedHash bip324Tag (theirs ++ ours ++ x32))

def le4 (c : ℕ) : List UInt8 := [(c % 256).toUInt8, (c / 256 % 256).toUInt8, (c / 65536 % 256).toUInt8,
  (c / 16777216 % 256).toUInt8]

def createRng (seckey : List UInt8) (aux : Option (List UInt8)) (cnt : ℕ) : List UInt8 :=
  taggedHash "secp256k1_ellswift_create" (seckey ++ List.replicate 32 0 ++ aux.getD [] ++ le4 cnt)

def poolBranch (pool : List UInt8) (j : ℕ) : ℕ :=
  (pool.getD ((63 - j) / 2) 0).toNat / 16 ^ ((63 - j) % 2) % 8

def createCand (seckey : List UInt8) (aux : Option (List UInt8)) (i : ℕ) : List UInt8 × ℕ :=
  (createRng seckey aux (65 * (i / 64) + 1 + i % 64), poolBranch (createRng seckey aux (65 * (i / 64))) (i % 64))

def createCands (seckey : List UInt8) (aux : Option (List UInt8)) (fuel : ℕ) : List (List UInt8 × ℕ) :=
  (List.range fuel).map (createCand seckey aux)

def ellFind (x : F) : List (List UInt8 × ℕ) → Option (List UInt8 × F)
  | [] => none
  | (u32, c) :: rest =>
    match xswiftecInv x (beNat u32 : F) c with
    | some t => some (u32, t)
    | none => ellFind x rest

def ellswiftCreate (seckey : List UInt8) (aux : Option (List UInt8)) (fuel : ℕ) : Option (Bool × List UInt8) :=
  let valid := decide (1 ≤ beNat seckey ∧ beNat seckey < n)
  match (if valid then beNat seckey else 1) • G with
  | .zero => none
  | .some x y _ => do
    let (u32, t) ← ellFind x (createCands seckey aux fuel)
    let t' := if t.val % 2 = y.val % 2 then t else -t
    pure (valid, if valid then u32 ++ be32 t'.val else List.replicate 64 0)

end Spec
