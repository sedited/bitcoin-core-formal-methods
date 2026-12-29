import Spec.Curve
import Spec.Sha256

namespace Spec

theorem sq_fix (y c : F) (odd : Bool) (h : y ^ 2 = c) :
    (if y.val % 2 = odd.toNat then y else -y) ^ 2 = c := by
  split <;> simp [h]

def liftXo (x : ℕ) (odd : Bool) : Option (Pt 7) :=
  if x < p then
    let c : F := (x : F) ^ 3 + 7
    let y : F := c ^ ((p + 1) / 4)
    if h : y ^ 2 = c then
      let y' : F := if y.val % 2 = odd.toNat then y else -y
      if y'.val % 2 = odd.toNat then some (mk 7 seven_ne x y' (sq_fix y c odd h)) else none
    else none
  else none

def liftX (x : ℕ) : Option (Pt 7) := liftXo x false

def pubkeyParse : List UInt8 → Option (Pt 7)
  | [] => none
  | t :: rest =>
    if (t = 2 ∨ t = 3) ∧ rest.length = 32 then liftXo (beNat rest) (t = 3)
    else if (t = 4 ∨ t = 6 ∨ t = 7) ∧ rest.length = 64 then
      let x := beNat (rest.take 32)
      let y := beNat (rest.drop 32)
      if x < p ∧ y < p ∧ (t = 4 ∨ y % 2 = (t.toNat - 6)) then
        if h : (y : F) ^ 2 = (x : F) ^ 3 + 7 then some (mk 7 seven_ne x y h) else none
      else none
    else none

def ecdsaValid (P : Pt 7) (m r s : ℕ) : Bool :=
  if 1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n then
    let e := m % n
    let w := (s : ZMod n)⁻¹
    let u1 := ((e : ZMod n) * w).val
    let u2 := ((r : ZMod n) * w).val
    match u1 • G + u2 • P with
    | .zero => false
    | .some x _ _ => x.val % n = r
  else false

def ecdsaValidLowS (P : Pt 7) (m r s : ℕ) : Bool := s ≤ n / 2 && ecdsaValid P m r s

def bip340Valid (pk msg sig : List UInt8) : Bool :=
  if pk.length = 32 ∧ sig.length = 64 then
    match liftX (beNat pk) with
    | some (.some px py hp) =>
      let P : Pt 7 := .some px py hp
      let r := beNat (sig.take 32)
      let s := beNat (sig.drop 32)
      if r < p ∧ s < n then
        let e := beNat (taggedHash "BIP0340/challenge" (be32 r ++ be32 px.val ++ msg)) % n
        match s • G - e • P with
        | .zero => false
        | .some x y _ => y.val % 2 = 0 ∧ x.val = r
      else false
    | _ => false
  else false

def tapTweakValid (Q32 : List UInt8) (parity : Bool) (P : Pt 7) (t : ℕ) : Bool :=
  if t < n then
    match P + t • G with
    | .zero => false
    | .some x y _ => be32 x.val = Q32 ∧ y.val % 2 = parity.toNat
  else false

def tapTweakHash (internal : List UInt8) (merkleRoot : Option (List UInt8)) : ℕ :=
  beNat (taggedHash "TapTweak" (internal ++ merkleRoot.getD []))

def checkTapTweakValid (internal Q32 : List UInt8) (merkleRoot : Option (List UInt8)) (parity : Bool) : Bool :=
  if internal.length = 32 then
    match liftX (beNat internal) with
    | some P => tapTweakValid Q32 parity P (tapTweakHash internal merkleRoot)
    | none => false
  else false

end Spec
