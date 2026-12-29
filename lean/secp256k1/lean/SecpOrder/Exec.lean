import SecpOrder.Curve

namespace SecpOrder

open Spec (p n Gx Gy G Eb Pt p_prime n_prime seven_ne two_ne)

def fm (a b : ℕ) : ℕ := a * b % p

def fa (a b : ℕ) : ℕ := (a + b) % p

def fs (a b : ℕ) : ℕ := (a + (p - b)) % p

def fneg (a : ℕ) : ℕ := (p - a) % p

def fi (a : ℕ) : ℕ := Prime.powMod a (p - 2) p

def addN : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none, q => q
  | some a, none => some a
  | some (x1, y1), some (x2, y2) =>
    if x1 = x2 ∧ y1 = fneg y2 then none
    else
      let l := if x1 = x2 then fm (fm 3 (fm x1 x1)) (fi (fs y1 (fneg y1))) else fm (fs y1 y2) (fi (fs x1 x2))
      let x3 := fs (fs (fm l l) x1) x2
      some (x3, fneg (fa (fm l (fs x3 x1)) y1))

def mulN : ℕ → ℕ → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | 0, _, _ => none
  | f + 1, k, q =>
    if k = 0 then none else
    if k % 2 = 1 then addN (mulN f (k / 2) (addN q q)) q else mulN f (k / 2) (addN q q)

end SecpOrder
