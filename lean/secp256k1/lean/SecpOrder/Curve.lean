import Spec.Curve

namespace SecpOrder

open Spec (p n Gx Gy G Eb Pt p_prime n_prime seven_ne two_ne)

@[simp] theorem Eb7_a₁ : (Eb 7).a₁ = 0 := rfl
@[simp] theorem Eb7_a₂ : (Eb 7).a₂ = 0 := rfl
@[simp] theorem Eb7_a₃ : (Eb 7).a₃ = 0 := rfl
@[simp] theorem Eb7_a₄ : (Eb 7).a₄ = 0 := rfl
@[simp] theorem Eb7_a₆ : (Eb 7).a₆ = 7 := rfl

theorem equation_iff (x y : ZMod p) : (Eb 7).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + 7 := Spec.equation_iff 7 x y

theorem natCast_eq_iff {a b : ℕ} (ha : a < p) (hb : b < p) : (a : ZMod p) = b ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem Gx_lt : Gx < p := by decide +kernel

theorem Gy_lt : Gy < p := by decide +kernel

end SecpOrder
