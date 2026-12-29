import Rep.Jac

namespace Spec

theorem natCast_pow_eq (a e : ℕ) (he : e < 2 ^ 300) : ((a : F) ^ e) = ((Prime.powMod a e p : ℕ) : F) := by
  rw [Prime.powMod_spec _ _ _ he, ZMod.natCast_mod]
  push_cast
  rfl

theorem neg7_pow : Prime.powMod (p - 7) ((p - 1) / 3) p = beta := by decide +kernel

theorem neg7_cast : (-7 : F) = ((p - 7 : ℕ) : F) := by
  rw [Nat.cast_sub (by decide), ZMod.natCast_self]
  simp

theorem beta_ne_one : ((beta : ℕ) : F) ≠ 1 := by
  intro h
  have : ((beta : ℕ) : F) = ((1 : ℕ) : F) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at this
  exact absurd this (by decide)

theorem no_cube_neg7 (x : F) : x ^ 3 ≠ -7 := by
  intro hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply seven_ne
    have : (0 : F) = -7 := by simpa using hx
    linear_combination this
  have h1 : (-7 : F) ^ ((p - 1) / 3) = 1 := by
    rw [← hx, ← pow_mul, show 3 * ((p - 1) / 3) = p - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one hx0
  rw [neg7_cast, natCast_pow_eq _ _ (by decide), neg7_pow] at h1
  exact beta_ne_one h1

theorem y_ne_zero (C X Y Z : F) (hC : C ≠ 0) (hZ : Z ≠ 0) (h : OnJ (7 * C ^ 6) X Y Z) : Y ≠ 0 := by
  rintro rfl
  apply no_cube_neg7 (X / (C ^ 2 * Z ^ 2))
  unfold OnJ at h
  field_simp
  linear_combination -h

end Spec
