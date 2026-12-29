import Ell.Spec
import MagConst.Frac
import Rep.NoY

namespace Spec

theorem p_half : p / 2 = (p - 1) / 2 := by decide

theorem e_two : (p + 1) / 4 * 2 = (p - 1) / 2 + 1 := by decide

theorem pow_e_sq (a : F) : (a ^ ((p + 1) / 4)) ^ 2 = a * a ^ (p / 2) := by
  rw [← pow_mul, e_two, pow_succ, p_half, mul_comm]

theorem sq_pow_half (b : F) (hb : b ≠ 0) : (b ^ 2) ^ (p / 2) = 1 := by
  rw [← pow_mul, p_half, show 2 * ((p - 1) / 2) = p - 1 by decide]
  exact ZMod.pow_card_sub_one_eq_one hb

theorem pow_e_sq_of (a : F) (h : IsSquare a) : (a ^ ((p + 1) / 4)) ^ 2 = a := by
  rw [pow_e_sq]
  obtain ⟨b, rfl⟩ := h
  by_cases hb : b = 0
  · subst hb; simp
  · rw [← pow_two, sq_pow_half b hb, mul_one]

theorem sqrtB_of_sq (a : F) (h : IsSquare a) : sqrtB a = some (a ^ ((p + 1) / 4)) := by
  simp only [sqrtB, pow_e_sq_of a h, ite_true]

theorem sqrtB_of_not_sq (a : F) (h : ¬ IsSquare a) : sqrtB a = none := by
  have e : ¬ (a ^ ((p + 1) / 4)) ^ 2 = a := fun e => h ⟨a ^ ((p + 1) / 4), by rw [← pow_two]; exact e.symm⟩
  simp only [sqrtB, e, ite_false]

theorem pow_e_isSquare (a : F) (h : IsSquare a) : IsSquare (a ^ ((p + 1) / 4)) := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨b ^ ((p + 1) / 4), by rw [← mul_pow]⟩

theorem sqrtB_some {a r : F} (h : sqrtB a = some r) : IsSquare a ∧ r = a ^ ((p + 1) / 4) ∧ r ^ 2 = a ∧
    IsSquare r := by
  by_cases hs : IsSquare a
  · rw [sqrtB_of_sq a hs] at h
    cases h
    exact ⟨hs, rfl, pow_e_sq_of a hs, pow_e_isSquare a hs⟩
  · rw [sqrtB_of_not_sq a hs] at h
    cases h

theorem root_unique (a r : F) (h : r ^ 2 = a) (hr : IsSquare r) : r = a ^ ((p + 1) / 4) := by
  obtain ⟨s, rfl⟩ := hr
  rw [← h, ← pow_mul, show 2 * ((p + 1) / 4) = (p - 1) / 2 + 1 by decide, pow_succ, ← p_half]
  by_cases hs : s = 0
  · subst hs; simp
  · rw [← pow_two, sq_pow_half s hs, one_mul]

theorem validX_iff (x : F) : validX x = true ↔ IsSquare (x ^ 3 + 7) := by
  unfold validX
  by_cases h : IsSquare (x ^ 3 + 7)
  · rw [sqrtB_of_sq _ h]; simp [h]
  · rw [sqrtB_of_not_sq _ h]; simp [h]

theorem e_lt : (p + 1) / 4 < 2 ^ 300 := by decide +kernel

theorem m3_pow : Prime.powMod (p - 3) ((p + 1) / 4) p = (2 * MagConst.C1 + 1) % p := by decide +kernel

theorem m3sqrt_eq : m3sqrt = 2 * (MagConst.C1 : F) + 1 := by
  unfold m3sqrt
  have e : (-3 : F) = ((p - 3 : ℕ) : F) := by
    rw [Nat.cast_sub (by decide), ZMod.natCast_self]; push_cast; ring
  rw [e, natCast_pow_eq _ _ e_lt, m3_pow, ZMod.natCast_mod]
  push_cast
  ring

theorem m3sqrt_sq : m3sqrt ^ 2 = -3 := by
  rw [m3sqrt_eq]
  linear_combination 4 * MagConst.C1_rel

end Spec
