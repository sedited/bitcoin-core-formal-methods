import SecpOrder.CubeComp

namespace SecpOrder

open Spec (p n Gx Gy G Eb Pt p_prime n_prime seven_ne two_ne)

open WeierstrassCurve WeierstrassCurve.Affine

theorem powMod_cast (a e : ℕ) (he : e < 2 ^ 300) :
    ((Prime.powMod a e p : ℕ) : ZMod p) = (a : ZMod p) ^ e := by
  rw [Prime.powMod_spec _ _ _ he, ZMod.natCast_mod, Nat.cast_pow]

theorem powMod_lt (a e : ℕ) (he : e < 2 ^ 300) : Prime.powMod a e p < p := by
  rw [Prime.powMod_spec _ _ _ he]
  exact Nat.mod_lt _ p_prime.pos

theorem cast_p_sub (k : ℕ) (hk : k ≤ p) : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
  rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub]

theorem not_cube (x : ZMod p) : x ^ 3 ≠ -7 := by
  intro hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow three_ne_zero] at hx
    exact seven_ne (neg_eq_zero.mp hx.symm)
  have hdiv : p - 1 = 3 * ((p - 1) / 3) := by decide +kernel
  have hlt300 : (p - 1) / 3 < 2 ^ 300 := by decide +kernel
  have h7 : 7 ≤ p := by decide +kernel
  have hne := cube_char_ne_one
  generalize (p - 1) / 3 = e at hdiv hlt300 hne
  have hF : (-7 : ZMod p) ^ e = 1 := by
    rw [← hx, ← pow_mul, ← hdiv]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hc := powMod_cast (p - 7) e hlt300
  rw [cast_p_sub 7 h7, Nat.cast_ofNat, hF, ← Nat.cast_one] at hc
  exact hne ((natCast_eq_iff (powMod_lt _ _ hlt300) (by decide +kernel)).mp hc)

theorem no_two_torsion (P : Pt 7) (h : 2 • P = 0) : P = 0 := by
  rcases P with _ | ⟨x, y, hP⟩
  · rfl
  · exfalso
    rw [two_nsmul] at h
    by_cases hy : y = (Eb 7).toAffine.negY x y
    · have hy' : y = -y := by simpa [negY] using hy
      have h2y : (2 : ZMod p) * y = 0 := by linear_combination hy'
      have hy0 : y = 0 := (mul_eq_zero.mp h2y).resolve_left two_ne
      have he := (equation_iff x y).mp hP.1
      rw [hy0] at he
      exact not_cube x (by linear_combination -he)
    · rw [Point.add_self_of_Y_ne hy] at h
      exact Point.some_ne_zero _ h

end SecpOrder
