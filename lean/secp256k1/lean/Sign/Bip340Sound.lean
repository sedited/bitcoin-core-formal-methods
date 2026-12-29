import Sign.Sound
import Top.Xonly

namespace Sign

open Spec Top Field WeierstrassCurve.Affine

theorem bval_beM : ∀ (k v : ℕ), bval (beM k v) = v % 256 ^ k
  | 0, v => by simp [beM, bval, Nat.mod_one]
  | k + 1, v => by
    rw [beM_succ, bval_snoc, bval_beM k (v / 256)]
    have h := Nat.mod_mul (x := v) (a := 256) (b := 256 ^ k)
    rw [show 256 ^ (k + 1) = 256 * 256 ^ k by ring, h]
    have : ((v % 256).toUInt8).toNat = v % 256 := by
      rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    rw [this]
    ring

theorem beNat_be32 (v : ℕ) (h : v < 2 ^ 256) : beNat (be32 v) = v := by
  rw [beNat_eq, be32_eq, bval_beM, Nat.mod_eq_of_lt (by simpa using h)]

theorem be32_len (v : ℕ) : (be32 v).length = 32 := by simp [be32]

theorem F_lt (x : F) : x.val < 2 ^ 256 := lt_trans (ZMod.val_lt x) (by decide)

theorem p_odd : p % 2 = 1 := by decide

theorem y_ne_zero (x y : F) (h : y ^ 2 = x ^ 3 + 7) : y ≠ 0 := by
  rintro rfl
  apply SecpOrder.not_cube x
  linear_combination -h

theorem neg_val_parity (y : F) (hy : y ≠ 0) : (-y).val % 2 = 1 - y.val % 2 := by
  rw [ZMod.neg_val, ite_eq_right hy]
  have := ZMod.val_lt y
  have hp := p_odd
  have : 0 < y.val := by
    rcases Nat.eq_zero_or_pos y.val with h | h
    · exact absurd ((ZMod.val_eq_zero y).mp h) hy
    · exact h
  omega

theorem sqrt_pow (y : F) (hy : y ≠ 0) : ((y ^ 2) ^ ((p + 1) / 4)) ^ 2 = y ^ 2 := by
  rw [← pow_mul, ← pow_mul, show 2 * ((p + 1) / 4 * 2) = (p - 1) + 2 by decide, pow_add,
    ZMod.pow_card_sub_one_eq_one hy, one_mul]

theorem sq_eq_cases (a b : F) (h : a ^ 2 = b ^ 2) : a = b ∨ a = -b := by
  have : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

theorem liftX_even (x y : F) (h : (Eb 7).toAffine.Nonsingular x y) (hy : y.val % 2 = 0) :
    liftX x.val = some (.some x y h) := by
  have hc : y ^ 2 = x ^ 3 + 7 := (equation_iff 7 x y).mp h.1
  have hy0 := y_ne_zero x y hc
  unfold liftX liftXo
  rw [ite_eq_left (ZMod.val_lt x)]
  simp only [ZMod.natCast_zmod_val]
  have hroot : (((x ^ 3 + 7) ^ ((p + 1) / 4)) ^ 2 = x ^ 3 + 7) := by
    rw [← hc]; exact sqrt_pow y hy0
  rw [dite_eq_left_of_eq_true (eq_true hroot)]
  have hcases := sq_eq_cases ((x ^ 3 + 7) ^ ((p + 1) / 4)) y (by rw [hroot, hc])
  have hy' : (if ((x ^ 3 + 7) ^ ((p + 1) / 4)).val % 2 = (false : Bool).toNat then (x ^ 3 + 7) ^ ((p + 1) / 4)
      else -(x ^ 3 + 7) ^ ((p + 1) / 4)) = y := by
    rcases hcases with e | e
    · rw [e, ite_eq_left (by simpa using hy)]
    · rw [e, ite_eq_right (by rw [neg_val_parity y hy0]; simp; omega), neg_neg]
  simp only [hy']
  rw [ite_eq_left (by simpa using hy)]
  rfl

theorem even_point (d : ℕ) (hd1 : 1 ≤ d) (hdn : d < n) (x y : F) (h : (Eb 7).toAffine.Nonsingular x y)
    (hP : d • G = Point.some x y h) :
    ∃ y' h', (if y.val % 2 = 0 then d else n - d) • G = Point.some x y' h' ∧ y'.val % 2 = 0 := by
  by_cases he : y.val % 2 = 0
  · rw [ite_eq_left he]; exact ⟨y, h, hP, he⟩
  · rw [ite_eq_right he]
    have hc : y ^ 2 = x ^ 3 + 7 := (equation_iff 7 x y).mp h.1
    obtain ⟨h', e'⟩ := neg_some_pt x y h
    refine ⟨-y, h', ?_, ?_⟩
    · rw [show n - d = (n - d) % n from (Nat.mod_eq_of_lt (by omega)).symm, neg_smul_mod G d hdn, hP, e']
    · rw [neg_val_parity y (y_ne_zero x y hc)]; omega

end Sign
