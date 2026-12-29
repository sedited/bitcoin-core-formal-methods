import Sign.Sound
import Sign.SigSign
import Ser.Pub
import MagConst.Recover

namespace CoreSign

open Spec Top Field Sign Ser MagConst WeierstrassCurve.Affine

theorem bits3 (a b c : ℕ) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    ((2 * a + b) ^^^ c) / 2 % 2 = a ∧ ((2 * a + b) ^^^ c) % 2 = (if c = 1 then 1 - b else b) ∧
      (2 * a + b) ^^^ c < 4 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

theorem dec1 (v : ℕ) (h : v < 2) : v = (decide (v = 1)).toNat := by interval_cases v <;> rfl

theorem dec0 (v : ℕ) (h : v < 2) : 1 - v = (decide (v = 0)).toNat := by interval_cases v <;> rfl

theorem neg_smul_lt (k : ℕ) (hk : k < n) : -(k • G : Pt 7) = (n - k) • G := by
  by_cases k0 : k = 0
  · subst k0; simp [SecpOrder.n_smul_eq_zero]
  · rw [← neg_smul_mod G k hk, Nat.mod_eq_of_lt (by omega)]

theorem recover_of_sign (d e k r s rc : ℕ) (hd1 : 1 ≤ d) (hdn : d < n) (hkn : k < n)
    (h : ecdsaSignK d e k = some (r, s, rc)) : recoverSpec r s e rc = some (d • G) ∧ rc < 4 := by
  unfold ecdsaSignK at h
  rcases hK : (k • G : Pt 7) with _ | ⟨x, y, hxy⟩
  · rw [hK] at h; exact absurd h (by simp)
  rw [hK] at h
  simp only at h
  generalize hs0 : ((k : ZMod n)⁻¹ * ((e + x.val % n * d : ℕ) : ZMod n)).val = s0 at h
  split at h
  · exact absurd h (by simp)
  rename_i hz
  simp only [not_or] at hz
  obtain ⟨hr0, hs00⟩ := hz
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hr, hs, hrc⟩ := h
  have hc : y ^ 2 = x ^ 3 + 7 := (equation_iff 7 x y).mp hxy.1
  have hy0 := y_ne_zero x y hc
  have hs0n : s0 < n := hs0 ▸ ZMod.val_lt _
  have hxp : x.val < p := ZMod.val_lt x
  have hpn : p < 2 * n := by decide
  have hov : (if n ≤ x.val then 1 else 0) < 2 := by split <;> decide
  have hyp : y.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have hhi : (if n / 2 < s0 then 1 else 0) < 2 := by split <;> decide
  obtain ⟨b1, b0, b4⟩ := bits3 _ _ _ hov hyp hhi
  rw [hrc] at b1 b0 b4
  refine ⟨?_, b4⟩
  have hsz : s ≠ 0 := by rw [← hs]; split <;> omega
  unfold recoverSpec
  rw [ite_eq_right (by omega)]
  have hxr : r + (if (if n ≤ x.val then 1 else 0) = 1 then n else 0) = x.val := by
    rw [← hr]
    by_cases hx : n ≤ x.val
    · simp only [hx, ite_true]
      rw [Nat.mod_eq_sub_mod hx, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [hx, ite_false, show ¬ ((0 : ℕ) = 1) by decide, Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
  rw [b1, hxr]
  have hk0 : (k : ZMod n) ≠ 0 := by
    intro h0
    rw [h0, inv_zero, zero_mul, ZMod.val_zero] at hs0
    exact hs00 hs0.symm
  have hrz : (r : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have : r < n := hr ▸ Nat.mod_lt _ (by decide)
    exact hr0 (by rw [hr]; exact Nat.eq_zero_of_dvd_of_lt hd this)
  have hS0 : ((s0 : ℕ) : ZMod n) = (k : ZMod n)⁻¹ * ((e + r * d : ℕ) : ZMod n) := by
    rw [← hs0, val_cast_n, hr]
  have hdG : (d • G : Pt 7) ≠ 0 := Ecmult.nsmul_ne_zero G SecpOrder.G_ne_zero d (by omega) hdn
  by_cases hh : n / 2 < s0
  · rw [ite_eq_left hh] at b0 hs
    rw [b0, show (decide ((if (1 : ℕ) = 1 then 1 - y.val % 2 else y.val % 2) = 1)) = decide (y.val % 2 = 0) by
      simp only [ite_true]; congr 1; apply propext; omega]
    obtain ⟨h', e'⟩ := neg_some_pt x y hxy
    rw [liftXo_pt x (-y) h' _ (by rw [Sign.neg_val_parity y hy0]; exact dec0 _ hyp)]
    simp only
    rw [← e', ← hK, neg_smul_lt k hkn, ← mul_nsmul', ← add_nsmul]
    have hcoef : ((((s : ZMod n) * (r : ZMod n)⁻¹).val * (n - k) + (-((e : ZMod n) * (r : ZMod n)⁻¹)).val : ℕ) :
        ZMod n) = (d : ZMod n) := by
      push_cast
      rw [val_cast_n, val_cast_n, ← hs, Nat.cast_sub (le_of_lt hs0n), Nat.cast_sub (le_of_lt hkn), ZMod.natCast_self,
        hS0]
      push_cast
      field_simp
      ring
    rw [smul_cast G _ d hcoef, ite_eq_right hdG]
  · rw [ite_eq_right hh] at b0 hs
    rw [b0, show (if (0 : ℕ) = 1 then 1 - y.val % 2 else y.val % 2) = y.val % 2 from rfl]
    rw [liftXo_pt x y hxy _ (dec1 _ hyp)]
    simp only
    rw [← hK, ← mul_nsmul', ← add_nsmul]
    have hcoef : ((((s : ZMod n) * (r : ZMod n)⁻¹).val * k + (-((e : ZMod n) * (r : ZMod n)⁻¹)).val : ℕ) :
        ZMod n) = (d : ZMod n) := by
      push_cast
      rw [val_cast_n, val_cast_n, ← hs, hS0]
      push_cast
      field_simp
      ring
    rw [smul_cast G _ d hcoef, ite_eq_right hdG]

end CoreSign
