import Sign.Spec
import Ecmult.Order
import Top.Schnorr

namespace Sign

open Spec WeierstrassCurve.Affine

instance : Fact n.Prime := ⟨n_prime⟩

theorem neg_some_pt (x y : F) (h : (Eb 7).toAffine.Nonsingular x y) :
    ∃ h', -(Point.some x y h : Pt 7) = Point.some x (-y) h' := by
  rw [Point.neg_some]
  refine ⟨?_, ?_⟩
  · simpa [Eb, negY] using (nonsingular_neg ..).mpr h
  · congr 1
    simp [Eb, negY]

theorem smul_mod (P : Pt 7) (a : ℕ) : a • P = (a % n) • P := by
  conv_lhs => rw [← Nat.mod_add_div a n]
  rw [add_nsmul, mul_nsmul, SecpOrder.n_smul_eq_zero, nsmul_zero, add_zero]

theorem smul_cast (P : Pt 7) (a b : ℕ) (h : (a : ZMod n) = (b : ZMod n)) : a • P = b • P := by
  rw [smul_mod P a, smul_mod P b, (ZMod.natCast_eq_natCast_iff' a b n).mp h]

theorem lin_comb (P : Pt 7) (u1 u2 d : ℕ) : u1 • P + u2 • (d • P) = (u1 + u2 * d) • P := by
  rw [← mul_nsmul, add_nsmul, mul_comm d u2]

theorem val_cast_n (a : ZMod n) : ((a.val : ℕ) : ZMod n) = a := ZMod.natCast_zmod_val a

theorem half_le (s : ℕ) (hs : s < n) : (if n / 2 < s then n - s else s) ≤ n / 2 := by
  have hn : n % 2 = 1 := by decide
  split <;> omega

theorem ecdsaSignK_sound (d e k : ℕ) (hd1 : 1 ≤ d) (hdn : d < n) (r s recid : ℕ)
    (h : ecdsaSignK d e k = some (r, s, recid)) : ecdsaValidLowS (d • G) e r s = true := by
  unfold ecdsaSignK at h
  rcases hK : (k • G : Pt 7) with _ | ⟨x, y, hxy⟩
  · rw [hK] at h
    exact absurd h (by simp)
  rw [hK] at h
  simp only at h
  generalize hs0 : ((k : ZMod n)⁻¹ * ((e + x.val % n * d : ℕ) : ZMod n)).val = s0 at h
  split at h
  · exact absurd h (by simp)
  rename_i hz
  simp only [not_or] at hz
  obtain ⟨hr0, hs00⟩ := hz
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hr, hs, -⟩ := h
  have hrn : r < n := hr ▸ Nat.mod_lt _ (by decide)
  have hs0n : s0 < n := hs0 ▸ ZMod.val_lt _
  have hsl : s ≤ n / 2 := hs ▸ half_le s0 hs0n
  have hsn : s < n := by omega
  have hs1 : 1 ≤ s := by rw [← hs]; split <;> omega
  unfold ecdsaValidLowS ecdsaValid
  rw [decide_eq_true hsl, Bool.true_and, ite_eq_left ⟨by omega, hrn, hs1, hsn⟩]
  simp only
  have hk0 : (k : ZMod n) ≠ 0 := by
    intro h0
    rw [h0, inv_zero, zero_mul, ZMod.val_zero] at hs0
    exact hs00 hs0.symm
  have hS0 : ((s0 : ℕ) : ZMod n) = (k : ZMod n)⁻¹ * ((e + r * d : ℕ) : ZMod n) := by
    rw [← hs0, val_cast_n, hr]
  have hS0z : ((s0 : ℕ) : ZMod n) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hs00 (Nat.eq_zero_of_dvd_of_lt h0 hs0n)
  have hE : ((e + r * d : ℕ) : ZMod n) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hS0
    exact hS0z hS0
  have hu : ∀ (σ : ZMod n), ((s : ℕ) : ZMod n) = σ * (s0 : ZMod n) → σ * σ = 1 →
      (((((e % n : ℕ) : ZMod n) * ((s : ℕ) : ZMod n)⁻¹).val +
        (((r : ℕ) : ZMod n) * ((s : ℕ) : ZMod n)⁻¹).val * d : ℕ) : ZMod n) = σ * (k : ZMod n) := by
    intro σ hS hσ
    have hσ0 : σ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hσ
      exact zero_ne_one hσ
    push_cast
    rw [val_cast_n, val_cast_n, ZMod.natCast_mod, hS, hS0]
    push_cast at hE ⊢
    field_simp
    linear_combination (-1 : ZMod n) * hσ
  by_cases hhi : n / 2 < s0
  · rw [ite_eq_left hhi] at hs
    have hSv : ((s : ℕ) : ZMod n) = (-1) * (s0 : ZMod n) := by
      rw [← hs, Nat.cast_sub (le_of_lt hs0n), ZMod.natCast_self]
      ring
    have hc := hu (-1) hSv (by ring)
    rw [lin_comb]
    generalize hU : (((e % n : ℕ) : ZMod n) * ((s : ℕ) : ZMod n)⁻¹).val +
      (((r : ℕ) : ZMod n) * ((s : ℕ) : ZMod n)⁻¹).val * d = U at hc ⊢
    have h0 : ((U + k : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
      push_cast
      rw [hc]
      ring
    have h1 := smul_cast G _ 0 h0
    rw [zero_nsmul, add_nsmul] at h1
    rw [eq_neg_of_add_eq_zero_left h1, hK]
    obtain ⟨h', e'⟩ := neg_some_pt x y hxy
    rw [e']
    simp only [decide_eq_true_eq]
    exact hr
  · rw [ite_eq_right hhi] at hs
    have hSv : ((s : ℕ) : ZMod n) = 1 * (s0 : ZMod n) := by rw [← hs, one_mul]
    have hc := hu 1 hSv (by ring)
    rw [lin_comb, smul_cast G _ k (by rw [hc, one_mul]), hK]
    simp only [decide_eq_true_eq]
    exact hr

end Sign
