import Top.Sig
import SecpOrder.Main

namespace Top

open Spec WeierstrassCurve.Affine

instance : Fact n.Prime := ⟨n_prime⟩

theorem nsmul_neg_val (Q : Pt 7) (a : ZMod n) : (-a).val • Q = -(a.val • Q) := by
  rw [ZMod.neg_val]
  split
  · rename_i h
    subst h
    simp
  · rw [sub_nsmul _ (le_of_lt (ZMod.val_lt a)), SecpOrder.n_smul_eq_zero, zero_add]

theorem n_odd : n / 2 * 2 + 1 = n := by decide

theorem match_neg (R : Pt 7) (r : ℕ) :
    (match -R with
     | .zero => false
     | .some x _ _ => decide (x.val % n = r)) =
    (match R with
     | .zero => false
     | .some x _ _ => decide (x.val % n = r)) := by
  cases R with
  | zero => rfl
  | some x y h => rfl

theorem ecdsaValid_neg (P : Pt 7) (m r s : ℕ) (h1 : 1 ≤ s) (h2 : s < n) :
    ecdsaValid P m r (n - s) = ecdsaValid P m r s := by
  unfold ecdsaValid
  have c : (1 ≤ r ∧ r < n ∧ 1 ≤ n - s ∧ n - s < n) ↔ (1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n) := by omega
  by_cases hc : 1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n
  · rw [ite_eq_left (c.mpr hc), ite_eq_left hc]
    have hw : (((n - s : ℕ) : ZMod n))⁻¹ = -((s : ZMod n))⁻¹ := by
      rw [Nat.cast_sub (le_of_lt h2), ZMod.natCast_self, zero_sub, inv_neg]
    simp only [hw, mul_neg, nsmul_neg_val, ← neg_add]
    exact match_neg _ r
  · rw [ite_eq_right (fun h => hc (c.mp h)), ite_eq_right hc]

theorem ecdsa_normalize (P : Pt 7) (m r s : ℕ) : ecdsaValidLowS P m r (normS s) = ecdsaValid P m r s := by
  have ho := n_odd
  unfold ecdsaValidLowS normS
  by_cases hs : s < n
  · by_cases h : n / 2 < s
    · rw [ite_eq_left h, ecdsaValid_neg P m r s (by omega) hs]
      have : n - s ≤ n / 2 := by omega
      simp [this]
    · rw [ite_eq_right h]
      have : s ≤ n / 2 := by omega
      simp [this]
  · rw [ite_eq_left (by omega), show n - s = 0 by omega]
    unfold ecdsaValid
    simp only [show ¬ (1 ≤ r ∧ r < n ∧ 1 ≤ 0 ∧ 0 < n) by omega, show ¬ (1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n) by omega,
      ite_false, Bool.and_false]

end Top
