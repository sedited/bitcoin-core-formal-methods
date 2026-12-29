import SecpOrder.Curve

namespace SecpOrder

open Spec (p n Gx Gy G Eb Pt p_prime n_prime seven_ne two_ne)

open WeierstrassCurve WeierstrassCurve.Affine

instance : Finite (WithZero {xy : ZMod p × ZMod p // (Eb 7).toAffine.Nonsingular xy.1 xy.2}) :=
  inferInstanceAs (Finite (Option _))

instance : Finite (Pt 7) := Finite.of_equiv _ (nonsingularPointEquiv (Eb 7).toAffine).symm

theorem fibre_card_le (s : Finset (ZMod p × ZMod p)) (hs : ∀ xy ∈ s, (Eb 7).toAffine.Equation xy.1 xy.2)
    (a : ZMod p) {_ : DecidablePred fun xy : ZMod p × ZMod p => xy.1 = a} :
    (s.filter fun xy => xy.1 = a).card ≤ 2 := by
  rcases Finset.eq_empty_or_nonempty (s.filter fun xy => xy.1 = a) with he | ⟨⟨x0, b⟩, hb⟩
  · rw [he, Finset.card_empty]
    omega
  · rw [Finset.mem_filter] at hb
    obtain ⟨hb, rfl⟩ := hb
    have eb := (equation_iff _ _).mp (hs _ hb)
    calc (s.filter fun xy => xy.1 = x0).card ≤ ({(x0, b), (x0, -b)} : Finset (ZMod p × ZMod p)).card := by
          apply Finset.card_le_card
          rintro ⟨x, y⟩ hxy
          rw [Finset.mem_filter] at hxy
          obtain ⟨hxy, hx⟩ := hxy
          simp only at hx
          subst hx
          have ey := (equation_iff _ _).mp (hs _ hxy)
          have : y ^ 2 = b ^ 2 := by simp only at ey eb; rw [ey, eb]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h <;> simp [h]
      _ ≤ 2 := Finset.card_le_two

theorem card_points_le : Nat.card (Pt 7) ≤ 2 * p + 1 := by
  classical
  rw [Nat.card_congr (nonsingularPointEquiv (Eb 7).toAffine)]
  change Nat.card (Option _) ≤ _
  rw [Finite.card_option]
  have h : Nat.card {xy : ZMod p × ZMod p // (Eb 7).toAffine.Nonsingular xy.1 xy.2} ≤ 2 * p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    generalize hs : (Finset.univ.filter fun xy : ZMod p × ZMod p => (Eb 7).toAffine.Nonsingular xy.1 xy.2) = s
    have hE : ∀ xy ∈ s, (Eb 7).toAffine.Equation xy.1 xy.2 := by
      intro xy hxy
      rw [← hs, Finset.mem_filter] at hxy
      exact hxy.2.1
    have hc : s.card ≤ 2 * (Finset.univ : Finset (ZMod p)).card :=
      Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ _ => Finset.mem_univ _) 2
        (fun a _ => fibre_card_le s hE a)
    rwa [Finset.card_univ, ZMod.card] at hc
  exact Nat.add_le_add_right h 1

end SecpOrder
