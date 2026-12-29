import Rep.Jac

namespace Spec

open WeierstrassCurve.Affine

theorem psi_ns {b C x y : F} (hb : b ≠ 0) (hC : C ≠ 0) (h : (Eb b).toAffine.Nonsingular x y) :
    (Eb (b * C ^ 6)).toAffine.Nonsingular (C ^ 2 * x) (C ^ 3 * y) := by
  rw [nonsingular_iff _ _ _ hb] at h
  rw [nonsingular_iff _ _ _ (mul_ne_zero hb (pow_ne_zero 6 hC))]
  linear_combination C ^ 6 * h

theorem psi_inv_ns {b C x y : F} (hb : b ≠ 0) (hC : C ≠ 0) (h : (Eb (b * C ^ 6)).toAffine.Nonsingular x y) :
    (Eb b).toAffine.Nonsingular (x / C ^ 2) (y / C ^ 3) := by
  rw [nonsingular_iff _ _ _ (mul_ne_zero hb (pow_ne_zero 6 hC))] at h
  rw [nonsingular_iff _ _ _ hb]
  field_simp
  linear_combination h

def psiF (b C : F) (hb : b ≠ 0) (hC : C ≠ 0) : Pt b → Pt (b * C ^ 6)
  | .zero => .zero
  | .some x y h => .some (C ^ 2 * x) (C ^ 3 * y) (psi_ns hb hC h)

def psiG (b C : F) (hb : b ≠ 0) (hC : C ≠ 0) : Pt (b * C ^ 6) → Pt b
  | .zero => .zero
  | .some x y h => .some (x / C ^ 2) (y / C ^ 3) (psi_inv_ns hb hC h)

theorem psi_add (b C : F) (hb : b ≠ 0) (hC : C ≠ 0) (P Q : Pt b) :
    psiF b C hb hC (P + Q) = psiF b C hb hC P + psiF b C hb hC Q := by
  rcases P with _ | ⟨x1, y1, h1⟩
  · rfl
  rcases Q with _ | ⟨x2, y2, h2⟩
  · rfl
  have hC2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hC
  have hC3 : C ^ 3 ≠ 0 := pow_ne_zero 3 hC
  by_cases hxy : x1 = x2 ∧ y1 = (Eb b).toAffine.negY x2 y2
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    symm
    apply Point.add_of_Y_eq
    · rw [hxy.1]
    · simp only [negY, Eb] at hxy ⊢
      rw [hxy.2]
      ring
  · have hxy' : ¬ (C ^ 2 * x1 = C ^ 2 * x2 ∧ C ^ 3 * y1 = (Eb (b * C ^ 6)).toAffine.negY (C ^ 2 * x2) (C ^ 3 * y2)) := by
      rintro ⟨e1, e2⟩
      apply hxy
      refine ⟨mul_left_cancel₀ hC2 e1, ?_⟩
      simp only [negY, Eb] at e2 ⊢
      apply mul_left_cancel₀ hC3
      linear_combination e2
    rw [Point.add_some hxy]
    simp only [psiF]
    rw [Point.add_some hxy']
    have hs : (Eb (b * C ^ 6)).toAffine.slope (C ^ 2 * x1) (C ^ 2 * x2) (C ^ 3 * y1) (C ^ 3 * y2) =
        C * (Eb b).toAffine.slope x1 x2 y1 y2 := by
      by_cases hx : x1 = x2
      · subst hx
        have hy : y1 ≠ (Eb b).toAffine.negY x1 y2 := fun e => hxy ⟨rfl, e⟩
        have hy' : C ^ 3 * y1 ≠ (Eb (b * C ^ 6)).toAffine.negY (C ^ 2 * x1) (C ^ 3 * y2) :=
          fun e => hxy' ⟨rfl, e⟩
        have hyy : y2 = y1 := by
          have q1 := (nonsingular_iff b x1 y1 hb).mp h1
          have q2 := (nonsingular_iff b x1 y2 hb).mp h2
          have : (y2 - y1) * (y2 + y1) = 0 := by linear_combination q2 - q1
          rcases mul_eq_zero.mp this with h | h
          · exact sub_eq_zero.mp h
          · exact absurd (by simp only [negY, Eb]; linear_combination h) hy
        subst hyy
        have hd : y2 + y2 ≠ 0 := by
          intro e
          apply hy
          simp only [negY, Eb]
          linear_combination e
        rw [slope_of_Y_ne rfl hy, slope_of_Y_ne rfl hy']
        simp only [negY, Eb]
        rw [show C ^ 3 * y2 - (-(C ^ 3 * y2) - 0 * (C ^ 2 * x1) - 0) = C ^ 3 * (y2 + y2) by ring,
          show y2 - (-y2 - 0 * x1 - 0) = y2 + y2 by ring]
        field_simp
        ring
      · have hx' : C ^ 2 * x1 ≠ C ^ 2 * x2 := fun e => hx (mul_left_cancel₀ hC2 e)
        have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
        rw [slope_of_X_ne hx, slope_of_X_ne hx', show C ^ 2 * x1 - C ^ 2 * x2 = C ^ 2 * (x1 - x2) by ring,
          show C ^ 3 * y1 - C ^ 3 * y2 = C ^ 3 * (y1 - y2) by ring]
        field_simp
    congr 1
    · simp only [addX]
      rw [hs]
      simp only [Eb]
      ring
    · simp only [addY, negAddY, addX, negY]
      rw [hs]
      simp only [Eb]
      ring

def psi (b C : F) (hb : b ≠ 0) (hC : C ≠ 0) : Pt b ≃+ Pt (b * C ^ 6) where
  toFun := psiF b C hb hC
  invFun := psiG b C hb hC
  left_inv := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · simp only [psiF, psiG]
      congr 1 <;> field_simp
  right_inv := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · simp only [psiF, psiG]
      congr 1 <;> field_simp
  map_add' := psi_add b C hb hC

theorem psi_apply (b C : F) (hb : b ≠ 0) (hC : C ≠ 0) (P : Pt b) : psi b C hb hC P = psiF b C hb hC P := rfl

theorem psi_ptJ (b C X Y Z : F) (hb : b ≠ 0) (hC : C ≠ 0) :
    psi b C hb hC (ptJ b X Y Z) = ptJ (b * C ^ 6) X Y (Z / C) := by
  by_cases h : Z ≠ 0 ∧ OnJ b X Y Z
  · have hZ := h.1
    have hZ' : Z / C ≠ 0 := div_ne_zero h.1 hC
    rw [ptJ_some hb h.1 h.2]
    rw [psi_apply]
    simp only [psiF]
    symm
    apply ptJ_of (mul_ne_zero hb (pow_ne_zero 6 hC)) hZ'
    · field_simp
    · field_simp
  · have h' : ¬ (Z / C ≠ 0 ∧ OnJ (b * C ^ 6) X Y (Z / C)) := by
      rintro ⟨h1, h2⟩
      refine h ⟨fun e => h1 (by rw [e, zero_div]), ?_⟩
      unfold OnJ at h2 ⊢
      field_simp at h2
      linear_combination h2
    have e1 : ptJ b X Y Z = 0 := by
      unfold ptJ
      rw [dite_eq_right (fun q => h ⟨q.2.1, q.2.2⟩)]
    have e2 : ptJ (b * C ^ 6) X Y (Z / C) = 0 := by
      unfold ptJ
      rw [dite_eq_right (fun q => h' ⟨q.2.1, q.2.2⟩)]
    rw [e1, e2]
    rfl

end Spec
