import Rep.Jac

namespace Group

open Spec WeierstrassCurve.Affine

theorem common_x (x1 x2 Z1 Malt lam : F) :
    (lam * Malt * Z1) ^ 2 + -(Z1 ^ 2 * (x1 + x2)) * Malt ^ 2 = (lam ^ 2 - x1 - x2) * (Z1 * Malt) ^ 2 := by
  ring

theorem common_y (x1 y1 x2 y2 Z1 Malt lam : F) (hc : lam * (x2 - x1) + 2 * y1 = y1 + y2)
    (hM : Z1 ^ 3 * (y1 + y2) = 0 ∨ Malt = Z1 ^ 3 * (y1 + y2)) :
    -((2 * ((lam * Malt * Z1) ^ 2 + -(Z1 ^ 2 * (x1 + x2)) * Malt ^ 2) + -(Z1 ^ 2 * (x1 + x2)) * Malt ^ 2) *
        (lam * Malt * Z1) + (Z1 ^ 3 * (y1 + y2)) ^ 3 * Malt) / 2 =
      -(lam * ((lam ^ 2 - x1 - x2) - x1) + y1) * (Z1 * Malt) ^ 3 := by
  rw [div_eq_iff two_ne]
  rcases hM with h | h
  · linear_combination (Z1 ^ 3 * Malt ^ 3) * hc + (Malt ^ 3 - (Z1 ^ 3 * (y1 + y2)) ^ 2 * Malt) * h
  · linear_combination (Z1 ^ 3 * Malt ^ 3) * hc + (Malt * (Z1 ^ 3 * (y1 + y2)) * (Malt + Z1 ^ 3 * (y1 + y2))) * h

theorem final_pt (b x1 y1 x2 y2 Z1 Malt lam X3 Y3 Z3 : F) (hb : b ≠ 0) (hz : Z3 ≠ 0)
    (hc : lam * (x2 - x1) + 2 * y1 = y1 + y2) (hM : Z1 ^ 3 * (y1 + y2) = 0 ∨ Malt = Z1 ^ 3 * (y1 + y2))
    (hX : X3 = (lam * Malt * Z1) ^ 2 + -(Z1 ^ 2 * (x1 + x2)) * Malt ^ 2)
    (hY : Y3 = -((2 * X3 + -(Z1 ^ 2 * (x1 + x2)) * Malt ^ 2) * (lam * Malt * Z1) + (Z1 ^ 3 * (y1 + y2)) ^ 3 * Malt) / 2)
    (hZ : Z3 = Z1 * Malt) (hQ : (Eb b).toAffine.Nonsingular ((Eb b).toAffine.addX x1 x2 lam)
      ((Eb b).toAffine.addY x1 x2 y1 lam)) :
    OnJ b X3 Y3 Z3 ∧ ptJ b X3 Y3 Z3 = .some _ _ hQ := by
  apply ptJ_and hb hz
  · simp only [addX, Eb, zero_mul, add_zero, sub_zero]
    rw [hX, hZ, common_x]
  · simp only [addY, negY, negAddY, addX, Eb, zero_mul, add_zero, sub_zero]
    rw [hY, hX, hZ, common_y x1 y1 x2 y2 Z1 Malt lam hc hM]

theorem add_ge_alg (b X1 Y1 Z1 x2 y2 U2 S2 T M R Ralt Malt n X3 Y3 Z3 : F) (hb : b ≠ 0) (hZ1 : Z1 ≠ 0)
    (h1 : OnJ b X1 Y1 Z1) (h2 : OnJ b x2 y2 1) (hU2 : U2 = x2 * Z1 ^ 2) (hS2 : S2 = y2 * Z1 ^ 3)
    (hT : T = X1 + U2) (hMd : M = Y1 + S2) (hR : R = T ^ 2 + X1 * -U2)
    (hRa : Ralt = if M = 0 then 2 * Y1 else R) (hMa : Malt = if M = 0 then -U2 + X1 else M)
    (hn : n = if M = 0 then M else (Malt ^ 2) ^ 2)
    (hX : X3 = Ralt ^ 2 + -T * Malt ^ 2) (hY : Y3 = -((2 * X3 + -T * Malt ^ 2) * Ralt + n) / 2)
    (hZ : Z3 = Z1 * Malt) :
    (Z3 = 0 → ptJ b X1 Y1 Z1 + ptJ b x2 y2 1 = 0) ∧
      (Z3 ≠ 0 → OnJ b X3 Y3 Z3 ∧ ptJ b X3 Y3 Z3 = ptJ b X1 Y1 Z1 + ptJ b x2 y2 1) := by
  obtain ⟨x1, rfl⟩ := exJ X1 Z1 2 hZ1
  obtain ⟨y1, rfl⟩ := exJ Y1 Z1 3 hZ1
  rw [onJ_iff hZ1] at h1
  have h2' : y2 ^ 2 = x2 ^ 3 + b := by unfold OnJ at h2; linear_combination h2
  have hq : ptJ b x2 y2 1 = .some x2 y2 (nonsingular_of b x2 y2 hb h2') := by
    have := ptJ_some' (b := b) (x := x2) (y := y2) (Z := 1) hb one_ne_zero h2'
    simp only [one_pow, mul_one] at this
    exact this
  rw [ptJ_some' hb hZ1 h1, hq]
  have hT' : T = Z1 ^ 2 * (x1 + x2) := by rw [hT, hU2]; ring
  have hM' : M = Z1 ^ 3 * (y1 + y2) := by rw [hMd, hS2]; ring
  have hZ3 : Z1 ^ 3 ≠ 0 := pow_ne_zero 3 hZ1
  have hZ2 : Z1 ^ 2 ≠ 0 := pow_ne_zero 2 hZ1
  have h2n : (2 : F) ≠ 0 := two_ne
  by_cases hm : y1 + y2 = 0
  · have hM0 : M = 0 := by rw [hM', hm, mul_zero]
    rw [ite_eq_left hM0] at hRa hMa hn
    obtain rfl : y2 = -y1 := by linear_combination hm
    have hMa' : Malt = Z1 ^ 2 * (x1 - x2) := by rw [hMa, hU2]; ring
    by_cases hx : x1 = x2
    · subst hx
      refine ⟨fun _ => ?_, fun hz => absurd (by rw [hZ, hMa']; ring) hz⟩
      apply Point.add_of_Y_eq rfl
      simp [negY, Eb]
    · have hx' : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
      have hz : Z3 ≠ 0 := by rw [hZ, hMa']; exact mul_ne_zero hZ1 (mul_ne_zero hZ2 hx')
      refine ⟨fun h => absurd h hz, fun _ => ?_⟩
      rw [Point.add_of_X_ne hx]
      have hl : (Eb b).toAffine.slope x1 x2 y1 (-y1) = (y1 - -y1) / (x1 - x2) := by
        rw [slope_of_X_ne hx]
      apply final_pt b x1 y1 x2 (-y1) Z1 Malt _ X3 Y3 Z3 hb hz
      · rw [hl]; field_simp; linear_combination hm
      · left; rw [hm, mul_zero]
      · rw [hX, hRa, hMa', hT', hl]; field_simp; ring
      · rw [hY, hX, hRa, hn, hMa', hT', hM', hl]; field_simp; ring
      · exact hZ
  · have hM0 : M ≠ 0 := by rw [hM']; exact mul_ne_zero hZ3 hm
    rw [ite_eq_right hM0] at hRa hMa hn
    have hz : Z3 ≠ 0 := by rw [hZ, hMa]; exact mul_ne_zero hZ1 hM0
    refine ⟨fun h => absurd h hz, fun _ => ?_⟩
    have hR' : R = Z1 ^ 4 * (x1 ^ 2 + x1 * x2 + x2 ^ 2) := by rw [hR, hT', hU2]; ring
    by_cases hx : x1 = x2
    · subst hx
      have hy : y1 = y2 := by
        have : (y1 - y2) * (y1 + y2) = 0 := by linear_combination h1 - h2'
        rcases mul_eq_zero.mp this with h | h
        · exact sub_eq_zero.mp h
        · exact absurd h hm
      subst hy
      have hy2 : y1 ≠ (Eb b).toAffine.negY x1 y1 := by
        simp only [negY, Eb, zero_mul, sub_zero]
        intro e
        apply hm
        linear_combination e
      rw [Point.add_self_of_Y_ne hy2]
      have h2y : (2 : F) * y1 ≠ 0 := by intro e; apply hm; linear_combination e
      have hy0 : y1 ≠ 0 := by intro e; apply h2y; rw [e, mul_zero]
      have hl : (Eb b).toAffine.slope x1 x1 y1 y1 = 3 * x1 ^ 2 / (2 * y1) := by
        rw [slope_of_Y_ne rfl hy2]
        simp only [negY, Eb]
        congr 1 <;> ring
      apply final_pt b x1 y1 x1 y1 Z1 Malt _ X3 Y3 Z3 hb hz
      · rw [hl]; ring
      · right; rw [hMa, hM']
      · rw [hX, hRa, hMa, hR', hT', hM', hl]; field_simp; ring
      · rw [hY, hX, hRa, hn, hMa, hR', hT', hM', hl]; field_simp; ring
      · exact hZ
    · have hx' : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
      rw [Point.add_of_X_ne hx]
      have key : (y1 - y2) * (y1 + y2) = (x1 - x2) * (x1 ^ 2 + x1 * x2 + x2 ^ 2) := by
        linear_combination h1 - h2'
      have hl : (Eb b).toAffine.slope x1 x2 y1 y2 = (x1 ^ 2 + x1 * x2 + x2 ^ 2) / (y1 + y2) := by
        rw [slope_of_X_ne hx, div_eq_div_iff hx' hm]
        linear_combination key
      apply final_pt b x1 y1 x2 y2 Z1 Malt _ X3 Y3 Z3 hb hz
      · rw [slope_of_X_ne hx]; field_simp; ring
      · right; rw [hMa, hM']
      · rw [hX, hRa, hMa, hR', hT', hM', hl]; field_simp
      · rw [hY, hX, hRa, hn, hMa, hR', hT', hM', hl]; field_simp
      · exact hZ

end Group
