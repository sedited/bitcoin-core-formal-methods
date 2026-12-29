import Spec.Curve

namespace Spec

open WeierstrassCurve.Affine

theorem jac_on (b X Y Z : F) (hZ : Z ≠ 0) (h : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    (Y / Z ^ 3) ^ 2 = (X / Z ^ 2) ^ 3 + b := by
  field_simp
  linear_combination h

noncomputable def ptJ (b X Y Z : F) : Pt b :=
  if h : b ≠ 0 ∧ Z ≠ 0 ∧ Y ^ 2 = X ^ 3 + b * Z ^ 6 then mk b h.1 (X / Z ^ 2) (Y / Z ^ 3) (jac_on b X Y Z h.2.1 h.2.2)
  else 0

def OnJ (b X Y Z : F) : Prop := Y ^ 2 = X ^ 3 + b * Z ^ 6

theorem ptJ_some {b X Y Z : F} (hb : b ≠ 0) (hZ : Z ≠ 0) (h : OnJ b X Y Z) :
    ptJ b X Y Z = .some (X / Z ^ 2) (Y / Z ^ 3) (nonsingular_of b _ _ hb (jac_on b X Y Z hZ h)) := by
  unfold ptJ
  rw [dite_eq_left ⟨hb, hZ, h⟩]
  rfl

theorem onJ_of {b X Y Z x y : F} (_hZ : Z ≠ 0) (hx : X = x * Z ^ 2) (hy : Y = y * Z ^ 3) (hQ : y ^ 2 = x ^ 3 + b) :
    OnJ b X Y Z := by
  unfold OnJ
  subst hx hy
  linear_combination Z ^ 6 * hQ

theorem ptJ_of {b X Y Z x y : F} (hb : b ≠ 0) (hZ : Z ≠ 0) (hx : X = x * Z ^ 2) (hy : Y = y * Z ^ 3)
    (hQ : (Eb b).toAffine.Nonsingular x y) : ptJ b X Y Z = .some x y hQ := by
  have hq : y ^ 2 = x ^ 3 + b := (nonsingular_iff b x y hb).mp hQ
  rw [ptJ_some hb hZ (onJ_of hZ hx hy hq)]
  congr 1
  · rw [hx]; field_simp
  · rw [hy]; field_simp

theorem ptJ_and {b X Y Z x y : F} (hb : b ≠ 0) (hZ : Z ≠ 0) (hx : X = x * Z ^ 2) (hy : Y = y * Z ^ 3)
    (hQ : (Eb b).toAffine.Nonsingular x y) : OnJ b X Y Z ∧ ptJ b X Y Z = .some x y hQ :=
  ⟨onJ_of hZ hx hy ((nonsingular_iff b x y hb).mp hQ), ptJ_of hb hZ hx hy hQ⟩

theorem ptJ_zero {b X Y : F} : ptJ b X Y 0 = 0 := by
  unfold ptJ
  rw [dite_eq_right (by simp)]

theorem ptJ_scale (b X Y Z c : F) (hc : c ≠ 0) : ptJ b (c ^ 2 * X) (c ^ 3 * Y) (c * Z) = ptJ b X Y Z := by
  unfold ptJ
  by_cases h : b ≠ 0 ∧ Z ≠ 0 ∧ Y ^ 2 = X ^ 3 + b * Z ^ 6
  · have h' : b ≠ 0 ∧ c * Z ≠ 0 ∧ (c ^ 3 * Y) ^ 2 = (c ^ 2 * X) ^ 3 + b * (c * Z) ^ 6 :=
      ⟨h.1, mul_ne_zero hc h.2.1, by linear_combination c ^ 6 * h.2.2⟩
    rw [dite_eq_left h, dite_eq_left h']
    unfold mk
    congr 1 <;> field_simp
  · have h' : ¬ (b ≠ 0 ∧ c * Z ≠ 0 ∧ (c ^ 3 * Y) ^ 2 = (c ^ 2 * X) ^ 3 + b * (c * Z) ^ 6) := by
      rintro ⟨h1, h2, h3⟩
      have hZ : Z ≠ 0 := right_ne_zero_of_mul h2
      refine h ⟨h1, hZ, ?_⟩
      have : c ^ 6 * (Y ^ 2 - (X ^ 3 + b * Z ^ 6)) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp this with h4 | h4
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h4) hc
      · exact sub_eq_zero.mp h4
    rw [dite_eq_right h, dite_eq_right h']

theorem ptJ_neg (b X Y Z : F) : ptJ b X (-Y) Z = -ptJ b X Y Z := by
  unfold ptJ
  by_cases h : b ≠ 0 ∧ Z ≠ 0 ∧ Y ^ 2 = X ^ 3 + b * Z ^ 6
  · have h' : b ≠ 0 ∧ Z ≠ 0 ∧ (-Y) ^ 2 = X ^ 3 + b * Z ^ 6 := ⟨h.1, h.2.1, by rw [neg_sq]; exact h.2.2⟩
    rw [dite_eq_left h, dite_eq_left h']
    unfold mk
    rw [Point.neg_some]
    congr 1
    simp [Eb, neg_div]
  · have h' : ¬ (b ≠ 0 ∧ Z ≠ 0 ∧ (-Y) ^ 2 = X ^ 3 + b * Z ^ 6) := by rwa [neg_sq]
    rw [dite_eq_right h, dite_eq_right h']
    rfl

theorem onJ_iff {b x y Z : F} (hZ : Z ≠ 0) : OnJ b (x * Z ^ 2) (y * Z ^ 3) Z ↔ y ^ 2 = x ^ 3 + b := by
  unfold OnJ
  constructor
  · intro h
    have : Z ^ 6 * (y ^ 2 - (x ^ 3 + b)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h4 | h4
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h4) hZ
    · exact sub_eq_zero.mp h4
  · intro h
    linear_combination Z ^ 6 * h

theorem ptJ_some' {b x y Z : F} (hb : b ≠ 0) (hZ : Z ≠ 0) (h : y ^ 2 = x ^ 3 + b) :
    ptJ b (x * Z ^ 2) (y * Z ^ 3) Z = .some x y (nonsingular_of b x y hb h) :=
  ptJ_of hb hZ rfl rfl _

theorem exJ (X Z : F) (k : ℕ) (hZ : Z ≠ 0) : ∃ x, X = x * Z ^ k := ⟨X / Z ^ k, by field_simp⟩

theorem ptJ_add (b X1 Y1 Z1 X2 Y2 Z2 : F) (hb : b ≠ 0) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) (h1 : OnJ b X1 Y1 Z1)
    (h2 : OnJ b X2 Y2 Z2) (hh : X2 * Z1 ^ 2 - X1 * Z2 ^ 2 ≠ 0) :
    let u1 := X1 * Z2 ^ 2
    let s1 := Y1 * Z2 ^ 3
    let h := X2 * Z1 ^ 2 - u1
    let i := s1 - Y2 * Z1 ^ 3
    let X3 := i ^ 2 - h ^ 3 - 2 * (u1 * h ^ 2)
    OnJ b X3 ((X3 - u1 * h ^ 2) * i - h ^ 3 * s1) (Z1 * Z2 * h) ∧
      ptJ b X3 ((X3 - u1 * h ^ 2) * i - h ^ 3 * s1) (Z1 * Z2 * h) = ptJ b X1 Y1 Z1 + ptJ b X2 Y2 Z2 := by
  intro u1 s1 h i X3
  obtain ⟨x1, rfl⟩ := exJ X1 Z1 2 hZ1
  obtain ⟨y1, rfl⟩ := exJ Y1 Z1 3 hZ1
  obtain ⟨x2, rfl⟩ := exJ X2 Z2 2 hZ2
  obtain ⟨y2, rfl⟩ := exJ Y2 Z2 3 hZ2
  rw [onJ_iff hZ1] at h1
  rw [onJ_iff hZ2] at h2
  rw [ptJ_some' hb hZ1 h1, ptJ_some' hb hZ2 h2]
  have hx : x1 ≠ x2 := by
    intro e
    apply hh
    rw [e]
    ring
  have hx' : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  rw [Point.add_of_X_ne hx]
  have hz : Z1 * Z2 * h ≠ 0 := mul_ne_zero (mul_ne_zero hZ1 hZ2) hh
  apply ptJ_and hb hz
  · simp only [addX, slope_of_X_ne hx, Eb, X3, i, h, u1, s1]
    field_simp
    ring
  · simp only [addY, negY, negAddY, addX, slope_of_X_ne hx, Eb, X3, i, h, u1, s1]
    field_simp
    ring

theorem ptJ_dbl (b X Y Z : F) (hb : b ≠ 0) (hZ : Z ≠ 0) (hY : Y ≠ 0) (h : OnJ b X Y Z) :
    let L := 3 * X ^ 2 / 2
    let S := Y ^ 2
    let T := -(X * S)
    let X3 := L ^ 2 + 2 * T
    OnJ b X3 (-(L * (X3 + T) + S ^ 2)) (Y * Z) ∧
      ptJ b X3 (-(L * (X3 + T) + S ^ 2)) (Y * Z) = ptJ b X Y Z + ptJ b X Y Z := by
  intro L S T X3
  obtain ⟨x, rfl⟩ := exJ X Z 2 hZ
  obtain ⟨y, rfl⟩ := exJ Y Z 3 hZ
  rw [onJ_iff hZ] at h
  rw [ptJ_some' hb hZ h]
  have hy : y ≠ 0 := by rintro rfl; simp at hY
  have hy2 : y ≠ (Eb b).toAffine.negY x y := by
    simp only [negY, Eb, zero_mul, sub_zero]
    intro e
    apply hy
    have : (2 : F) * y = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h2 | h2
    · exact absurd h2 two_ne
    · exact h2
  have h2 := two_ne
  have hs : (Eb b).toAffine.slope x x y y = 3 * x ^ 2 / (2 * y) := by
    rw [slope_of_Y_ne rfl hy2]
    simp only [negY, Eb]
    congr 1 <;> ring
  rw [Point.add_self_of_Y_ne hy2]
  have hz : y * Z ^ 3 * Z ≠ 0 := mul_ne_zero hY hZ
  apply ptJ_and hb hz
  · rw [addX, hs]
    simp only [Eb, X3, T, S, L]
    field_simp
    ring
  · rw [addY, negAddY, addX, hs]
    simp only [negY, Eb, X3, T, S, L]
    field_simp
    ring

theorem ptJ_norm (b x y Z : F) (hZ : Z ≠ 0) : ptJ b (x * Z ^ 2) (y * Z ^ 3) Z = ptJ b x y 1 := by
  have h := ptJ_scale b x y 1 Z hZ
  rw [mul_one] at h
  rw [← h, mul_comm x, mul_comm y]

theorem ptJ_eq_of (b X1 Y1 Z1 X2 Y2 Z2 : F) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (hh : X2 * Z1 ^ 2 - X1 * Z2 ^ 2 = 0) (hi : Y1 * Z2 ^ 3 - Y2 * Z1 ^ 3 = 0) :
    ptJ b X1 Y1 Z1 = ptJ b X2 Y2 Z2 := by
  obtain ⟨x1, rfl⟩ := exJ X1 Z1 2 hZ1
  obtain ⟨y1, rfl⟩ := exJ Y1 Z1 3 hZ1
  obtain ⟨x2, rfl⟩ := exJ X2 Z2 2 hZ2
  obtain ⟨y2, rfl⟩ := exJ Y2 Z2 3 hZ2
  have ex : x1 = x2 := by
    have : Z1 ^ 2 * Z2 ^ 2 * (x2 - x1) = 0 := by linear_combination hh
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero (pow_ne_zero 2 hZ1) (pow_ne_zero 2 hZ2))
    · exact (sub_eq_zero.mp h).symm
  have ey : y1 = y2 := by
    have : Z1 ^ 3 * Z2 ^ 3 * (y1 - y2) = 0 := by linear_combination hi
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero (pow_ne_zero 3 hZ1) (pow_ne_zero 3 hZ2))
    · exact sub_eq_zero.mp h
  subst ex ey
  rw [ptJ_norm b x1 y1 Z1 hZ1, ptJ_norm b x1 y1 Z2 hZ2]

theorem ptJ_add_opp (b X1 Y1 Z1 X2 Y2 Z2 : F) (hb : b ≠ 0) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) (h1 : OnJ b X1 Y1 Z1)
    (h2 : OnJ b X2 Y2 Z2) (hh : X2 * Z1 ^ 2 - X1 * Z2 ^ 2 = 0) (hi : Y1 * Z2 ^ 3 - Y2 * Z1 ^ 3 ≠ 0) :
    ptJ b X1 Y1 Z1 + ptJ b X2 Y2 Z2 = 0 := by
  obtain ⟨x1, rfl⟩ := exJ X1 Z1 2 hZ1
  obtain ⟨y1, rfl⟩ := exJ Y1 Z1 3 hZ1
  obtain ⟨x2, rfl⟩ := exJ X2 Z2 2 hZ2
  obtain ⟨y2, rfl⟩ := exJ Y2 Z2 3 hZ2
  rw [onJ_iff hZ1] at h1
  rw [onJ_iff hZ2] at h2
  rw [ptJ_some' hb hZ1 h1, ptJ_some' hb hZ2 h2]
  have ex : x1 = x2 := by
    have : Z1 ^ 2 * Z2 ^ 2 * (x2 - x1) = 0 := by linear_combination hh
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero (pow_ne_zero 2 hZ1) (pow_ne_zero 2 hZ2))
    · exact (sub_eq_zero.mp h).symm
  have ny : y1 ≠ y2 := by
    rintro rfl
    apply hi
    ring
  subst ex
  have ey : y1 = -y2 := by
    have : (y1 - y2) * (y1 + y2) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) ny
    · exact eq_neg_of_add_eq_zero_left h
  apply Point.add_of_Y_eq rfl
  simp [negY, Eb, ey]

theorem ptJ_add_eq (b X1 Y1 Z1 X2 Y2 Z2 u1 s1 h i X3 Y3 Z3 : F) (hb : b ≠ 0) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (h1 : OnJ b X1 Y1 Z1) (h2 : OnJ b X2 Y2 Z2) (hu : u1 = X1 * Z2 ^ 2) (hs : s1 = Y1 * Z2 ^ 3)
    (hh : h = X2 * Z1 ^ 2 - u1) (hi : i = s1 - Y2 * Z1 ^ 3) (h0 : h ≠ 0) (hx : X3 = i ^ 2 - h ^ 3 - 2 * (u1 * h ^ 2))
    (hy : Y3 = (X3 - u1 * h ^ 2) * i - h ^ 3 * s1) (hz : Z3 = Z1 * Z2 * h) :
    OnJ b X3 Y3 Z3 ∧ ptJ b X3 Y3 Z3 = ptJ b X1 Y1 Z1 + ptJ b X2 Y2 Z2 := by
  subst hu hs hh hi hx hy hz
  exact ptJ_add b X1 Y1 Z1 X2 Y2 Z2 hb hZ1 hZ2 h1 h2 h0

theorem ptJ_dbl_eq (b X Y Z X3 Y3 Z3 : F) (hb : b ≠ 0) (hZ : Z ≠ 0) (hY : Y ≠ 0) (h : OnJ b X Y Z)
    (hx : X3 = (3 * X ^ 2 / 2) ^ 2 + 2 * -(X * Y ^ 2)) (hy : Y3 = -((3 * X ^ 2 / 2) * (X3 + -(X * Y ^ 2)) + (Y ^ 2) ^ 2))
    (hz : Z3 = Y * Z) : OnJ b X3 Y3 Z3 ∧ ptJ b X3 Y3 Z3 = ptJ b X Y Z + ptJ b X Y Z := by
  subst hx hy hz
  exact ptJ_dbl b X Y Z hb hZ hY h

end Spec
