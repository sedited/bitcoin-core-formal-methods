import Ell.Decode

namespace Spec

open MagConst Field Top

theorem cube_pow : Prime.powMod (p - 7) ((p - 1) / 3) p ≠ 1 := by decide +kernel

theorem e3_lt : (p - 1) / 3 < 2 ^ 300 := by decide +kernel

theorem g_ne (u : F) : u ^ 3 + 7 ≠ 0 := by
  intro h
  have hu : u ≠ 0 := by
    rintro rfl
    exact seven_ne (by linear_combination h)
  have e1 : (u ^ 3) ^ ((p - 1) / 3) = 1 := by
    rw [← pow_mul, show 3 * ((p - 1) / 3) = p - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one hu
  have e2 : u ^ 3 = ((p - 7 : ℕ) : F) := by
    rw [Nat.cast_sub (by decide), ZMod.natCast_self]; push_cast; linear_combination h
  rw [e2, natCast_pow_eq _ _ e3_lt] at e1
  rw [← (Nat.cast_one (R := F)), ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Spec.powMod_lt _ _),
    Nat.mod_eq_of_lt (by decide)] at e1
  exact cube_pow e1

theorem m3_ne' : (2 * (C1 : F) + 1) ≠ 0 := by
  rw [← m3sqrt_eq]; exact m3_ne

theorem t_ne (u v w : F) (hw : w ≠ 0) (hr : w ^ 2 * (u ^ 2 + u * v + v ^ 2) = -(u ^ 3 + 7)) :
    w * ((C1 : F) * u - v) ≠ 0 := by
  intro h
  have hv : v = (C1 : F) * u := by
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hw
    · linear_combination -h
  apply g_ne u
  rw [hv] at hr
  linear_combination hr - w ^ 2 * u ^ 2 * C1_rel

theorem p_eq (u v w : F) (hr : w ^ 2 * (u ^ 2 + u * v + v ^ 2) = -(u ^ 3 + 7)) :
    u ^ 3 + 7 + (w * ((C1 : F) * u - v)) ^ 2 = -(w ^ 2 * u * (((C1 : F) + 2) * u + (2 * (C1 : F) + 1) * v)) := by
  linear_combination hr + w ^ 2 * u ^ 2 * C1_rel

theorem p_ne (u v w : F) (hu : u ≠ 0) (hw : w ≠ 0) (hr : w ^ 2 * (u ^ 2 + u * v + v ^ 2) = -(u ^ 3 + 7)) :
    u ^ 3 + 7 + (w * ((C1 : F) * u - v)) ^ 2 ≠ 0 := by
  rw [p_eq u v w hr]
  intro h
  have hk : ((C1 : F) + 2) * u + (2 * (C1 : F) + 1) * v = 0 := by
    have h2 : w ^ 2 * u * (((C1 : F) + 2) * u + (2 * (C1 : F) + 1) * v) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd (pow_eq_zero_iff (n := 2) (by decide) |>.mp h4) hw
      · exact absurd h4 hu
    · exact h3
  have hv : (2 * (C1 : F) + 1) * (v - (C1 : F) * u) = 0 := by linear_combination hk - 2 * u * C1_rel
  have hv' : v = (C1 : F) * u := by
    rcases mul_eq_zero.mp hv with h5 | h5
    · exact absurd h5 m3_ne'
    · linear_combination h5
  apply g_ne u
  rw [hv'] at hr
  linear_combination hr - w ^ 2 * u ^ 2 * C1_rel

theorem x3_eq (u v w : F) (hu : u ≠ 0) (hw : w ≠ 0) (hr : w ^ 2 * (u ^ 2 + u * v + v ^ 2) = -(u ^ 3 + 7)) :
    (3 * (w * ((C1 : F) * u - v)) ^ 2 * u ^ 3 - (u ^ 3 + 7 + (w * ((C1 : F) * u - v)) ^ 2) ^ 2) /
      (3 * (w * ((C1 : F) * u - v)) ^ 2 * u ^ 2) = u + w ^ 2 := by
  have ht := t_ne u v w hw hr
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero three_ne (pow_ne_zero 2 ht)) (pow_ne_zero 2 hu)), p_eq u v w hr]
  linear_combination (-4 * w ^ 4 * u ^ 2 * (u ^ 2 + u * v + v ^ 2)) * C1_rel

theorem x2_eq (u v w : F) (hu : u ≠ 0) (hw : w ≠ 0) (hr : w ^ 2 * (u ^ 2 + u * v + v ^ 2) = -(u ^ 3 + 7)) :
    u * ((C1 : F) * (w * ((C1 : F) * u - v)) ^ 2 + (C2 : F) * (u ^ 3 + 7)) /
      (u ^ 3 + 7 + (w * ((C1 : F) * u - v)) ^ 2) = -u - v := by
  rw [div_eq_iff (p_ne u v w hu hw hr), C2_eq]
  have hg : u ^ 3 + 7 = -(w ^ 2 * (u ^ 2 + u * v + v ^ 2)) := by linear_combination hr
  rw [hg]
  linear_combination (w ^ 2 * ((C1 : F) * u ^ 3 - u ^ 2 * v)) * C1_rel

theorem swiftX_t (u t : F) (hu : u ≠ 0) (ht : t ≠ 0) (hp : u ^ 3 + 7 + t ^ 2 ≠ 0) :
    swiftX u t = swiftTail u (t ^ 2) := by
  rw [swiftX_tail, ite_eq_right hu, ite_eq_right ht, ite_eq_right hp]

theorem swiftX_vw (u v w : F) (hu : u ≠ 0) (hw : w ≠ 0) (hr : w ^ 2 * (u ^ 2 + u * v + v ^ 2) = -(u ^ 3 + 7)) :
    swiftX u (w * ((C1 : F) * u - v)) =
      if IsSquare ((u + w ^ 2) ^ 3 + 7) then u + w ^ 2 else if IsSquare ((-u - v) ^ 3 + 7) then -u - v else v := by
  rw [swiftX_t u _ hu (t_ne u v w hw hr) (p_ne u v w hu hw hr)]
  unfold swiftTail
  simp only []
  rw [x3_eq u v w hu hw hr, x2_eq u v w hu hw hr, show -(-u - v + u) = v by ring]

theorem prod_core (g P d n1 n2 n3 c u : F) (hP : P ≠ 0) (hd : d ≠ 0)
    (key : (P * n1 ^ 3 + 7 * P ^ 4) * (P * n2 ^ 3 + 7 * P ^ 4) * d = -(g ^ 2 * P ^ 2) * (d * n3 ^ 3 + 7 * d ^ 4))
    (hc : c ^ 2 * u ^ 2 = -d) :
    IsSquare (((n3 / d) ^ 3 + 7) * ((n2 / P) ^ 3 + 7) * ((n1 / P) ^ 3 + 7)) := by
  have q3 : (n3 / d) ^ 3 + 7 = (d * n3 ^ 3 + 7 * d ^ 4) / d ^ 4 := by field_simp
  have q2 : (n2 / P) ^ 3 + 7 = (P * n2 ^ 3 + 7 * P ^ 4) / P ^ 4 := by field_simp
  have q1 : (n1 / P) ^ 3 + 7 = (P * n1 ^ 3 + 7 * P ^ 4) / P ^ 4 := by field_simp
  rw [q3, q2, q1, div_mul_div_comm, div_mul_div_comm]
  refine ⟨c * u * g * (d * n3 ^ 3 + 7 * d ^ 4) / (d ^ 3 * P ^ 3), ?_⟩
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination ((d * n3 ^ 3 + 7 * d ^ 4) * d ^ 5 * P ^ 6) * key +
    (-(g ^ 2 * (d * n3 ^ 3 + 7 * d ^ 4) ^ 2 * d ^ 4 * P ^ 8)) * hc

theorem prod_sq_gen (u s a : F) (ha : a ^ 2 + a + 1 = 0) (hu : u ≠ 0) (hs : s ≠ 0) (hs3 : IsSquare (-3 * s))
    (hp : u ^ 3 + 7 + s ≠ 0) :
    IsSquare ((((3 * s * u ^ 3 - (u ^ 3 + 7 + s) ^ 2) / (3 * s * u ^ 2)) ^ 3 + 7) *
      ((u * (a * s + -(a + 1) * (u ^ 3 + 7)) / (u ^ 3 + 7 + s)) ^ 3 + 7) *
      ((-(u * (a * s + -(a + 1) * (u ^ 3 + 7)) / (u ^ 3 + 7 + s) + u)) ^ 3 + 7)) := by
  have key := swift_key u s a ha
  simp only [] at key
  have hd0 : 3 * s * u ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero three_ne hs) (pow_ne_zero 2 hu)
  obtain ⟨c, hc⟩ := hs3
  have e3 : (3 * s * u ^ 3 - (u ^ 3 + 7 + s) ^ 2) / (3 * s * u ^ 2) =
      (3 * s * u ^ 2 * u - (u ^ 3 + 7 + s) ^ 2) / (3 * s * u ^ 2) := by ring
  have e2 : u * (a * s + -(a + 1) * (u ^ 3 + 7)) / (u ^ 3 + 7 + s) =
      ((-(a + 1)) * (u ^ 3 + 7) + a * s) * u / (u ^ 3 + 7 + s) := by ring
  have e1 : -(((-(a + 1)) * (u ^ 3 + 7) + a * s) * u / (u ^ 3 + 7 + s) + u) =
      -(((-(a + 1)) * (u ^ 3 + 7) + a * s) * u + (u ^ 3 + 7 + s) * u) / (u ^ 3 + 7 + s) := by
    field_simp
  rw [e3, e2, e1]
  exact prod_core (u ^ 3 + 7) (u ^ 3 + 7 + s) (3 * s * u ^ 2) _ _ _ c u hp hd0 key
    (by linear_combination -u ^ 2 * hc)

theorem prod_sq (u s : F) (hu : u ≠ 0) (hs : s ≠ 0) (hs3 : IsSquare (-3 * s)) (hp : u ^ 3 + 7 + s ≠ 0) :
    IsSquare ((((3 * s * u ^ 3 - (u ^ 3 + 7 + s) ^ 2) / (3 * s * u ^ 2)) ^ 3 + 7) *
      ((u * ((C1 : F) * s + (C2 : F) * (u ^ 3 + 7)) / (u ^ 3 + 7 + s)) ^ 3 + 7) *
      ((-(u * ((C1 : F) * s + (C2 : F) * (u ^ 3 + 7)) / (u ^ 3 + 7 + s) + u)) ^ 3 + 7)) := by
  rw [C2_eq]
  exact prod_sq_gen u s (C1 : F) C1_rel hu hs hs3 hp

end Spec
