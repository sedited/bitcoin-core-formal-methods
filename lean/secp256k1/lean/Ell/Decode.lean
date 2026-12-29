import Ell.Facts
import MagConst.Final
import Sign.Bip340Sound
import Sign.Nonce

namespace Spec

open MagConst Field Top

theorem fe_of (u : F) : ∃ u' : Fe, Valid u' ∧ u'.magnitude ≤ 1 ∧ toF u' = u := by
  obtain ⟨u', -, vu, mu, -, fu⟩ := fe_set_b32_mod_F false (at32 (be32 u.val) 0)
  refine ⟨u', vu, by omega, ?_⟩
  rw [fu, Sign.b32_at _ (by simp [be32]), Sign.beNat_be32 _ (lt_trans (ZMod.val_lt u) (by decide))]
  exact ZMod.natCast_zmod_val u

theorem swiftX_sq (u t : F) : IsSquare (swiftX u t ^ 3 + 7) := by
  obtain ⟨u', vu, mu, fu⟩ := fe_of u
  obtain ⟨t', vt, mt, ft⟩ := fe_of t
  obtain ⟨xn, xd, -, -, -, -, -, -, hsq, hval⟩ := xswiftec_frac_var_spec sqOK false u' t' vu mu vt mt
  rw [fu, ft] at hval
  rw [← hval]
  exact hsq

theorem m3_ne : m3sqrt ≠ 0 := by
  intro h
  have e := m3sqrt_sq
  rw [h] at e
  exact three_ne (by linear_combination e)

theorem cand_Y (u t : F) (hu : u ≠ 0) (ht : t ≠ 0) :
    ((u ^ 3 + 7 - t ^ 2) / (2 * t) + t) / (m3sqrt * u) = (u ^ 3 + 7 + t ^ 2) / (2 * t * m3sqrt * u) := by
  have h2 := two_ne
  have hm := m3_ne
  field_simp
  ring

theorem cand_XY (u t : F) (hu : u ≠ 0) (ht : t ≠ 0) (hp : u ^ 3 + 7 + t ^ 2 ≠ 0) :
    (u ^ 3 + 7 - t ^ 2) / (2 * t) / (((u ^ 3 + 7 - t ^ 2) / (2 * t) + t) / (m3sqrt * u)) =
      m3sqrt * u * (u ^ 3 + 7 - t ^ 2) / (u ^ 3 + 7 + t ^ 2) := by
  rw [cand_Y u t hu ht]
  have h2 := two_ne
  have hm := m3_ne
  field_simp

theorem cand_1 (u t : F) (hu : u ≠ 0) (ht : t ≠ 0) :
    u + 4 * (((u ^ 3 + 7 - t ^ 2) / (2 * t) + t) / (m3sqrt * u)) ^ 2 =
      (3 * t ^ 2 * u ^ 3 - (u ^ 3 + 7 + t ^ 2) ^ 2) / (3 * t ^ 2 * u ^ 2) := by
  rw [cand_Y u t hu ht, div_pow, mul_pow, mul_pow, mul_pow, m3sqrt_sq]
  have h2 := two_ne
  have h3 := three_ne
  field_simp
  ring

theorem cand_2 (u t : F) (hu : u ≠ 0) (ht : t ≠ 0) (hp : u ^ 3 + 7 + t ^ 2 ≠ 0) :
    (-((u ^ 3 + 7 - t ^ 2) / (2 * t)) / (((u ^ 3 + 7 - t ^ 2) / (2 * t) + t) / (m3sqrt * u)) - u) / 2 =
      u * ((C1 : F) * t ^ 2 + (C2 : F) * (u ^ 3 + 7)) / (u ^ 3 + 7 + t ^ 2) := by
  rw [neg_div, cand_XY u t hu ht hp, m3sqrt_eq, C2_eq]
  have h2 := two_ne
  field_simp
  ring

theorem cand_3 (u t : F) (hu : u ≠ 0) (ht : t ≠ 0) (hp : u ^ 3 + 7 + t ^ 2 ≠ 0) :
    ((u ^ 3 + 7 - t ^ 2) / (2 * t) / (((u ^ 3 + 7 - t ^ 2) / (2 * t) + t) / (m3sqrt * u)) - u) / 2 =
      -(u * ((C1 : F) * t ^ 2 + (C2 : F) * (u ^ 3 + 7)) / (u ^ 3 + 7 + t ^ 2) + u) := by
  rw [cand_XY u t hu ht hp, m3sqrt_eq, C2_eq]
  have h2 := two_ne
  field_simp
  ring

def bipTail (u t : F) : Option F :=
  let X := (u ^ 3 + 7 - t ^ 2) / (2 * t)
  let Y := (X + t) / (m3sqrt * u)
  let x1 := u + 4 * Y ^ 2
  let x2 := (-X / Y - u) / 2
  let x3 := (X / Y - u) / 2
  if validX x1 then some x1 else if validX x2 then some x2 else if validX x3 then some x3 else none

open Classical in
noncomputable def swiftTail (u s : F) : F :=
  let g := u ^ 3 + 7
  let p := g + s
  let x3 := (3 * s * u ^ 3 - p ^ 2) / (3 * s * u ^ 2)
  let x2 := u * ((C1 : F) * s + (C2 : F) * g) / p
  if IsSquare (x3 ^ 3 + 7) then x3 else if IsSquare (x2 ^ 3 + 7) then x2 else -(x2 + u)

theorem xswiftecO_tail (u t : F) : xswiftecO u t = bipTail (if u = 0 then 1 else u)
    (if (if u = 0 then 1 else u) ^ 3 + (if t = 0 then 1 else t) ^ 2 + 7 = 0 then 2 * (if t = 0 then 1 else t)
      else (if t = 0 then 1 else t)) := rfl

theorem swiftX_tail (u t : F) : swiftX u t = swiftTail (if u = 0 then 1 else u)
    (if (if u = 0 then 1 else u) ^ 3 + 7 + (if t = 0 then 1 else t ^ 2) = 0 then 4 * (if t = 0 then 1 else t ^ 2)
      else (if t = 0 then 1 else t ^ 2)) := rfl

theorem tail_eq (u t : F) (hU : u ≠ 0) (hT : t ≠ 0) (hP : u ^ 3 + 7 + t ^ 2 ≠ 0) :
    bipTail u t = some (swiftTail u (t ^ 2)) := by
  have hsx : IsSquare (swiftTail u (t ^ 2) ^ 3 + 7) := by
    have e := swiftX_sq u t
    rw [swiftX_tail, ite_eq_right hU, ite_eq_right hT, ite_eq_right hP] at e
    exact e
  unfold bipTail
  simp only []
  rw [cand_1 u t hU hT, cand_2 u t hU hT hP, cand_3 u t hU hT hP]
  unfold swiftTail at hsx ⊢
  simp only [] at hsx ⊢
  simp only [validX_iff]
  by_cases h1 : IsSquare (((3 * t ^ 2 * u ^ 3 - (u ^ 3 + 7 + t ^ 2) ^ 2) / (3 * t ^ 2 * u ^ 2)) ^ 3 + 7)
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1] at *
    by_cases h2 : IsSquare ((u * ((C1 : F) * t ^ 2 + (C2 : F) * (u ^ 3 + 7)) / (u ^ 3 + 7 + t ^ 2)) ^ 3 + 7)
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2] at *
      rw [ite_eq_left hsx]

theorem xswiftecO_eq (u t : F) : xswiftecO u t = some (swiftX u t) := by
  rw [xswiftecO_tail, swiftX_tail]
  have hU : (if u = 0 then (1 : F) else u) ≠ 0 := by split <;> simp_all
  have hT : (if t = 0 then (1 : F) else t) ≠ 0 := by split <;> simp_all
  have hs0 : (if t = 0 then (1 : F) else t ^ 2) = (if t = 0 then 1 else t) ^ 2 := by split <;> simp
  rw [hs0]
  generalize (if u = 0 then (1 : F) else u) = u1 at hU ⊢
  generalize (if t = 0 then (1 : F) else t) = t1 at hT ⊢
  by_cases h : u1 ^ 3 + 7 + t1 ^ 2 = 0
  · have h' : u1 ^ 3 + t1 ^ 2 + 7 = 0 := by linear_combination h
    rw [ite_eq_left h, ite_eq_left h', tail_eq u1 (2 * t1) hU (mul_ne_zero two_ne hT) ?_]
    · congr 2; ring
    · intro e
      exact mul_ne_zero three_ne (pow_ne_zero 2 hT) (by linear_combination e - h)
  · have h' : ¬ u1 ^ 3 + t1 ^ 2 + 7 = 0 := fun e => h (by linear_combination e)
    rw [ite_eq_right h, ite_eq_right h', tail_eq u1 t1 hU hT h]

theorem xswiftec_eq (u t : F) : xswiftec u t = swiftX u t := by
  rw [xswiftec, xswiftecO_eq, Option.getD_some]

end Spec
