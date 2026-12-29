import Ell.Round
import Ecmult.Mag
import MagConst.InvSpec

namespace Spec

open MagConst Field Top

def preB (x u : F) (c : ℕ) : Option (F × F) :=
  if c &&& 2 = 0 then
    if validX (-x - u) then none
    else some (x, -(u ^ 3 + 7) / (u ^ 2 + u * x + x ^ 2))
  else
    let s := x - u
    if s = 0 then none
    else (sqrtB (-s * (4 * (u ^ 3 + 7) + 3 * s * u ^ 2))).bind fun r =>
      if c &&& 1 ≠ 0 ∧ r = 0 then none else some ((-u + r / s) / 2, s)

def selB (u v w : F) (c : ℕ) : Option F :=
  if c &&& 5 = 0 then some (-w * (u * (1 - m3sqrt) / 2 + v))
  else if c &&& 5 = 1 then some (w * (u * (1 + m3sqrt) / 2 + v))
  else if c &&& 5 = 4 then some (w * (u * (1 - m3sqrt) / 2 + v))
  else if c &&& 5 = 5 then some (-w * (u * (1 + m3sqrt) / 2 + v))
  else none

def wSel (w : F) (c : ℕ) : F := if c / 4 % 2 = 0 then w else -w

def vSel (u v : F) (c : ℕ) : F := if c % 2 = 0 then v else -u - v

theorem selB_eq (u v w : F) (c : ℕ) (hc : c < 8) :
    selB u v w c = some (wSel w c * ((C1 : F) * u - vSel u v c)) := by
  have h2 := two_ne
  interval_cases c <;>
    simp only [selB, wSel, vSel, Nat.reduceAnd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, ↓reduceIte,
      Option.some.injEq, m3sqrt_eq] <;> field_simp <;> ring

theorem rel_sel (u v w : F) (c : ℕ) (hr : w ^ 2 * (u ^ 2 + u * v + v ^ 2) = -(u ^ 3 + 7)) :
    wSel w c ^ 2 * (u ^ 2 + u * vSel u v c + vSel u v c ^ 2) = -(u ^ 3 + 7) := by
  have hw : wSel w c ^ 2 = w ^ 2 := by unfold wSel; split <;> ring
  rw [hw]
  unfold vSel
  split
  · exact hr
  · linear_combination hr

theorem wSel_ne (w : F) (c : ℕ) (hw : w ≠ 0) : wSel w c ≠ 0 := by
  unfold wSel; split
  · exact hw
  · exact neg_ne_zero.mpr hw

theorem wSel_sq (w : F) (c : ℕ) : wSel w c ^ 2 = w ^ 2 := by unfold wSel; split <;> ring

theorem sq_of_mul (a b : F) (ha : a ≠ 0) (hsa : IsSquare a) (hab : IsSquare (a * b)) : IsSquare b := by
  have e : b = a * b / a := by field_simp
  rw [e]; exact sq_div _ _ hab hsa

theorem branchA (x u w : F) (c : ℕ) (hu : u ≠ 0) (hw : w ≠ 0) (hx : IsSquare (x ^ 3 + 7))
    (hn : ¬ IsSquare ((-u - x) ^ 3 + 7)) (hr : w ^ 2 * (u ^ 2 + u * x + x ^ 2) = -(u ^ 3 + 7)) :
    swiftX u (wSel w c * ((C1 : F) * u - vSel u x c)) = x := by
  have hr' := rel_sel u x w c hr
  have hw' := wSel_ne w c hw
  set w' := wSel w c with hw'd
  set v' := vSel u x c with hv'd
  rw [swiftX_vw u v' w' hu hw' hr']
  have ht := t_ne u v' w' hw' hr'
  have hp := p_ne u v' w' hu hw' hr'
  have h3 : IsSquare (-3 * (w' * ((C1 : F) * u - v')) ^ 2) := by
    obtain ⟨c3, hc3⟩ := neg3_sq
    exact ⟨c3 * (w' * ((C1 : F) * u - v')), by rw [hc3]; ring⟩
  have hprod := prod_sq u _ hu (pow_ne_zero 2 ht) h3 hp
  rw [x3_eq u v' w' hu hw' hr', x2_eq u v' w' hu hw' hr', show -(-u - v' + u) = v' by ring] at hprod
  have hpair : IsSquare (((-u - v') ^ 3 + 7) * (v' ^ 3 + 7)) ↔ IsSquare (((-u - x) ^ 3 + 7) * (x ^ 3 + 7)) := by
    rw [hv'd]; unfold vSel; split
    · exact Iff.rfl
    · rw [show -u - (-u - x) = x by ring, mul_comm]
  have hnot : ¬ IsSquare (((-u - x) ^ 3 + 7) * (x ^ 3 + 7)) := by
    intro h
    apply hn
    rw [mul_comm] at h
    exact sq_of_mul _ _ (g_ne x) hx h
  have h3n : ¬ IsSquare ((u + w' ^ 2) ^ 3 + 7) := by
    intro h
    apply hnot
    rw [← hpair]
    rw [mul_assoc] at hprod
    exact sq_of_mul _ _ (g_ne _) h hprod
  rw [ite_eq_right h3n]
  by_cases hc2 : c % 2 = 0
  · have e : v' = x := by rw [hv'd, vSel, ite_eq_left hc2]
    rw [e, ite_eq_right hn]
  · have e : v' = -u - x := by rw [hv'd, vSel, ite_eq_right hc2]
    rw [e, show -u - (-u - x) = x by ring, ite_eq_left hx]

theorem branchB (x u w v : F) (c : ℕ) (hu : u ≠ 0) (hw : w ≠ 0) (hx : IsSquare (x ^ 3 + 7))
    (hs : w ^ 2 = x - u) (hr : w ^ 2 * (u ^ 2 + u * v + v ^ 2) = -(u ^ 3 + 7)) :
    swiftX u (wSel w c * ((C1 : F) * u - vSel u v c)) = x := by
  rw [swiftX_vw u _ _ hu (wSel_ne w c hw) (rel_sel u v w c hr), wSel_sq, hs, show u + (x - u) = x by ring,
    ite_eq_left hx]

theorem den_ne (x u : F) (hx : IsSquare (x ^ 3 + 7)) (hn : ¬ IsSquare ((-u - x) ^ 3 + 7)) :
    u ^ 2 + u * x + x ^ 2 ≠ 0 := by
  have e := s_ne u x hx (by rw [show -(x + u) = -u - x by ring]; exact hn)
  intro h
  exact e (by linear_combination -h)

theorem xswiftecInv_sound (x u : F) (c : ℕ) (hc : c < 8) (hu : u ≠ 0) (hx : IsSquare (x ^ 3 + 7)) (t : F)
    (h : xswiftecInv x u c = some t) : xswiftec u t = x := by
  rw [xswiftec_eq]
  unfold xswiftecInv at h
  obtain ⟨⟨v, s⟩, hpre, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
  change preB x u c = some (v, s) at hpre
  change selB u v w c = some t at h
  rw [selB_eq u v w c hc] at h
  cases h
  obtain ⟨-, -, hws, -⟩ := sqrtB_some hw
  unfold preB at hpre
  by_cases hc2 : c &&& 2 = 0
  · rw [ite_eq_left hc2] at hpre
    have hn : ¬ IsSquare ((-u - x) ^ 3 + 7) := by
      intro hq
      rw [ite_eq_left ((validX_iff _).mpr (by rw [show -x - u = -u - x by ring]; exact hq))] at hpre
      cases hpre
    rw [ite_eq_right (fun hq => hn (by rw [show -u - x = -x - u by ring]; exact (validX_iff _).mp hq))] at hpre
    cases hpre
    have hd := den_ne x u hx hn
    have hs0 : -(u ^ 3 + 7) / (u ^ 2 + u * x + x ^ 2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr (g_ne u)) hd
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hs0 (by rw [← hws]; ring)
    refine branchA x u w c hu hw0 hx hn ?_
    rw [hws]
    exact div_mul_cancel₀ _ hd
  · rw [ite_eq_right hc2] at hpre
    simp only [] at hpre
    by_cases hs0 : x - u = 0
    · rw [ite_eq_left hs0] at hpre
      cases hpre
    rw [ite_eq_right hs0] at hpre
    obtain ⟨r, hr, hpre⟩ := Option.bind_eq_some_iff.mp hpre
    obtain ⟨-, -, hrs, -⟩ := sqrtB_some hr
    by_cases hz : c &&& 1 ≠ 0 ∧ r = 0
    · rw [ite_eq_left hz] at hpre
      cases hpre
    rw [ite_eq_right hz] at hpre
    cases hpre
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hs0 (by rw [← hws]; ring)
    refine branchB x u w _ c hu hw0 hx hws ?_
    rw [hws]
    have h2 := two_ne
    have h4 := four_ne
    have h2v : 2 * ((-u + r / (x - u)) / 2) + u = r / (x - u) := by field_simp; ring
    have hq : u ^ 2 + u * ((-u + r / (x - u)) / 2) + ((-u + r / (x - u)) / 2) ^ 2 =
        (3 * u ^ 2 + (r / (x - u)) ^ 2) / 4 := by
      rw [← h2v]; field_simp; ring
    have hr2 : (r / (x - u)) ^ 2 = -(4 * (u ^ 3 + 7) + 3 * (x - u) * u ^ 2) / (x - u) := by
      rw [div_pow, hrs]; field_simp
    rw [hq, hr2]
    field_simp
    ring

theorem xswiftecInv_ne (x u : F) (c : ℕ) (hc : c < 8) (hx : IsSquare (x ^ 3 + 7)) (t : F)
    (h : xswiftecInv x u c = some t) : t ≠ 0 := by
  unfold xswiftecInv at h
  obtain ⟨⟨v, s⟩, hpre, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
  change preB x u c = some (v, s) at hpre
  change selB u v w c = some t at h
  rw [selB_eq u v w c hc] at h
  cases h
  obtain ⟨-, -, hws, -⟩ := sqrtB_some hw
  unfold preB at hpre
  by_cases hc2 : c &&& 2 = 0
  · rw [ite_eq_left hc2] at hpre
    have hn : ¬ IsSquare ((-u - x) ^ 3 + 7) := by
      intro hq
      rw [ite_eq_left ((validX_iff _).mpr (by rw [show -x - u = -u - x by ring]; exact hq))] at hpre
      cases hpre
    rw [ite_eq_right (fun hq => hn (by rw [show -u - x = -x - u by ring]; exact (validX_iff _).mp hq))] at hpre
    cases hpre
    have hd := den_ne x u hx hn
    have hs0 : -(u ^ 3 + 7) / (u ^ 2 + u * x + x ^ 2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr (g_ne u)) hd
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hs0 (by rw [← hws]; ring)
    have hr : w ^ 2 * (u ^ 2 + u * x + x ^ 2) = -(u ^ 3 + 7) := by rw [hws]; exact div_mul_cancel₀ _ hd
    exact t_ne u (vSel u x c) (wSel w c) (wSel_ne w c hw0) (rel_sel u x w c hr)
  · rw [ite_eq_right hc2] at hpre
    simp only [] at hpre
    by_cases hs0 : x - u = 0
    · rw [ite_eq_left hs0] at hpre
      cases hpre
    rw [ite_eq_right hs0] at hpre
    obtain ⟨r, hr, hpre⟩ := Option.bind_eq_some_iff.mp hpre
    obtain ⟨-, -, hrs, -⟩ := sqrtB_some hr
    by_cases hz : c &&& 1 ≠ 0 ∧ r = 0
    · rw [ite_eq_left hz] at hpre
      cases hpre
    rw [ite_eq_right hz] at hpre
    cases hpre
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hs0 (by rw [← hws]; ring)
    suffices hr : w ^ 2 * (u ^ 2 + u * ((-u + r / (x - u)) / 2) + ((-u + r / (x - u)) / 2) ^ 2) = -(u ^ 3 + 7) from
      t_ne u _ (wSel w c) (wSel_ne w c hw0) (rel_sel u _ w c hr)
    rw [hws]
    have h2 := two_ne
    have h4 := four_ne
    have h2v : 2 * ((-u + r / (x - u)) / 2) + u = r / (x - u) := by field_simp; ring
    have hq : u ^ 2 + u * ((-u + r / (x - u)) / 2) + ((-u + r / (x - u)) / 2) ^ 2 =
        (3 * u ^ 2 + (r / (x - u)) ^ 2) / 4 := by
      rw [← h2v]; field_simp; ring
    have hr2 : (r / (x - u)) ^ 2 = -(4 * (u ^ 3 + 7) + 3 * (x - u) * u ^ 2) / (x - u) := by
      rw [div_pow, hrs]; field_simp
    rw [hq, hr2]
    field_simp
    ring

theorem xswiftec_neg (u t : F) : xswiftec u (-t) = xswiftec u t := by
  rw [xswiftec_eq, xswiftec_eq, swiftX_tail, swiftX_tail]
  simp only [neg_eq_zero, neg_sq]

theorem xelligatorswift_sound (x : F) (hx : IsSquare (x ^ 3 + 7)) :
    ∀ (cands : List (F × ℕ)), (∀ c ∈ cands, c.1 ≠ 0 ∧ c.2 < 8) →
      ∀ u t, xelligatorswift x cands = some (u, t) → xswiftec u t = x := by
  intro cands
  induction cands with
  | nil => intro _ u t h; cases h
  | cons hd rest ih =>
    intro hc u t h
    rcases hd with ⟨cu, cc⟩
    simp only [xelligatorswift] at h
    rcases hi : xswiftecInv x cu cc with _ | t'
    · rw [hi] at h
      exact ih (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')) u t h
    · rw [hi] at h
      cases h
      obtain ⟨h1, h2⟩ := hc (u, cc) List.mem_cons_self
      exact xswiftecInv_sound x u cc h2 h1 hx t hi

end Spec
