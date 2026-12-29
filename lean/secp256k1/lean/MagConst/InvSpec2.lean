import MagConst.InvSpec

namespace MagConst

open Field Spec Modinv Group

def blockA (chk : Bool) (x1 u1 : Fe) (c : Int) : Option (Option Fe) := do
  let m ← fe_add chk x1 u1
  let m ← fe_negate_unchecked chk m 2
  let on ← ge_x_on_curve_var chk m
  if on then return none
  let s ← fe_sqr chk m
  let s ← fe_negate_unchecked chk s 1
  let m ← fe_mul chk u1 x1
  let s ← fe_add chk s m
  if chk then do
    let z ← fe_normalizes_to_zero_var chk s
    vcheck chk !z
  let g ← fe_sqr chk u1
  let g ← fe_mul chk g u1
  let g ← fe_add_int chk g B
  let m ← fe_mul chk s g
  let sq ← fe_is_square_var chk m
  if !sq then return none
  let s ← fe_inv_var chk Top.fuel s
  let s ← fe_mul chk s g
  inv_tail chk s x1 u1 c

def blockAr (chk : Bool) (s3 x1 u1 : Fe) (c : Int) : Option (Option Fe) := do
  let g ← fe_sqr chk u1
  let g ← fe_mul chk g u1
  let g ← fe_add_int chk g B
  let m ← fe_mul chk s3 g
  let sq ← fe_is_square_var chk m
  if !sq then return none
  let s ← fe_inv_var chk Top.fuel s3
  let s ← fe_mul chk s g
  inv_tail chk s x1 u1 c

def blockB (chk : Bool) (x1 u1 : Fe) (c : Int) : Option (Option Fe) := do
  let m ← fe_negate_unchecked chk u1 1
  let s ← fe_add chk m x1
  let sq ← fe_is_square_var chk s
  if !sq then return none
  let g ← fe_sqr chk u1
  let q ← fe_mul chk s g
  let q ← fe_mul_int_unchecked chk q 3
  let g ← fe_mul chk g u1
  let g ← fe_mul_int_unchecked chk g 4
  let g ← fe_add_int chk g (4 * B)
  let q ← fe_add chk q g
  let q ← fe_mul chk q s
  let q ← fe_negate_unchecked chk q 1
  let sq ← fe_is_square_var chk q
  if !sq then return none
  let (r, ret) ← fe_sqrt chk q
  if chk then vcheck chk ret
  let rz ← if c % 2 == 1 then fe_normalizes_to_zero_var chk r else pure false
  if rz then return none
  let sz ← fe_normalizes_to_zero_var chk s
  if sz then return none
  let v ← fe_inv_var chk Top.fuel s
  let v ← fe_mul chk v r
  let v ← fe_add chk v m
  let v ← fe_half chk v
  inv_tail chk s v u1 c

def blockBr (chk : Bool) (r s m u1 : Fe) (c : Int) : Option (Option Fe) := do
  let rz ← if c % 2 == 1 then fe_normalizes_to_zero_var chk r else pure false
  if rz then return none
  let sz ← fe_normalizes_to_zero_var chk s
  if sz then return none
  let v ← fe_inv_var chk Top.fuel s
  let v ← fe_mul chk v r
  let v ← fe_add chk v m
  let v ← fe_half chk v
  inv_tail chk s v u1 c

def RO (r : Option (Option Fe)) : Prop := ∃ res, r = some res ∧ ∀ t, res = some t → Valid t ∧ t.magnitude = 1

theorem ro_none : RO (some none) := ⟨none, rfl, fun t h => by cases h⟩

theorem bool_false {b : Bool} (h : ¬ b = true) : b = false := by cases b <;> first | rfl | exact absurd rfl h

theorem blockAr_spec (h0 : H0) (chk : Bool) (s3 x1 u1 : Fe) (v6 : Valid s3) (m6 : s3.magnitude ≤ 3) (vx : Valid x1)
    (mx : x1.magnitude ≤ 1) (vu : Valid u1) (mu : u1.magnitude ≤ 1) (hs0 : toF s3 ≠ 0) (c : Int) :
    RO (blockAr chk s3 x1 u1 c) := by
  have u0 := vu.mag.1
  obtain ⟨g1, e7, v7, m7, -, f7⟩ := fe_sqr_F chk u1 vu (by omega)
  obtain ⟨g2, e8, v8, m8, -, f8⟩ := fe_mul_F chk g1 u1 v7 vu (by omega) (by omega)
  obtain ⟨g3, e9, v9, m9, -, f9⟩ := fe_add_int_F chk g2 B v8 (by omega) (by decide) (by decide)
  obtain ⟨m4', e10, v10, m10, -, f10⟩ := fe_mul_F chk s3 g3 v6 v9 (by omega) (by omega)
  obtain ⟨sq, esq, hsq⟩ := sqOK chk m4' v10
  unfold blockAr
  rw [e7, obind, e8, obind, e9, obind, e10, obind, esq, obind]
  by_cases hq : sq = true
  · rw [hq]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    obtain ⟨si, esi, vsi, -, msi, fsi⟩ := fe_inv_var_F chk Top.fuel (by decide) s3 v6 h0 hs0
    have msi' : si.magnitude ≤ 1 := by rw [msi]; split <;> omega
    obtain ⟨s5, e11, v11, m11, -, f11⟩ := fe_mul_F chk si g3 vsi v9 (by omega) (by omega)
    have hs5 : IsSquare (toF s5) := by
      have h1 := hsq.mp hq
      rw [f10] at h1
      have e : toF s5 = toF s3 * toF g3 / toF s3 ^ 2 := by rw [f11, fsi]; field_simp
      rw [e]; exact sq_div _ _ h1 ⟨toF s3, pow_two _⟩
    obtain ⟨t, et, ht⟩ := inv_tail_spec chk s5 x1 u1 v11 (by omega) vx (by omega) vu (by omega) hs5 c
    rw [esi, obind, e11, obind, et]
    exact ⟨some t, rfl, fun t' h => by cases h; exact ht⟩
  · rw [bool_false hq]
    exact ro_none

theorem blockA_spec (h0 : H0) (chk : Bool) (x1 u1 : Fe) (vx : Valid x1) (mx : x1.magnitude ≤ 1) (vu : Valid u1)
    (mu : u1.magnitude ≤ 1) (hxc : IsSquare (toF x1 ^ 3 + 7)) (c : Int) : RO (blockA chk x1 u1 c) := by
  have x0 := vx.mag.1
  have u0 := vu.mag.1
  obtain ⟨m1, e1, v1, m1m, -, f1⟩ := fe_add_F chk x1 u1 vx vu (by omega)
  obtain ⟨m2, e2, v2, m2m, -, f2⟩ := fe_negate_F chk m1 2 v1 (by decide) (by decide) (by omega)
  obtain ⟨on, eon2, hon2⟩ := ge_x_on_curve_var_spec chk m2 v2 (by omega)
  unfold blockA
  rw [e1, obind, e2, obind, eon2, obind]
  by_cases hon' : on = true
  · rw [hon', ite_eq_left rfl]; exact ro_none
  · rw [bool_false hon', ite_eq_right Bool.false_ne_true]
    have hnot : ¬ IsSquare ((-(toF x1 + toF u1)) ^ 3 + 7) := by
      intro h; apply hon'; rw [hon2, f2, f1]; exact h
    obtain ⟨s1, e3, v3, m3, -, f3⟩ := fe_sqr_F chk m2 v2 (by omega)
    obtain ⟨s2, e4, v4, m4, -, f4⟩ := fe_negate_F chk s1 1 v3 (by decide) (by decide) (by omega)
    obtain ⟨m3', e5, v5, m5, -, f5⟩ := fe_mul_F chk u1 x1 vu vx (by omega) (by omega)
    obtain ⟨s3, e6, v6, m6, -, f6⟩ := fe_add_F chk s2 m3' v4 v5 (by omega)
    have hs3 : toF s3 = -(toF x1 + toF u1) ^ 2 + toF u1 * toF x1 := by
      rw [f6, f5, f4, f3, f2, f1]; ring
    have hs0 : toF s3 ≠ 0 := by rw [hs3]; exact s_ne (toF u1) (toF x1) hxc hnot
    have rest := blockAr_spec h0 chk s3 x1 u1 v6 (by omega) vx mx vu mu hs0 c
    unfold blockAr at rest
    rw [e3, obind, e4, obind, e5, obind, e6, obind]
    cases chk
    · simp only [Bool.false_eq_true, ite_false]
      exact rest
    · simp only [ite_true]
      rw [fe_normalizes_to_zero_var_F true s3 v6, obind, vcheck_ok (by simp only [decide_eq_false hs0]; rfl), obind]
      exact rest

theorem blockBr_spec (h0 : H0) (chk : Bool) (r s m u1 : Fe) (vr : Valid r) (mr : r.magnitude ≤ 1) (vs : Valid s)
    (ms : s.magnitude ≤ 3) (vm : Valid m) (mm : m.magnitude ≤ 2) (vu : Valid u1) (mu : u1.magnitude ≤ 1)
    (hsq : IsSquare (toF s)) (c : Int) : RO (blockBr chk r s m u1 c) := by
  have r0 := vr.mag.1
  have hrest : ∀ rz : Bool, RO (if rz = true then pure none else (do
      let sz ← fe_normalizes_to_zero_var chk s
      if sz = true then pure none
      else do
        let v ← fe_inv_var chk Top.fuel s
        let v ← fe_mul chk v r
        let v ← fe_add chk v m
        let v ← fe_half chk v
        inv_tail chk s v u1 c)) := by
    intro rz
    by_cases hrz : rz = true
    · rw [ite_eq_left hrz]; exact ro_none
    · rw [ite_eq_right hrz, fe_normalizes_to_zero_var_F chk s vs, obind]
      by_cases hs0 : toF s = 0
      · rw [ite_eq_left (decide_eq_true hs0)]; exact ro_none
      · rw [ite_eq_right (by rw [decide_eq_false hs0]; exact Bool.false_ne_true)]
        obtain ⟨vi, evi, vvi, -, mvi, -⟩ := fe_inv_var_F chk Top.fuel (by decide) s vs h0 hs0
        have mvi' : vi.magnitude ≤ 1 := by rw [mvi]; split <;> omega
        obtain ⟨w1, ew1, vw1, mw1, -, -⟩ := fe_mul_F chk vi r vvi vr (by omega) (by omega)
        obtain ⟨w2, ew2, vw2, mw2, -, -⟩ := fe_add_F chk w1 m vw1 vm (by omega)
        obtain ⟨w3, ew3, vw3, mw3, -, -⟩ := fe_half_F chk w2 vw2 (by omega)
        have mw3' : w3.magnitude ≤ 2 := by rw [mw3, mw2, mw1]; omega
        obtain ⟨t, et, ht⟩ := inv_tail_spec chk s w3 u1 vs (by omega) vw3 mw3' vu (by omega) hsq c
        rw [evi, obind, ew1, obind, ew2, obind, ew3, obind, et]
        exact ⟨some t, rfl, fun t' h => by cases h; exact ht⟩
  unfold blockBr
  by_cases hc1 : (c % 2 == 1) = true
  · simp only [hc1, ite_true]
    rw [fe_normalizes_to_zero_var_F chk r vr, obind]
    exact hrest _
  · simp only [bool_false hc1, Bool.false_eq_true, ite_false, pure_bind]
    exact hrest false

end MagConst
