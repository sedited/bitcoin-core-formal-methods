import Ell.Inv

namespace MagConst

open Field Spec Modinv Group

theorem blockA_val (h0 : H0) (chk : Bool) (x1 u1 : Fe) (vx : Valid x1) (mx : x1.magnitude ≤ 1) (vu : Valid u1)
    (mu : u1.magnitude ≤ 1) (hxc : IsSquare (toF x1 ^ 3 + 7)) (c : Int) (hc : 0 ≤ c ∧ c < 8) :
    RV (blockA chk x1 u1 c) (if validX (-toF x1 - toF u1) then none else
      (sqrtB (-(toF u1 ^ 3 + 7) / (toF u1 ^ 2 + toF u1 * toF x1 + toF x1 ^ 2))).bind
        fun w => selB (toF u1) (toF x1) w c.toNat) := by
  have x0 := vx.mag.1
  have u0 := vu.mag.1
  obtain ⟨m1, e1, v1, m1m, -, f1⟩ := fe_add_F chk x1 u1 vx vu (by omega)
  obtain ⟨m2, e2, v2, m2m, -, f2⟩ := fe_negate_F chk m1 2 v1 (by decide) (by decide) (by omega)
  obtain ⟨on, eon2, hon2⟩ := ge_x_on_curve_var_spec chk m2 v2 (by omega)
  have hvx : validX (-toF x1 - toF u1) = on := by
    have e : toF m2 = -toF x1 - toF u1 := by rw [f2, f1]; ring
    cases on
    · rw [Bool.eq_false_iff]; intro h; rw [validX_iff, ← e] at h; exact absurd (hon2.mpr h) (by simp)
    · rw [validX_iff, ← e]; exact hon2.mp rfl
  rw [hvx]
  unfold blockA
  rw [e1, obind, e2, obind, eon2, obind]
  by_cases hon' : on = true
  · rw [hon', ite_eq_left rfl, ite_eq_left rfl]; exact rv_none
  · rw [bool_false hon', ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    have hnot : ¬ IsSquare ((-(toF x1 + toF u1)) ^ 3 + 7) := by
      intro h; apply hon'; rw [hon2, f2, f1]; exact h
    obtain ⟨s1, e3, v3, m3, -, f3⟩ := fe_sqr_F chk m2 v2 (by omega)
    obtain ⟨s2, e4, v4, m4, -, f4⟩ := fe_negate_F chk s1 1 v3 (by decide) (by decide) (by omega)
    obtain ⟨m3', e5, v5, m5, -, f5⟩ := fe_mul_F chk u1 x1 vu vx (by omega) (by omega)
    obtain ⟨s3, e6, v6, m6, -, f6⟩ := fe_add_F chk s2 m3' v4 v5 (by omega)
    have hs3 : toF s3 = -(toF x1 + toF u1) ^ 2 + toF u1 * toF x1 := by
      rw [f6, f5, f4, f3, f2, f1]; ring
    have hs0 : toF s3 ≠ 0 := by rw [hs3]; exact s_ne (toF u1) (toF x1) hxc hnot
    have hs3' : toF s3 = -(toF u1 ^ 2 + toF u1 * toF x1 + toF x1 ^ 2) := by rw [hs3]; ring
    have rest := blockAr_val h0 chk s3 x1 u1 v6 (by omega) vx mx vu mu hs0 hs3' c hc
    unfold blockAr at rest
    rw [e3, obind, e4, obind, e5, obind, e6, obind]
    cases chk
    · simp only [Bool.false_eq_true, ite_false]
      exact rest
    · simp only [ite_true]
      rw [fe_normalizes_to_zero_var_F true s3 v6, obind, vcheck_ok (by simp only [decide_eq_false hs0]; rfl), obind]
      exact rest

theorem blockBr_val (h0 : H0) (chk : Bool) (r s m u1 : Fe) (vr : Valid r) (mr : r.magnitude ≤ 1) (vs : Valid s)
    (ms : s.magnitude ≤ 3) (vm : Valid m) (mm : m.magnitude ≤ 2) (vu : Valid u1) (mu : u1.magnitude ≤ 1)
    (hsq : IsSquare (toF s)) (hm : toF m = -toF u1) (c : Int) (hc : 0 ≤ c ∧ c < 8) :
    RV (blockBr chk r s m u1 c) (if toF s = 0 then none else
      if c.toNat &&& 1 ≠ 0 ∧ toF r = 0 then none else
        (sqrtB (toF s)).bind fun w => selB (toF u1) ((-toF u1 + toF r / toF s) / 2) w c.toNat) := by
  have r0 := vr.mag.1
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = (n : Int) := ⟨c.toNat, (Int.toNat_of_nonneg hc.1).symm⟩
  have hn : n < 8 := by omega
  rw [Int.toNat_natCast]
  have hodd : (n &&& 1 ≠ 0) ↔ (((n : Int) % 2 == 1) = true) := by interval_cases n <;> decide
  have hrest : ∀ rz : Bool, (rz = true ↔ (n &&& 1 ≠ 0 ∧ toF r = 0)) → RV (if rz = true then pure none else (do
      let sz ← fe_normalizes_to_zero_var chk s
      if sz = true then pure none
      else do
        let v ← fe_inv_var chk Top.fuel s
        let v ← fe_mul chk v r
        let v ← fe_add chk v m
        let v ← fe_half chk v
        inv_tail chk s v u1 (n : Int)))
      (if toF s = 0 then none else
        if n &&& 1 ≠ 0 ∧ toF r = 0 then none else
          (sqrtB (toF s)).bind fun w => selB (toF u1) ((-toF u1 + toF r / toF s) / 2) w n) := by
    intro rz hrz
    by_cases hz : rz = true
    · rw [ite_eq_left hz, ite_eq_left (hrz.mp hz)]
      split <;> exact rv_none
    · rw [ite_eq_right hz, ite_eq_right (fun e => hz (hrz.mpr e)), fe_normalizes_to_zero_var_F chk s vs, obind]
      by_cases hs0 : toF s = 0
      · rw [ite_eq_left (decide_eq_true hs0), ite_eq_left hs0]; exact rv_none
      · rw [ite_eq_right (by rw [decide_eq_false hs0]; exact Bool.false_ne_true), ite_eq_right hs0]
        obtain ⟨vi, evi, vvi, -, mvi, fvi⟩ := fe_inv_var_F chk Top.fuel (by decide) s vs h0 hs0
        have mvi' : vi.magnitude ≤ 1 := by rw [mvi]; split <;> omega
        obtain ⟨w1, ew1, vw1, mw1, -, fw1⟩ := fe_mul_F chk vi r vvi vr (by omega) (by omega)
        obtain ⟨w2, ew2, vw2, mw2, -, fw2⟩ := fe_add_F chk w1 m vw1 vm (by omega)
        obtain ⟨w3, ew3, vw3, mw3, -, fw3⟩ := fe_half_F chk w2 vw2 (by omega)
        have mw3' : w3.magnitude ≤ 2 := by rw [mw3, mw2, mw1]; omega
        have fv : toF w3 = (-toF u1 + toF r / toF s) / 2 := by
          rw [fw3, fw2, fw1, fvi, hm, div_eq_mul_inv (toF r)]; ring
        rw [evi, obind, ew1, obind, ew2, obind, ew3, obind, sqrtB_of_sq _ hsq, Option.bind_some, ← fv]
        exact inv_tail_val chk s w3 u1 vs (by omega) vw3 mw3' vu (by omega) hsq _ hc
  unfold blockBr
  by_cases hc1 : ((n : Int) % 2 == 1) = true
  · simp only [hc1, ite_true]
    rw [fe_normalizes_to_zero_var_F chk r vr, obind]
    exact hrest _ (by rw [decide_eq_true_iff]; exact ⟨fun h => ⟨hodd.mpr hc1, h⟩, fun h => h.2⟩)
  · simp only [bool_false hc1, Bool.false_eq_true, ite_false, pure_bind]
    exact hrest false (by simp only [Bool.false_eq_true, false_iff, not_and]; exact fun h => absurd (hodd.mp h) hc1)

theorem blockB_val (h0 : H0) (chk : Bool) (x1 u1 : Fe) (vx : Valid x1) (mx : x1.magnitude ≤ 1) (vu : Valid u1)
    (mu : u1.magnitude ≤ 1) (c : Int) (hc : 0 ≤ c ∧ c < 8) :
    RV (blockB chk x1 u1 c) (if toF x1 - toF u1 = 0 then none else
      (sqrtB (-(toF x1 - toF u1) * (4 * (toF u1 ^ 3 + 7) + 3 * (toF x1 - toF u1) * toF u1 ^ 2))).bind fun r =>
        if c.toNat &&& 1 ≠ 0 ∧ r = 0 then none else
          (sqrtB (toF x1 - toF u1)).bind fun w =>
            selB (toF u1) ((-toF u1 + r / (toF x1 - toF u1)) / 2) w c.toNat) := by
  have x0 := vx.mag.1
  have u0 := vu.mag.1
  obtain ⟨m, e1, v1, m1m, -, f1⟩ := fe_negate_F chk u1 1 vu (by decide) (by decide) (by omega)
  obtain ⟨s, e2, v2, m2m, -, f2⟩ := fe_add_F chk m x1 v1 vx (by omega)
  have fs : toF s = toF x1 - toF u1 := by rw [f2, f1]; ring
  obtain ⟨sqb, esq, hsq⟩ := sqOK chk s v2
  unfold blockB
  rw [e1, obind, e2, obind, esq, obind]
  have tgt_none : ¬ IsSquare (toF x1 - toF u1) → (if toF x1 - toF u1 = 0 then none else
      (sqrtB (-(toF x1 - toF u1) * (4 * (toF u1 ^ 3 + 7) + 3 * (toF x1 - toF u1) * toF u1 ^ 2))).bind fun r =>
        if c.toNat &&& 1 ≠ 0 ∧ r = 0 then none else
          (sqrtB (toF x1 - toF u1)).bind fun w =>
            selB (toF u1) ((-toF u1 + r / (toF x1 - toF u1)) / 2) w c.toNat) = none := by
    intro hns
    split
    · rfl
    · cases (sqrtB (-(toF x1 - toF u1) * (4 * (toF u1 ^ 3 + 7) + 3 * (toF x1 - toF u1) * toF u1 ^ 2))) with
      | none => rfl
      | some r =>
        rw [Option.bind_some]
        split
        · rfl
        · rw [sqrtB_of_not_sq _ hns, Option.bind_none]
  by_cases hq : sqb = true
  · rw [hq]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    have hsS : IsSquare (toF s) := hsq.mp hq
    obtain ⟨g1, e3, v3, m3, -, f3⟩ := fe_sqr_F chk u1 vu (by omega)
    obtain ⟨q1, e4, v4, m4, -, f4⟩ := fe_mul_F chk s g1 v2 v3 (by omega) (by omega)
    obtain ⟨q2, e5, v5, m5, -, f5⟩ := fe_mul_int_F chk q1 3 v4 (by decide) (by decide) (by omega)
    obtain ⟨g2, e6, v6, m6, -, f6⟩ := fe_mul_F chk g1 u1 v3 vu (by omega) (by omega)
    obtain ⟨g3, e7, v7, m7, -, f7⟩ := fe_mul_int_F chk g2 4 v6 (by decide) (by decide) (by omega)
    obtain ⟨g4, e8, v8, m8, -, f8⟩ := fe_add_int_F chk g3 (4 * B) v7 (by omega) (by decide) (by decide)
    have mq2 : q2.magnitude = 3 := by rw [m5, m4]; rfl
    have mg4 : g4.magnitude = 5 := by rw [m8, m7, m6]; rfl
    obtain ⟨q3, e9, v9, m9, -, f9⟩ := fe_add_F chk q2 g4 v5 v8 (by omega)
    obtain ⟨q4, e10, v10, m10, -, f10⟩ := fe_mul_F chk q3 s v9 v2 (by omega) (by omega)
    obtain ⟨q5, e11, v11, m11, -, f11⟩ := fe_negate_F chk q4 1 v10 (by decide) (by decide) (by omega)
    have fq : toF q5 = -(toF x1 - toF u1) * (4 * (toF u1 ^ 3 + 7) + 3 * (toF x1 - toF u1) * toF u1 ^ 2) := by
      rw [f11, f10, f9, f8, f7, f6, f5, f4, f3, fs]; simp only [B]; push_cast; ring
    obtain ⟨sq2, esq2, hsq2⟩ := sqOK chk q5 v11
    rw [e3, obind, e4, obind, e5, obind, e6, obind, e7, obind, e8, obind, e9, obind, e10, obind, e11, obind, esq2,
      obind]
    by_cases hq2 : sq2 = true
    · rw [hq2]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      obtain ⟨r, ret, er, vr, mr, hret, hval⟩ := fe_sqrt_V chk q5 v11 (by omega)
      have hr : ret = true := hret.mpr (hsq2.mp hq2)
      have tail2 := blockBr_val h0 chk r s m u1 vr (by omega) v2 (by omega) v1 (by omega) vu mu hsS f1 c hc
      unfold blockBr at tail2
      rw [fs] at tail2
      have hq5 : IsSquare (toF q5) := hsq2.mp hq2
      have tgt : (if toF x1 - toF u1 = 0 then none else
          (sqrtB (-(toF x1 - toF u1) * (4 * (toF u1 ^ 3 + 7) + 3 * (toF x1 - toF u1) * toF u1 ^ 2))).bind fun r =>
            if c.toNat &&& 1 ≠ 0 ∧ r = 0 then none else
              (sqrtB (toF x1 - toF u1)).bind fun w =>
                selB (toF u1) ((-toF u1 + r / (toF x1 - toF u1)) / 2) w c.toNat) =
          (if toF x1 - toF u1 = 0 then none else
            if c.toNat &&& 1 ≠ 0 ∧ toF r = 0 then none else
              (sqrtB (toF x1 - toF u1)).bind fun w =>
                selB (toF u1) ((-toF u1 + toF r / (toF x1 - toF u1)) / 2) w c.toNat) := by
        rw [← fq, sqrtB_of_sq _ hq5, Option.bind_some, ← hval hr]
      rw [tgt, er, obind]
      dsimp only
      cases chk
      · simp only [Bool.false_eq_true, ite_false, pure_bind]
        exact tail2
      · simp only [ite_true]
        rw [hr, vbind _ rfl]
        exact tail2
    · rw [bool_false hq2]
      have hn5 : ¬ IsSquare (toF q5) := fun h => hq2 (hsq2.mpr h)
      rw [fq] at hn5
      rw [sqrtB_of_not_sq _ hn5]
      simp only [Option.bind_none, ite_self]
      exact rv_none
  · rw [bool_false hq]
    rw [tgt_none (fun h => hq (hsq.mpr (by rw [fs]; exact h)))]
    exact rv_none

theorem inv_front (chk : Bool) (x u : Fe) (hx : Valid x) (hu : Valid u) (hxc : IsSquare (toF x ^ 3 + 7)) (c : Int)
    (hc : 0 ≤ c ∧ c < 8) :
    ∃ x1 u1, Valid x1 ∧ x1.magnitude = 1 ∧ toF x1 = toF x ∧ Valid u1 ∧ u1.magnitude = 1 ∧ toF u1 = toF u ∧
      xswiftec_inv_var chk x u c = (if (c % 4 / 2 == 0) = true then blockA chk x1 u1 c else blockB chk x1 u1 c) := by
  obtain ⟨x1, ex, vx, mx, -, fx⟩ := fe_normalize_weak_F chk x hx
  obtain ⟨u1, eu, vu, mu, -, fu⟩ := fe_normalize_weak_F chk u hu
  obtain ⟨onx, eon, hon⟩ := ge_x_on_curve_var_spec chk x1 vx (by omega)
  have honx : onx = true := hon.mpr (by rw [fx]; exact hxc)
  have hvc : vcheck chk (decide (c ≥ 0 ∧ c < 8)) = some () := vcheck_ok (by simp; omega)
  refine ⟨x1, u1, vx, mx, fx, vu, mu, fu, ?_⟩
  simp only [xswiftec_inv_var, blockA, blockB]
  rw [ex, obind, eu, obind, hvc, obind]
  cases chk
  · simp only [Bool.false_eq_true, ite_false, pure_bind]
  · simp only [ite_true]
    rw [eon, obind, honx, vbind _ rfl]

theorem land2_iff (n : ℕ) (hn : n < 8) : (n &&& 2 = 0) ↔ (((n : Int) % 4 / 2 == 0) = true) := by
  interval_cases n <;> decide

theorem xswiftec_inv_var_val (h0 : H0) (chk : Bool) (x u : Fe) (hx : Valid x) (hu : Valid u)
    (hxc : IsSquare (toF x ^ 3 + 7)) (c : Int) (hc : 0 ≤ c ∧ c < 8) :
    ∃ r, xswiftec_inv_var chk x u c = some r ∧ r.map toF = xswiftecInv (toF x) (toF u) c.toNat ∧
      ∀ t, r = some t → Valid t ∧ t.magnitude = 1 := by
  obtain ⟨x1, u1, vx, mx, fx, vu, mu, fu, e⟩ := inv_front chk x u hx hu hxc c hc
  rw [e, ← fx, ← fu]
  rw [← fx] at hxc
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = (n : Int) := ⟨c.toNat, (Int.toNat_of_nonneg hc.1).symm⟩
  have hn : n < 8 := by omega
  have hA := blockA_val h0 chk x1 u1 vx (by omega) vu (by omega) hxc _ hc
  have hB := blockB_val h0 chk x1 u1 vx (by omega) vu (by omega) _ hc
  rw [Int.toNat_natCast] at hA hB ⊢
  unfold xswiftecInv
  by_cases h2 : n &&& 2 = 0
  · rw [ite_eq_left ((land2_iff n hn).mp h2), ite_eq_left h2]
    obtain ⟨res, e1, e2, e3⟩ := hA
    refine ⟨res, e1, ?_, e3⟩
    rw [e2]
    split
    · rfl
    · rfl
  · rw [ite_eq_right (fun q => h2 ((land2_iff n hn).mpr q)), ite_eq_right h2]
    obtain ⟨res, e1, e2, e3⟩ := hB
    refine ⟨res, e1, ?_, e3⟩
    rw [e2]
    simp only []
    split
    · rfl
    · rw [Option.bind_assoc]
      congr 1
      funext r
      split
      · rfl
      · rfl

end MagConst
