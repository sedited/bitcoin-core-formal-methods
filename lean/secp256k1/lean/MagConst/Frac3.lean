import MagConst.Frac2

namespace MagConst

open Field Spec Modinv Group

theorem neg3_sq_mul (s0 : F) (h : IsSquare (-3 * s0)) : IsSquare (-3 * (4 * s0)) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨2 * r, by linear_combination 4 * hr⟩

theorem neg3_sq : IsSquare (-3 : F) := by
  refine ⟨2 * (C1 : F) + 1, ?_⟩
  linear_combination (-4 : F) * C1_rel

theorem four_ne : (4 : F) ≠ 0 := by
  rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero two_ne two_ne

theorem frac_tail_spec (hsq : SqOK) (chk : Bool) (u1 l g s p : Fe) (hu : Valid u1) (mu : u1.magnitude ≤ 1)
    (hl : Valid l) (ml : l.magnitude = 1) (fl : toF l = toF u1 ^ 2)
    (hs : Valid s) (ms : s.magnitude ≤ 4) (hg : Valid g) (mg : g.magnitude ≤ 2) (hp : Valid p) (mp : p.magnitude ≤ 6)
    (hu0 : toF u1 ≠ 0) (hs0 : toF s ≠ 0) (hp0 : toF p ≠ 0) (hpg : toF p = toF g + toF s)
    (hg7 : toF g = toF u1 ^ 3 + 7) (h3 : IsSquare (-3 * toF s)) :
    ∃ xn xd, frac_tail chk u1 l g s p = some (xn, xd) ∧ Valid xn ∧ xn.magnitude ≤ 3 ∧ Valid xd ∧ xd.magnitude ≤ 6 ∧
      toF xd ≠ 0 ∧ IsSquare ((toF xn / toF xd) ^ 3 + 7) ∧
      toF xn / toF xd = (let x3 := (3 * toF s * toF u1 ^ 3 - toF p ^ 2) / (3 * toF s * toF u1 ^ 2)
        let x2 := toF u1 * ((C1 : F) * toF s + (C2 : F) * toF g) / toF p
        if IsSquare (x3 ^ 3 + 7) then x3 else if IsSquare (x2 ^ 3 + 7) then x2 else -(x2 + toF u1)) := by
  have u0 := hu.mag.1
  have s0 := hs.mag.1
  have p0 := hp.mag.1
  obtain ⟨d1, e8, v8, m8, -, f8⟩ := fe_mul_F chk s l hs hl (by omega) (by omega)
  obtain ⟨d, e9, v9, m9, -, f9⟩ := fe_mul_int_F chk d1 3 v8 (by decide) (by decide) (by omega)
  have md : d.magnitude = 3 := by rw [m9, m8]; rfl
  have fd : toF d = 3 * (toF s * toF u1 ^ 2) := by rw [f9, f8, fl]; norm_num
  have hD : toF d ≠ 0 := by
    rw [fd]; exact mul_ne_zero three_ne (mul_ne_zero hs0 (pow_ne_zero 2 hu0))
  obtain ⟨l2, e10, v10, m10, -, f10⟩ := fe_sqr_F chk p hp (by omega)
  obtain ⟨l3, e11, v11, m11, -, f11⟩ := fe_negate_F chk l2 1 v10 (by decide) (by decide) (by omega)
  obtain ⟨n1, e12, v12, m12, -, f12⟩ := fe_mul_F chk d u1 v9 hu (by omega) (by omega)
  obtain ⟨n, e13, v13, m13, -, f13⟩ := fe_add_F chk n1 l3 v12 v11 (by omega)
  obtain ⟨ok, eok, hok⟩ := ge_x_frac_on_curve_var_spec hsq chk n d v13 (by omega) v9 (by omega) hD
  have hx3 : toF n / toF d = (3 * toF s * toF u1 ^ 3 - toF p ^ 2) / (3 * toF s * toF u1 ^ 2) := by
    rw [f13, f12, f11, f10, fd]; ring_nf
  have hfront : frac_tail chk u1 l g s p = (do
      let ok ← ge_x_frac_on_curve_var chk n d
      if ok then pure (n, d) else frac_x2 chk u1 s g p) := by
    simp only [frac_tail]
    rw [e8, obind, e9, obind, e10, obind, e11, obind, e12, obind, e13, obind]
  rw [hfront, eok, obind]
  by_cases hk : ok = true
  · have hsq3 := hok.mp hk
    refine ⟨n, d, by rw [hk, ite_eq_left rfl]; rfl, v13, by omega, v9, by omega, hD, hsq3, ?_⟩
    simp only []
    rw [← hx3, ite_eq_left hsq3]
  · have hk' : ok = false := by cases ok <;> simp_all
    have hn3 : ¬ IsSquare (((3 * toF s * toF u1 ^ 3 - toF p ^ 2) / (3 * toF s * toF u1 ^ 2)) ^ 3 + 7) := by
      rw [← hx3]; exact fun h => hk (hok.mpr h)
    obtain ⟨xn, xd, ex, vx, mx, vd, mdd, hd0, hsqx, hval⟩ := frac_x2_spec hsq chk u1 s g p hu mu hs ms hg mg hp mp
      hu0 hs0 hp0 hpg hg7 h3 hn3
    refine ⟨xn, xd, by rw [hk', ite_eq_right Bool.false_ne_true]; exact ex, vx, mx, vd, mdd, hd0, hsqx, ?_⟩
    rw [hval]
    simp only []
    rw [ite_eq_right hn3]

theorem xswiftec_frac_var_spec (hsq : SqOK) (chk : Bool) (u t : Fe) (hu : Valid u) (mu : u.magnitude ≤ 1)
    (ht : Valid t) (mt : t.magnitude ≤ 1) :
    ∃ xn xd, xswiftec_frac_var chk u t = some (xn, xd) ∧ Valid xn ∧ xn.magnitude ≤ 3 ∧ Valid xd ∧
      xd.magnitude ≤ 6 ∧ toF xd ≠ 0 ∧ IsSquare ((toF xn / toF xd) ^ 3 + 7) ∧
      toF xn / toF xd = swiftX (toF u) (toF t) := by
  have u0 := hu.mag.1
  have t0 := ht.mag.1
  have hz1 := fe_normalizes_to_zero_var_F chk u hu
  have hz2 := fe_normalizes_to_zero_var_F chk t ht
  obtain ⟨s1, e1, v1, m1, -, f1⟩ := fe_sqr_F chk t ht (by omega)
  have key : ∀ (u1 s : Fe), Valid u1 → u1.magnitude ≤ 1 → toF u1 = (if toF u = 0 then 1 else toF u) →
      Valid s → s.magnitude = 1 → toF s = (if toF t = 0 then 1 else toF t ^ 2) →
      ∃ xn xd, (do
          let l ← fe_sqr chk u1
          let g ← fe_mul chk l u1
          let g ← fe_add_int chk g B
          let p ← fe_add chk g s
          let zp ← fe_normalizes_to_zero_var chk p
          if zp then do
              let s ← fe_mul_int_unchecked chk s 4
              let p ← fe_add chk g s
              frac_tail chk u1 l g s p
          else frac_tail chk u1 l g s p) = some (xn, xd) ∧ Valid xn ∧ xn.magnitude ≤ 3 ∧ Valid xd ∧
        xd.magnitude ≤ 6 ∧ toF xd ≠ 0 ∧ IsSquare ((toF xn / toF xd) ^ 3 + 7) ∧
        toF xn / toF xd = swiftX (toF u) (toF t) := by
    intro u1 s vu1 mu1 fu1 vs ms fs
    have hU1 : toF u1 ≠ 0 := by rw [fu1]; split <;> simp_all
    have hS0 : toF s ≠ 0 := by rw [fs]; split <;> simp_all
    have h3s : IsSquare (-3 * toF s) := by
      rw [fs]; split
      · rw [mul_one]; exact neg3_sq
      · obtain ⟨c, hc⟩ := neg3_sq
        exact ⟨c * toF t, by rw [hc]; ring⟩
    have u10 := vu1.mag.1
    obtain ⟨l, e2, v2, m2, -, f2⟩ := fe_sqr_F chk u1 vu1 (by omega)
    obtain ⟨g1, e3, v3, m3, -, f3⟩ := fe_mul_F chk l u1 v2 vu1 (by omega) (by omega)
    obtain ⟨g, e4, v4, m4, -, f4⟩ := fe_add_int_F chk g1 B v3 (by omega) (by decide) (by decide)
    have hg7 : toF g = toF u1 ^ 3 + 7 := by rw [f4, f3, f2]; simp only [B]; push_cast; ring
    obtain ⟨p, e5, v5, m5, -, f5⟩ := fe_add_F chk g s v4 vs (by omega)
    have hz3 := fe_normalizes_to_zero_var_F chk p v5
    have hspec : ∀ s' : F, s' = (if toF g + toF s = 0 then 4 * toF s else toF s) → swiftX (toF u) (toF t) =
        (let x3 := (3 * s' * toF u1 ^ 3 - (toF g + s') ^ 2) / (3 * s' * toF u1 ^ 2)
        let x2 := toF u1 * ((C1 : F) * s' + (C2 : F) * toF g) / (toF g + s')
        if IsSquare (x3 ^ 3 + 7) then x3 else if IsSquare (x2 ^ 3 + 7) then x2 else -(x2 + toF u1)) := by
      intro s' hs'
      rw [hs', hg7, fu1, fs]
      rfl
    rw [e2, obind, e3, obind, e4, obind, e5, obind, hz3, obind]
    by_cases hp0 : toF p = 0
    · simp only [hp0, decide_true, ite_true]
      obtain ⟨s4, e6, v6, m6, -, f6⟩ := fe_mul_int_F chk s 4 vs (by decide) (by decide) (by omega)
      obtain ⟨p4, e7, v7, m7, -, f7⟩ := fe_add_F chk g s4 v4 v6 (by omega)
      have fs4 : toF s4 = 4 * toF s := by rw [f6]; norm_num
      have hS4 : toF s4 ≠ 0 := by rw [fs4]; exact mul_ne_zero four_ne hS0
      have hP4 : toF p4 ≠ 0 := by
        rw [f7, fs4]
        intro e
        have h0 : toF g + toF s = 0 := by rw [← f5]; exact hp0
        have : (3 : F) * toF s = 0 := by linear_combination e - h0
        exact mul_ne_zero three_ne hS0 this
      rw [e6, obind, e7, obind]
      obtain ⟨xn, xd, ex, vx, mx, vd, mdd, hd0, hsqx, hval⟩ := frac_tail_spec hsq chk u1 l g s4 p4 vu1 mu1 v2 m2 f2 v6
        (by omega) v4 (by omega) v7 (by omega) hU1 hS4 hP4 f7 hg7 (by rw [fs4]; exact neg3_sq_mul _ h3s)
      refine ⟨xn, xd, ex, vx, mx, vd, mdd, hd0, hsqx, ?_⟩
      rw [hval, hspec (toF s4) (by rw [ite_eq_left (by rw [← f5]; exact hp0), fs4]), f7]
    · simp only [hp0, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨xn, xd, ex, vx, mx, vd, mdd, hd0, hsqx, hval⟩ := frac_tail_spec hsq chk u1 l g s p vu1 mu1 v2 m2 f2 vs
        (by omega) v4 (by omega) v5 (by omega) hU1 hS0 hp0 f5 hg7 h3s
      refine ⟨xn, xd, ex, vx, mx, vd, mdd, hd0, hsqx, ?_⟩
      rw [hval, hspec (toF s) (by rw [ite_eq_right (by rw [← f5]; exact hp0)]), f5]
  simp only [xswiftec_frac_var]
  rw [hz1, obind, e1, obind, hz2, obind]
  apply key
  · by_cases h : toF u = 0 <;> simp [h, fe_one_valid, hu]
  · by_cases h : toF u = 0 <;> simp [h, fe_one_mag, mu]
  · by_cases h : toF u = 0 <;> simp [h, fe_one_F]
  · by_cases h : toF t = 0 <;> simp [h, fe_one_valid, v1]
  · by_cases h : toF t = 0 <;> simp [h, fe_one_mag, m1]
  · by_cases h : toF t = 0 <;> simp [h, fe_one_F, f1]

end MagConst
