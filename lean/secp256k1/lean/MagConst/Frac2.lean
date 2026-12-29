import MagConst.Frac

namespace MagConst

open Field Spec Modinv Group

theorem frac_x2_spec (hsq : SqOK) (chk : Bool) (u1 s g p : Fe) (hu : Valid u1) (mu : u1.magnitude ≤ 1)
    (hs : Valid s) (ms : s.magnitude ≤ 4) (hg : Valid g) (mg : g.magnitude ≤ 2) (hp : Valid p) (mp : p.magnitude ≤ 6)
    (hu0 : toF u1 ≠ 0) (hs0 : toF s ≠ 0) (hp0 : toF p ≠ 0) (hpg : toF p = toF g + toF s)
    (hg7 : toF g = toF u1 ^ 3 + 7) (h3 : IsSquare (-3 * toF s))
    (hn3 : ¬ IsSquare (((3 * toF s * toF u1 ^ 3 - toF p ^ 2) / (3 * toF s * toF u1 ^ 2)) ^ 3 + 7)) :
    ∃ xn xd, frac_x2 chk u1 s g p = some (xn, xd) ∧ Valid xn ∧ xn.magnitude ≤ 3 ∧ Valid xd ∧ xd.magnitude ≤ 6 ∧
      toF xd ≠ 0 ∧ IsSquare ((toF xn / toF xd) ^ 3 + 7) ∧
      toF xn / toF xd = (let x2 := toF u1 * ((C1 : F) * toF s + (C2 : F) * toF g) / toF p
        if IsSquare (x2 ^ 3 + 7) then x2 else -(x2 + toF u1)) := by
  have u0 := hu.mag.1
  have s0 := hs.mag.1
  have g0 := hg.mag.1
  have p0 := hp.mag.1
  obtain ⟨l, e1, v1, m1, -, f1⟩ := fe_mul_F chk ellswift_c1 s c1_valid hs (by decide) (by omega)
  obtain ⟨n1, e2, v2, m2, -, f2⟩ := fe_mul_F chk ellswift_c2 g c2_valid hg (by decide) (by omega)
  obtain ⟨n2, e3, v3, m3, -, f3⟩ := fe_add_F chk n1 l v2 v1 (by omega)
  obtain ⟨n, e4, v4, m4, -, f4⟩ := fe_mul_F chk n2 u1 v3 hu (by omega) (by omega)
  obtain ⟨ok, eok, hok⟩ := ge_x_frac_on_curve_var_spec hsq chk n p v4 (by omega) hp (by omega) hp0
  have hx2 : toF n / toF p = toF u1 * ((C1 : F) * toF s + (C2 : F) * toF g) / toF p := by
    rw [f4, f3, f2, f1, c1_F, c2_F]; ring
  by_cases hk : ok = true
  · have hsq2 := hok.mp hk
    refine ⟨n, p, ?_, v4, by omega, hp, mp, hp0, hsq2, ?_⟩
    · simp only [frac_x2]
      rw [e1, obind, e2, obind, e3, obind, e4, obind, eok, obind, hk, ite_eq_left rfl]
      rfl
    · simp only []
      rw [← hx2, ite_eq_left hsq2]
  · have hk' : ok = false := by cases ok <;> simp_all
    have hnsq : ¬ IsSquare ((toF n / toF p) ^ 3 + 7) := fun h => hk (hok.mpr h)
    obtain ⟨l2, e5, v5, m5, -, f5⟩ := fe_mul_F chk p u1 hp hu (by omega) (by omega)
    obtain ⟨n5, e6, v6, m6, -, f6⟩ := fe_add_F chk n l2 v4 v5 (by omega)
    obtain ⟨xn, e7, v7, m7, -, f7⟩ := fe_negate_F chk n5 2 v6 (by decide) (by decide) (by omega)
    have key := swift_valid (toF u1) (toF s) (C1 : F) C1_rel hu0 hs0 h3
    simp only [] at key
    have hpv : toF p = toF u1 ^ 3 + 7 + toF s := by rw [hpg, hg7]
    have A3 : ¬ IsSquare (3 * toF s * toF u1 ^ 2 * (3 * toF s * toF u1 ^ 2 * toF u1 - (toF u1 ^ 3 + 7 + toF s) ^ 2) ^ 3 +
        7 * (3 * toF s * toF u1 ^ 2) ^ 4) := by
      rw [sqA _ _ (mul_ne_zero (mul_ne_zero three_ne hs0) (pow_ne_zero 2 hu0))]
      rw [← hpv]
      convert hn3 using 3
      ring
    have A2 : ¬ IsSquare ((toF u1 ^ 3 + 7 + toF s) * ((-((C1 : F) + 1) * (toF u1 ^ 3 + 7) + (C1 : F) * toF s) * toF u1) ^ 3 +
        7 * (toF u1 ^ 3 + 7 + toF s) ^ 4) := by
      rw [← hpv, sqA _ _ hp0]
      convert hnsq using 3
      rw [f4, f3, f2, f1, c1_F, c2_F, C2_eq, hg7]
    have A1 := key A3 A2
    have hsq1 : IsSquare ((toF xn / toF p) ^ 3 + 7) := by
      rw [← sqA _ _ hp0]
      convert A1 using 1
      rw [f7, f6, f5, f4, f3, f2, f1, c1_F, c2_F, C2_eq, hg7, hpv]
    obtain ⟨okv, eokv, hokv⟩ := ge_x_frac_on_curve_var_spec hsq chk xn p v7 (by omega) hp (by omega) hp0
    have hokv' : okv = true := hokv.mpr hsq1
    refine ⟨xn, p, ?_, v7, by omega, hp, mp, hp0, hsq1, ?_⟩
    · simp only [frac_x2]
      rw [e1, obind, e2, obind, e3, obind, e4, obind, eok, obind, hk', ite_eq_right Bool.false_ne_true, e5, obind, e6, obind,
        e7, obind]
      cases chk
      · rfl
      · simp only [ite_true]
        rw [eokv, obind, hokv', vbind _ rfl]
        rfl
    · simp only []
      rw [← hx2, ite_eq_right hnsq, f7, f6, f5]
      field_simp

end MagConst
