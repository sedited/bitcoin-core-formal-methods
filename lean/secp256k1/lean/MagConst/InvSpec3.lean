import MagConst.InvSpec2

namespace MagConst

open Field Spec Modinv Group

theorem blockB_spec (h0 : H0) (chk : Bool) (x1 u1 : Fe) (vx : Valid x1) (mx : x1.magnitude ≤ 1) (vu : Valid u1)
    (mu : u1.magnitude ≤ 1) (c : Int) : RO (blockB chk x1 u1 c) := by
  have x0 := vx.mag.1
  have u0 := vu.mag.1
  obtain ⟨m, e1, v1, m1m, -, f1⟩ := fe_negate_F chk u1 1 vu (by decide) (by decide) (by omega)
  obtain ⟨s, e2, v2, m2m, -, f2⟩ := fe_add_F chk m x1 v1 vx (by omega)
  obtain ⟨sqb, esq, hsq⟩ := sqOK chk s v2
  unfold blockB
  rw [e1, obind, e2, obind, esq, obind]
  by_cases hq : sqb = true
  · rw [hq]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    obtain ⟨g1, e3, v3, m3, -, -⟩ := fe_sqr_F chk u1 vu (by omega)
    obtain ⟨q1, e4, v4, m4, -, -⟩ := fe_mul_F chk s g1 v2 v3 (by omega) (by omega)
    obtain ⟨q2, e5, v5, m5, -, -⟩ := fe_mul_int_F chk q1 3 v4 (by decide) (by decide) (by omega)
    obtain ⟨g2, e6, v6, m6, -, -⟩ := fe_mul_F chk g1 u1 v3 vu (by omega) (by omega)
    obtain ⟨g3, e7, v7, m7, -, -⟩ := fe_mul_int_F chk g2 4 v6 (by decide) (by decide) (by omega)
    obtain ⟨g4, e8, v8, m8, -, -⟩ := fe_add_int_F chk g3 (4 * B) v7 (by omega) (by decide) (by decide)
    have mq2 : q2.magnitude = 3 := by rw [m5, m4]; rfl
    have mg4 : g4.magnitude = 5 := by rw [m8, m7, m6]; rfl
    obtain ⟨q3, e9, v9, m9, -, -⟩ := fe_add_F chk q2 g4 v5 v8 (by omega)
    obtain ⟨q4, e10, v10, m10, -, -⟩ := fe_mul_F chk q3 s v9 v2 (by omega) (by omega)
    obtain ⟨q5, e11, v11, m11, -, -⟩ := fe_negate_F chk q4 1 v10 (by decide) (by decide) (by omega)
    obtain ⟨sq2, esq2, hsq2⟩ := sqOK chk q5 v11
    rw [e3, obind, e4, obind, e5, obind, e6, obind, e7, obind, e8, obind, e9, obind, e10, obind, e11, obind, esq2,
      obind]
    by_cases hq2 : sq2 = true
    · rw [hq2]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      obtain ⟨r, ret, er, vr, mr, -, hret, -⟩ := fe_sqrt_F chk q5 v11 (by omega)
      have hr : ret = true := hret.mpr (hsq2.mp hq2)
      have tail2 := blockBr_spec h0 chk r s m u1 vr (by omega) v2 (by omega) v1 (by omega) vu mu (hsq.mp hq) c
      unfold blockBr at tail2
      rw [er, obind]
      dsimp only
      cases chk
      · simp only [Bool.false_eq_true, ite_false, pure_bind]
        exact tail2
      · simp only [ite_true]
        rw [hr, vbind _ rfl]
        exact tail2
    · rw [bool_false hq2]
      exact ro_none
  · rw [bool_false hq]
    exact ro_none

theorem xswiftec_inv_var_spec (h0 : H0) (chk : Bool) (x u : Fe) (hx : Valid x) (hu : Valid u)
    (hxc : IsSquare (toF x ^ 3 + 7)) (c : Int) (hc : 0 ≤ c ∧ c < 8) :
    ∃ r, xswiftec_inv_var chk x u c = some r ∧ ∀ t, r = some t → Valid t ∧ t.magnitude = 1 := by
  obtain ⟨x1, ex, vx, mx, -, fx⟩ := fe_normalize_weak_F chk x hx
  obtain ⟨u1, eu, vu, mu, -, fu⟩ := fe_normalize_weak_F chk u hu
  obtain ⟨onx, eon, hon⟩ := ge_x_on_curve_var_spec chk x1 vx (by omega)
  have honx : onx = true := hon.mpr (by rw [fx]; exact hxc)
  have hvc : vcheck chk (decide (c ≥ 0 ∧ c < 8)) = some () := vcheck_ok (by simp; omega)
  have hxc1 : IsSquare (toF x1 ^ 3 + 7) := by rw [fx]; exact hxc
  have front : xswiftec_inv_var chk x u c =
      (if (c % 4 / 2 == 0) = true then blockA chk x1 u1 c else blockB chk x1 u1 c) := by
    simp only [xswiftec_inv_var, blockA, blockB]
    rw [ex, obind, eu, obind, hvc, obind]
    cases chk
    · simp only [Bool.false_eq_true, ite_false, pure_bind]
    · simp only [ite_true]
      rw [eon, obind, honx, vbind _ rfl]
  rw [front]
  split
  · exact blockA_spec h0 chk x1 u1 vx (by omega) vu (by omega) hxc1 c
  · exact blockB_spec h0 chk x1 u1 vx (by omega) vu (by omega) c

end MagConst
