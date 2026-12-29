import Group.Add

namespace Group

open Field Spec Modinv

theorem toPtZ_scale (b : F) (q : Ge) (c : F) (hc : c ≠ 0) (qi : q.infinity = 0) :
    toPtZ b q c⁻¹ = ptJ b (toF q.x * c ^ 2) (toF q.y * c ^ 3) 1 := by
  unfold toPtZ
  rw [ite_eq_left qi, ← ptJ_scale b (toF q.x) (toF q.y) c⁻¹ c hc]
  congr 1
  · ring
  · ring
  · field_simp

theorem onJ_scale (b : F) (q : Ge) (c : F) (hc : c ≠ 0) (h : OnJ b (toF q.x) (toF q.y) c⁻¹) :
    OnJ b (toF q.x * c ^ 2) (toF q.y * c ^ 3) 1 := by
  unfold OnJ at h ⊢
  field_simp at h ⊢
  linear_combination h

theorem gej_add_zinv_var_spec (chk : Bool) (b : F) (hb : b ≠ 0) (hY : NoY b) (a : Gej) (q : Ge) (bzinv : Fe)
    (ha : GejOK a) (hq : GeOK q) (hz : Valid bzinv) (mbz : bzinv.magnitude ≤ 8) (hz0 : toF bzinv ≠ 0)
    (hona : JOn b a) (honq : GeOnZ b q (toF bzinv)⁻¹) :
    ∃ r, gej_add_zinv_var chk a q bzinv = some r ∧ GejOK r ∧ JOn b r ∧
      toPtJ b r = toPtJ b a + toPtZ b q (toF bzinv)⁻¹ := by
  have mx := ha.mx
  have my := ha.my
  have mzz := ha.mz
  have qmx := hq.mx
  have qmy := hq.my
  have x0 := ha.x.mag.1
  have y0 := ha.y.mag.1
  have zz0 := ha.z.mag.1
  have bz0 := hz.mag.1
  simp only [gej_add_zinv_var]
  rw [gej_verify_ok chk _ ha, obind, ge_verify_ok chk _ hq, obind, fe_verify_ok chk _ hz, obind]
  suffices H : ∃ r, gej_add_zinv_var_impl chk a q bzinv = some r ∧ GejOK r ∧ JOn b r ∧
      toPtJ b r = toPtJ b a + toPtZ b q (toF bzinv)⁻¹ by
    obtain ⟨r, e, hr, h2, h3⟩ := H
    rw [e, obind, gej_verify_ok chk _ hr, obind]
    exact ⟨r, rfl, hr, h2, h3⟩
  simp only [gej_add_zinv_var_impl]
  by_cases ai : a.infinity = 0
  swap
  · rw [bne_inf' _ ai]
    simp only [ite_true]
    obtain ⟨c2, e1, v1, m1, -, f1⟩ := fe_sqr_F chk bzinv hz (by omega)
    obtain ⟨c3, e2, v2, m2, -, f2⟩ := fe_mul_F chk c2 bzinv v1 hz (by omega) (by omega)
    obtain ⟨rx, e3, v3, m3, -, f3⟩ := fe_mul_F chk q.x c2 hq.x v1 (by omega) (by omega)
    obtain ⟨ry, e4, v4, m4, -, f4⟩ := fe_mul_F chk q.y c3 hq.y v2 (by omega) (by omega)
    obtain ⟨rz, e5, v5, -, m5, f5, -⟩ := fe_set_int_F chk 1 (by decide) (by decide)
    simp only [show ((1 : Int) = 0) = False by decide, ite_false] at m5
    simp only [e1, e2, e3, e4, e5, obind]
    have hr : GejOK ⟨rx, ry, rz, q.infinity⟩ := gejOK_mk v3 v4 v5 (by omega) (by omega) (by omega) hq.inf
    have fz : toF rz = 1 := by rw [f5]; simp
    by_cases qi : q.infinity = 0
    · have fx : toF rx = toF q.x * toF bzinv ^ 2 := by rw [f3, f1]
      have fy : toF ry = toF q.y * toF bzinv ^ 3 := by rw [f4, f2, f1]; ring
      obtain ⟨-, oq⟩ := honq qi
      refine ⟨_, rfl, hr, fun _ => ⟨by simp only [fz]; exact one_ne_zero, ?_⟩, ?_⟩
      · simp only [fx, fy, fz]; exact onJ_scale b q _ hz0 oq
      · rw [toPtJ_fin qi, toPtJ_inf ai, zero_add, toPtZ_scale b q _ hz0 qi]
        simp only [fx, fy, fz]
    · refine ⟨_, rfl, hr, fun q' => absurd q' qi, ?_⟩
      rw [toPtJ_inf qi, toPtJ_inf ai, zero_add]
      unfold toPtZ
      rw [ite_eq_right qi]
  rw [bne_inf _ ai]
  simp only [Bool.false_eq_true, ite_false]
  by_cases qi : q.infinity = 0
  swap
  · rw [bne_inf' _ qi]
    simp only [ite_true]
    refine ⟨a, rfl, ha, hona, ?_⟩
    unfold toPtZ
    rw [ite_eq_right qi, add_zero]
  rw [bne_inf _ qi]
  simp only [Bool.false_eq_true, ite_false]
  obtain ⟨z0, oa⟩ := hona ai
  obtain ⟨-, oq0⟩ := honq qi
  have oq := onJ_scale b q _ hz0 oq0
  obtain ⟨az, ea, va, ma, -, fa⟩ := fe_mul_F chk a.z bzinv ha.z hz (by omega) (by omega)
  obtain ⟨z12, e0, vz, mz, -, fz⟩ := fe_sqr_F chk az va (by omega)
  obtain ⟨u2, e1, v1, m1, -, f1⟩ := fe_mul_F chk q.x z12 hq.x vz (by omega) (by omega)
  obtain ⟨s2, e2, v2, m2, -, f2⟩ := fe_mul_F chk q.y z12 hq.y vz (by omega) (by omega)
  obtain ⟨s3, e3, v3, m3, -, f3⟩ := fe_mul_F chk s2 az v2 va (by omega) (by omega)
  obtain ⟨h1, e4, v4, m4, -, f4⟩ := fe_negate_F chk a.x 4 ha.x (by decide) (by decide) (by omega)
  obtain ⟨h2, e5, v5, m5, -, f5⟩ := fe_add_F chk h1 u2 v4 v1 (by omega)
  obtain ⟨i1, e6, v6, m6, -, f6⟩ := fe_negate_F chk s3 1 v3 (by decide) (by decide) (by omega)
  obtain ⟨i2, e7, v7, m7, -, f7⟩ := fe_add_F chk i1 a.y v6 ha.y (by omega)
  have hF : toF h2 = toF q.x * toF bzinv ^ 2 * toF a.z ^ 2 - toF a.x * 1 ^ 2 := by
    rw [f5, f4, f1, fz, fa]; ring
  have iF : toF i2 = toF a.y * 1 ^ 3 - toF q.y * toF bzinv ^ 3 * toF a.z ^ 3 := by
    rw [f7, f6, f3, f2, fz, fa]; ring
  rw [ea, obind, e0, obind, e1, obind, e2, obind, e3, obind]
  simp only [GEJ_X_MAX]
  rw [e4, obind, e5, obind, e6, obind, e7, obind, fe_normalizes_to_zero_var_F chk h2 v5, obind]
  rw [toPtZ_scale b q _ hz0 qi, toPtJ_fin ai]
  by_cases hh : toF h2 = 0
  · simp only [hh, decide_true, ite_true]
    rw [fe_normalizes_to_zero_var_F chk i2 v7, obind]
    by_cases ii : toF i2 = 0
    · simp only [ii, decide_true, ite_true]
      obtain ⟨r, rz, e, hr, ri, hro, hp, -, -⟩ := gej_double_var_spec chk b hb hY a ha hona none
      have eq := ptJ_eq_of b _ _ _ _ _ _ z0 one_ne_zero (by rw [← hF]; exact hh) (by rw [← iF]; exact ii)
      rw [e, obind]
      exact ⟨r, rfl, hr, hro, by rw [hp, toPtJ_fin ai, ← eq]⟩
    · simp only [ii, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨r, e, hr, ri, -⟩ := gej_set_infinity_spec chk
      have hopp := ptJ_add_opp b _ _ _ _ _ _ hb z0 one_ne_zero oa oq (by rw [← hF]; exact hh) (by rw [← iF]; exact ii)
      rw [e]
      exact ⟨r, rfl, hr, fun q => absurd q (by rw [ri]; decide), by rw [toPtJ_inf (by rw [ri]; decide), hopp]⟩
  · simp only [hh, decide_false, Bool.false_eq_true, ite_false]
    obtain ⟨rz, e8, v8, m8, -, f8⟩ := fe_mul_F chk a.z h2 ha.z v5 (by omega) (by omega)
    obtain ⟨g2, e9, v9, m9, -, f9⟩ := fe_sqr_F chk h2 v5 (by omega)
    obtain ⟨g3, e10, v10, m10, -, f10⟩ := fe_negate_F chk g2 1 v9 (by decide) (by decide) (by omega)
    obtain ⟨k3, e11, v11, m11, -, f11⟩ := fe_mul_F chk g3 h2 v10 v5 (by omega) (by omega)
    obtain ⟨t1, e12, v12, m12, -, f12⟩ := fe_mul_F chk a.x g3 ha.x v10 (by omega) (by omega)
    obtain ⟨x1, e13, v13, m13, -, f13⟩ := fe_sqr_F chk i2 v7 (by omega)
    obtain ⟨x2, e14, v14, m14, -, f14⟩ := fe_add_F chk x1 k3 v13 v11 (by omega)
    obtain ⟨x3, e15, v15, m15, -, f15⟩ := fe_add_F chk x2 t1 v14 v12 (by omega)
    obtain ⟨x4, e16, v16, m16, -, f16⟩ := fe_add_F chk x3 t1 v15 v12 (by omega)
    obtain ⟨t2, e17, v17, m17, -, f17⟩ := fe_add_F chk t1 x4 v12 v16 (by omega)
    obtain ⟨y1, e18, v18, m18, -, f18⟩ := fe_mul_F chk t2 i2 v17 v7 (by omega) (by omega)
    obtain ⟨k4, e19, v19, m19, -, f19⟩ := fe_mul_F chk k3 a.y v11 ha.y (by omega) (by omega)
    obtain ⟨y2, e20, v20, m20, -, f20⟩ := fe_add_F chk y1 k4 v18 v19 (by omega)
    rw [e8, obind, e9, obind, e10, obind, e11, obind, e12, obind, e13, obind, e14, obind, e15, obind, e16, obind,
      e17, obind, e18, obind, e19, obind, e20, obind]
    have key := ptJ_add_eq b _ _ _ _ _ _ (toF a.x * 1 ^ 2) (toF a.y * 1 ^ 3) (toF h2) (toF i2) (toF x4) (toF y2)
      (toF rz) hb z0 one_ne_zero oa oq rfl rfl (by rw [hF]) (by rw [iF]) hh
      (by rw [f16, f15, f14, f13, f12, f11, f10, f9]; ring)
      (by rw [f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9]; ring)
      (by rw [f8]; ring)
    have hr : GejOK ⟨x4, y2, rz, 0⟩ := gejOK_mk v16 v20 v8 (by omega) (by omega) (by omega) (Or.inl rfl)
    exact ⟨⟨x4, y2, rz, 0⟩, rfl, hr, fun _ => ⟨by rw [f8]; exact mul_ne_zero z0 hh, key.1⟩,
      by rw [toPtJ_fin rfl]; exact key.2⟩

theorem ite_chk {α : Type} {chk : Bool} {A B : α} (h : chk = true → A = B) : (if chk = true then A else B) = B := by
  cases chk
  · rfl
  · exact h rfl

theorem gej_rescale_spec (chk : Bool) (b : F) (r : Gej) (s : Fe) (hr : GejOK r) (hs : Valid s) (ms : s.magnitude ≤ 8)
    (hs0 : toF s ≠ 0) (hon : JOn b r) :
    ∃ o, gej_rescale chk r s = some o ∧ GejOK o ∧ o.infinity = r.infinity ∧ JOn b o ∧ toPtJ b o = toPtJ b r ∧
      toF o.x = toF r.x * toF s ^ 2 ∧ toF o.y = toF r.y * toF s ^ 3 ∧ toF o.z = toF r.z * toF s := by
  have mx := hr.mx
  have my := hr.my
  have mz := hr.mz
  have s0 := hs.mag.1
  obtain ⟨zz, e1, v1, m1, -, f1⟩ := fe_sqr_F chk s hs ms
  obtain ⟨rx, e2, v2, m2, -, f2⟩ := fe_mul_F chk r.x zz hr.x v1 (by omega) (by omega)
  obtain ⟨ry, e3, v3, m3, -, f3⟩ := fe_mul_F chk r.y zz hr.y v1 (by omega) (by omega)
  obtain ⟨ry2, e4, v4, m4, -, f4⟩ := fe_mul_F chk ry s v3 hs (by omega) (by omega)
  obtain ⟨rz, e5, v5, m5, -, f5⟩ := fe_mul_F chk r.z s hr.z hs (by omega) (by omega)
  have ho : GejOK ⟨rx, ry2, rz, r.infinity⟩ := gejOK_mk v2 v4 v5 (by omega) (by omega) (by omega) hr.inf
  have hv : vcheck chk (!decide (toF s = 0)) = some () := vcheck_ok (by simp [hs0])
  simp only [gej_rescale, gej_verify_ok chk _ hr, fe_verify_ok chk _ hs, e1, e2, e3, e4, e5, gej_verify_ok chk _ ho,
    obind]
  rw [ite_chk (fun hc => by subst hc; rw [fe_normalizes_to_zero_var_F true s hs, obind, hv, obind])]
  have fx : toF rx = toF r.x * toF s ^ 2 := by rw [f2, f1]
  have fy : toF ry2 = toF r.y * toF s ^ 3 := by rw [f4, f3, f1]; ring
  have fz : toF rz = toF r.z * toF s := f5
  refine ⟨_, rfl, ho, rfl, fun hi => ?_, ?_, fx, fy, fz⟩
  · obtain ⟨z0, o⟩ := hon hi
    refine ⟨by simp only [fz]; exact mul_ne_zero z0 hs0, ?_⟩
    simp only [fx, fy, fz]
    unfold OnJ at o ⊢
    linear_combination toF s ^ 6 * o
  · unfold toPtJ
    simp only
    split
    · simp only [fx, fy, fz]
      rw [← ptJ_scale b (toF r.x) (toF r.y) (toF r.z) (toF s) hs0]
      congr 1 <;> ring
    · rfl

end Group
