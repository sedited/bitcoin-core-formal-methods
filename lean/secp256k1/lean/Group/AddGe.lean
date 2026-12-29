import Group.Double
import Group.ConstTime
import Group.AddGeAlg

namespace Group

open Field Spec Modinv Group

theorem fe_one_valid : Valid fe_one :=
  ⟨⟨by decide, by decide⟩, Or.inr rfl, fun _ => by decide, by simp only [MagOK]; decide,
    fun _ => by simp only [NormOK, Field.val]; decide⟩

theorem fe_one_F : toF fe_one = 1 := by
  unfold toF
  rw [show Field.val fe_one.n = 1 from rfl, Nat.cast_one]

theorem fe_one_mag : fe_one.magnitude = 1 := rfl

theorem fe_cmov_M (chk : Bool) (r a : Fe) (flag : Int) (hr : Valid r) (ha : Valid a) (hf : flag = 0 ∨ flag = 1) :
    ∃ o, fe_cmov chk r a flag = some o ∧ Valid o ∧ toF o = (if flag = 1 then toF a else toF r) ∧
      o.magnitude = max a.magnitude r.magnitude := by
  obtain ⟨o, h1, h2, h3, h4, -⟩ := fe_cmov_spec chk r a flag hr ha hf
  refine ⟨o, h1, h2, ?_, h4⟩
  unfold toF
  rw [h3]
  split <;> rfl

theorem cmov_F (chk : Bool) (r a : Fe) (flag : Int) (hr : Valid r) (ha : Valid a) (hf : flag = 0 ∨ flag = 1) :
    ∃ o, fe_cmov chk r a flag = some o ∧ Valid o ∧ o.magnitude = max a.magnitude r.magnitude ∧
      toF o = (if flag = 1 then toF a else toF r) := by
  obtain ⟨o, h1, h2, h3, h4, -⟩ := fe_cmov_spec chk r a flag hr ha hf
  refine ⟨o, h1, h2, h4, ?_⟩
  unfold toF
  rw [h3]
  split <;> rfl

theorem flag01 (c : Prop) [Decidable c] : (if c then (1 : Int) else 0) = 0 ∨ (if c then (1 : Int) else 0) = 1 := by
  split <;> simp

theorem flag10 (c : Prop) [Decidable c] : (if c then (0 : Int) else 1) = 0 ∨ (if c then (0 : Int) else 1) = 1 := by
  split <;> simp

theorem two_F : (((2 : ℤ).toNat : ℕ) : F) = 2 := by
  rw [show (2 : ℤ).toNat = 2 from rfl]; norm_num

theorem gej_add_ge_spec (chk : Bool) (b : F) (hb : b ≠ 0) (a : Gej) (q : Ge) (ha : GejOK a) (hq : GeOK q)
    (qi : q.infinity = 0) (hona : JOn b a) (honq : GeOn b q) :
    ∃ r, gej_add_ge chk a q = some r ∧ GejOK r ∧ JOn b r ∧ toPtJ b r = toPtJ b a + toPt b q := by
  have mx := ha.mx
  have my := ha.my
  have mzz := ha.mz
  have qmx := hq.mx
  have qmy := hq.my
  have x0 := ha.x.mag.1
  have y0 := ha.y.mag.1
  have zz0 := ha.z.mag.1
  have qx0 := hq.x.mag.1
  have qy0 := hq.y.mag.1
  have gx : GEJ_X_MAX = 4 := rfl
  have gy : GEJ_Y_MAX = 4 := rfl
  simp only [gej_add_ge]
  rw [gej_verify_ok chk _ ha, obind, ge_verify_ok chk _ hq, obind]
  suffices H : ∃ r, gej_add_ge_impl chk a q = some r ∧ GejOK r ∧ JOn b r ∧ toPtJ b r = toPtJ b a + toPt b q by
    obtain ⟨r, e, hr, h2, h3⟩ := H
    rw [e, obind, gej_verify_ok chk _ hr, obind]
    exact ⟨r, rfl, hr, h2, h3⟩
  simp only [gej_add_ge_impl]
  rw [vbind _ (by simp [qi])]
  obtain ⟨zz, e0, vz, mz, -, fz⟩ := fe_sqr_F chk a.z ha.z (by omega)
  obtain ⟨u2, e1, v1, m1, -, f1⟩ := fe_mul_F chk q.x zz hq.x vz (by omega) (by omega)
  obtain ⟨s2, e2, v2, m2, -, f2⟩ := fe_mul_F chk q.y zz hq.y vz (by omega) (by omega)
  obtain ⟨s3, e3, v3, m3, -, f3⟩ := fe_mul_F chk s2 a.z v2 ha.z (by omega) (by omega)
  obtain ⟨t, e4, v4, m4, -, f4⟩ := fe_add_F chk a.x u2 ha.x v1 (by omega)
  obtain ⟨m, e5, v5, m5, -, f5⟩ := fe_add_F chk a.y s3 ha.y v3 (by omega)
  obtain ⟨rr, e6, v6, m6, -, f6⟩ := fe_sqr_F chk t v4 (by omega)
  obtain ⟨ma, e7, v7, m7, -, f7⟩ := fe_negate_F chk u2 1 v1 (by decide) (by decide) (by omega)
  obtain ⟨tt, e8, v8, m8, -, f8⟩ := fe_mul_F chk a.x ma ha.x v7 (by omega) (by omega)
  obtain ⟨rr2, e9, v9, m9, -, f9⟩ := fe_add_F chk rr tt v6 v8 (by omega)
  obtain ⟨ra, e10, v10, m10, -, f10⟩ := fe_mul_int_F chk a.y 2 ha.y (by decide) (by decide) (by omega)
  obtain ⟨ma2, e11, v11, m11, -, f11⟩ := fe_add_F chk ma a.x v7 ha.x (by omega)
  obtain ⟨ra2, e12, v12, m12, f12⟩ := cmov_F chk ra rr2 (if decide (toF m = 0) = true then 0 else 1) v10 v9
    (flag10 _)
  obtain ⟨ma3, e13, v13, m13, f13⟩ := cmov_F chk ma2 m (if decide (toF m = 0) = true then 0 else 1) v11 v5
    (flag10 _)
  obtain ⟨n1, e14, v14, m14, -, f14⟩ := fe_sqr_F chk ma3 v13 (by omega)
  obtain ⟨q1, e15, v15, m15, -, f15⟩ := fe_negate_F chk t (GEJ_X_MAX + 1) v4 (by decide) (by decide) (by omega)
  obtain ⟨q2, e16, v16, m16, -, f16⟩ := fe_mul_F chk q1 n1 v15 v14 (by omega) (by omega)
  obtain ⟨n2, e17, v17, m17, -, f17⟩ := fe_sqr_F chk n1 v14 (by omega)
  obtain ⟨n3, e18, v18, m18, f18⟩ := cmov_F chk n2 m (if decide (toF m = 0) = true then 1 else 0) v17 v5
    (flag01 _)
  obtain ⟨t2, e19, v19, m19, -, f19⟩ := fe_sqr_F chk ra2 v12 (by omega)
  obtain ⟨rz, e20, v20, m20, -, f20⟩ := fe_mul_F chk a.z ma3 ha.z v13 (by omega) (by omega)
  obtain ⟨t3, e21, v21, m21, -, f21⟩ := fe_add_F chk t2 q2 v19 v16 (by omega)
  obtain ⟨t4, e22, v22, m22, -, f22⟩ := fe_mul_int_F chk t3 2 v21 (by decide) (by decide) (by omega)
  obtain ⟨t5, e23, v23, m23, -, f23⟩ := fe_add_F chk t4 q2 v22 v16 (by omega)
  obtain ⟨t6, e24, v24, m24, -, f24⟩ := fe_mul_F chk t5 ra2 v23 v12 (by omega) (by omega)
  obtain ⟨t7, e25, v25, m25, -, f25⟩ := fe_add_F chk t6 n3 v24 v18 (by omega)
  obtain ⟨ry, e26, v26, m26, -, f26⟩ := fe_negate_F chk t7 (GEJ_Y_MAX + 2) v25 (by decide) (by decide) (by omega)
  obtain ⟨ry2, e27, v27, m27, -, f27⟩ := fe_half_F chk ry v26 (by omega)
  obtain ⟨rx2, e28, v28, m28, f28⟩ := cmov_F chk t3 q.x a.infinity v21 hq.x ha.inf
  obtain ⟨ry3, e29, v29, m29, f29⟩ := cmov_F chk ry2 q.y a.infinity v27 hq.y ha.inf
  obtain ⟨rz2, e30, v30, m30, f30⟩ := cmov_F chk rz fe_one a.infinity v20 fe_one_valid ha.inf
  rw [e0, obind, e1, obind, e2, obind, e3, obind, e4, obind, e5, obind, e6, obind, e7, obind, e8, obind, e9, obind,
    fe_normalizes_to_zero_F chk m v5, obind, e10, obind, e11, obind, e12, obind, e13, obind, e14, obind, e15, obind,
    e16, obind, e17, obind, e18, obind, e19, obind, e20, obind, e21, obind, e22, obind, e23, obind, e24, obind,
    e25, obind, e26, obind, e27, obind, e28, obind, e29, obind, e30, obind, fe_normalizes_to_zero_F chk rz2 v30, obind]
  have hr : ∀ i : Int, (i = 0 ∨ i = 1) → GejOK ⟨rx2, ry3, rz2, i⟩ := fun i hi =>
    gejOK_mk v28 v29 v30 (by rw [m28]; omega) (by rw [m29]; omega) (by rw [m30, fe_one_mag]; omega) hi
  rw [two_F] at f10 f22
  rcases ha.inf with ai | ai
  · rw [ai] at f28 f29 f30
    simp only [show ((0 : Int) = 1) = False from by simp, ite_false] at f28 f29 f30
    obtain ⟨z0, oa⟩ := hona ai
    have oq := honq qi
    have hU2 : toF u2 = toF q.x * toF a.z ^ 2 := by rw [f1, fz]
    have hS2 : toF s3 = toF q.y * toF a.z ^ 3 := by rw [f3, f2, fz]; ring
    have hT : toF t = toF a.x + toF u2 := f4
    have hM : toF m = toF a.y + toF s3 := f5
    have hR : toF rr2 = toF t ^ 2 + toF a.x * -toF u2 := by rw [f9, f6, f8, f7]
    have hRa : toF ra2 = if toF m = 0 then 2 * toF a.y else toF rr2 := by
      rw [f12, f10]; by_cases h : toF m = 0 <;> simp [h]
    have hMa : toF ma3 = if toF m = 0 then -toF u2 + toF a.x else toF m := by
      rw [f13, f11, f7]; by_cases h : toF m = 0 <;> simp [h]
    have hn : toF n3 = if toF m = 0 then toF m else (toF ma3 ^ 2) ^ 2 := by
      rw [f18, f17, f14]; by_cases h : toF m = 0 <;> simp [h]
    have hX : toF t3 = toF ra2 ^ 2 + -toF t * toF ma3 ^ 2 := by rw [f21, f19, f16, f15, f14]
    have hY : toF ry2 = -((2 * toF t3 + -toF t * toF ma3 ^ 2) * toF ra2 + toF n3) / 2 := by
      rw [f27, f26, f25, f24, f23, f22, f16, f15, f14]
    have hZ : toF rz = toF a.z * toF ma3 := f20
    obtain ⟨A1, A2⟩ := add_ge_alg b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb z0 oa oq hU2 hS2 hT hM hR hRa hMa hn hX hY hZ
    rw [toPtJ_fin ai, toPt_fin qi]
    by_cases hz : toF rz = 0
    · have hz2 : toF rz2 = 0 := by rw [f30, hz]
      simp only [hz2, decide_true, ite_true]
      refine ⟨_, rfl, hr 1 (Or.inr rfl), fun h => absurd h (show (1 : Int) ≠ 0 by decide), ?_⟩
      rw [toPtJ_inf (show (1 : Int) ≠ 0 by decide), A1 hz]
    · have hz2 : toF rz2 ≠ 0 := by rw [f30]; exact hz
      simp only [hz2, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨on3, eq3⟩ := A2 hz
      refine ⟨_, rfl, hr 0 (Or.inl rfl), fun _ => ⟨hz2, by rw [f28, f29, f30]; exact on3⟩, ?_⟩
      rw [toPtJ_fin rfl]
      simp only
      rw [f28, f29, f30]
      exact eq3
  · rw [ai] at f28 f29 f30
    simp only [ite_true] at f28 f29 f30
    have hz2 : toF rz2 ≠ 0 := by rw [f30, fe_one_F]; exact one_ne_zero
    simp only [hz2, decide_false, Bool.false_eq_true, ite_false]
    have oq := honq qi
    refine ⟨_, rfl, hr 0 (Or.inl rfl), fun _ => ⟨hz2, by rw [f28, f29, f30, fe_one_F]; exact oq⟩, ?_⟩
    rw [toPtJ_fin rfl, toPtJ_inf (by rw [ai]; decide), zero_add, toPt_fin qi]
    simp only
    rw [f28, f29, f30, fe_one_F]

end Group
