import Group.Double

namespace Group

open Field Spec Modinv

theorem gej_add_ge_var_spec (chk : Bool) (b : F) (hb : b ≠ 0) (hY : NoY b) (a : Gej) (q : Ge) (ha : GejOK a)
    (hq : GeOK q) (hona : JOn b a) (honq : GeOn b q) (rzr : Option Fe) (hrz : a.infinity ≠ 0 → rzr = none) :
    ∃ r rz, gej_add_ge_var chk a q rzr = some (r, rz) ∧ GejOK r ∧ JOn b r ∧ toPtJ b r = toPtJ b a + toPt b q ∧
      rz.isSome = rzr.isSome ∧ ∀ z, rz = some z → Valid z ∧ (a.infinity = 0 → toF r.z = toF a.z * toF z) := by
  have mx := ha.mx
  have my := ha.my
  have mzz := ha.mz
  have qmx := hq.mx
  have qmy := hq.my
  have x0 := ha.x.mag.1
  have y0 := ha.y.mag.1
  have zz0 := ha.z.mag.1
  simp only [gej_add_ge_var]
  rw [gej_verify_ok chk _ ha, obind, ge_verify_ok chk _ hq, obind]
  suffices H : ∃ r rz, gej_add_ge_var_impl chk a q rzr = some (r, rz) ∧ GejOK r ∧ JOn b r ∧
      toPtJ b r = toPtJ b a + toPt b q ∧ rz.isSome = rzr.isSome ∧
      ∀ z, rz = some z → Valid z ∧ (a.infinity = 0 → toF r.z = toF a.z * toF z) by
    obtain ⟨r, rz, e, hr, h2, h3, h4, h5⟩ := H
    rw [e, obind]
    simp only
    rw [gej_verify_ok chk _ hr, obind]
    have hv : rzr_verify chk rz = some () := by
      cases rz with
      | none => rfl
      | some z => exact fe_verify_ok chk z (h5 z rfl).1
    rw [hv, obind]
    exact ⟨r, rz, rfl, hr, h2, h3, h4, h5⟩
  simp only [gej_add_ge_var_impl]
  by_cases ai : a.infinity = 0
  swap
  · rw [bne_inf' _ ai]
    simp only [ite_true]
    have hn := hrz ai
    subst hn
    rw [vbind _ (show (none : Option Fe).isNone = true from rfl)]
    obtain ⟨r, e, hr, ri, -, -, -, hro, hp⟩ := gej_set_ge_spec chk b q hq
    rw [e, obind]
    refine ⟨r, none, rfl, hr, hro honq, by rw [hp, toPtJ_inf ai, zero_add], rfl, fun z hz => by simp at hz⟩
  rw [bne_inf _ ai]
  simp only [Bool.false_eq_true, ite_false]
  by_cases qi : q.infinity = 0
  swap
  · rw [bne_inf' _ qi]
    simp only [ite_true]
    obtain ⟨o, eo, vo, -, -, fo, -⟩ := fe_set_int_F chk 1 (by decide) (by decide)
    have hp : toPtJ b a = toPtJ b a + toPt b q := by rw [toPt_inf qi, add_zero]
    cases rzr with
    | none =>
      simp only [rzr_set_int, pure_bind]
      exact ⟨a, none, rfl, ha, hona, hp, rfl, fun z hz => by simp at hz⟩
    | some z0 =>
      simp only [rzr_set_int, eo, obind, pure_bind]
      refine ⟨a, some o, rfl, ha, hona, hp, rfl, fun z hz => ?_⟩
      simp only [Option.some.injEq] at hz
      subst hz
      exact ⟨vo, fun _ => by rw [fo]; simp⟩
  rw [bne_inf _ qi]
  simp only [Bool.false_eq_true, ite_false]
  obtain ⟨z0, oa⟩ := hona ai
  have oq := honq qi
  obtain ⟨z12, e0, vz, mz, -, fz⟩ := fe_sqr_F chk a.z ha.z (by omega)
  obtain ⟨u2, e1, v1, m1, -, f1⟩ := fe_mul_F chk q.x z12 hq.x vz (by omega) (by omega)
  obtain ⟨s2, e2, v2, m2, -, f2⟩ := fe_mul_F chk q.y z12 hq.y vz (by omega) (by omega)
  obtain ⟨s3, e3, v3, m3, -, f3⟩ := fe_mul_F chk s2 a.z v2 ha.z (by omega) (by omega)
  obtain ⟨h1, e4, v4, m4, -, f4⟩ := fe_negate_F chk a.x 4 ha.x (by decide) (by decide) (by omega)
  obtain ⟨h2, e5, v5, m5, -, f5⟩ := fe_add_F chk h1 u2 v4 v1 (by omega)
  obtain ⟨i1, e6, v6, m6, -, f6⟩ := fe_negate_F chk s3 1 v3 (by decide) (by decide) (by omega)
  obtain ⟨i2, e7, v7, m7, -, f7⟩ := fe_add_F chk i1 a.y v6 ha.y (by omega)
  have hF : toF h2 = toF q.x * toF a.z ^ 2 - toF a.x * 1 ^ 2 := by rw [f5, f4, f1, fz]; ring
  have iF : toF i2 = toF a.y * 1 ^ 3 - toF q.y * toF a.z ^ 3 := by rw [f7, f6, f3, f2, fz]; ring
  rw [e0, obind, e1, obind, e2, obind, e3, obind]
  simp only [GEJ_X_MAX]
  rw [e4, obind, e5, obind, e6, obind, e7, obind, fe_normalizes_to_zero_var_F chk h2 v5, obind]
  rw [toPt_fin qi, toPtJ_fin ai]
  by_cases hh : toF h2 = 0
  · simp only [hh, decide_true, ite_true]
    rw [fe_normalizes_to_zero_var_F chk i2 v7, obind]
    by_cases ii : toF i2 = 0
    · simp only [ii, decide_true, ite_true]
      obtain ⟨r, rz, e, hr, ri, hro, hp, hs, hz⟩ := gej_double_var_spec chk b hb hY a ha hona rzr
      have eq := ptJ_eq_of b _ _ _ _ _ _ z0 one_ne_zero (by rw [← hF]; exact hh) (by rw [← iF]; exact ii)
      refine ⟨r, rz, e, hr, hro, by rw [hp, toPtJ_fin ai, ← eq], hs, fun z hz' => ?_⟩
      obtain ⟨vz', hz1, -⟩ := hz z hz'
      exact ⟨vz', hz1⟩
    · simp only [ii, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨r, e, hr, ri, -, -, rz0⟩ := gej_set_infinity_spec chk
      have hopp := ptJ_add_opp b _ _ _ _ _ _ hb z0 one_ne_zero oa oq (by rw [← hF]; exact hh) (by rw [← iF]; exact ii)
      have hro : JOn b r := fun q => absurd q (by rw [ri]; decide)
      have hp : toPtJ b r = ptJ b (toF a.x) (toF a.y) (toF a.z) + ptJ b (toF q.x) (toF q.y) 1 := by
        rw [toPtJ_inf (by rw [ri]; decide), hopp]
      obtain ⟨o, eo, vo, -, -, fo, -⟩ := fe_set_int_F chk 0 (le_refl _) (by decide)
      cases rzr with
      | none =>
        simp only [rzr_set_int, e, obind, pure_bind]
        exact ⟨r, none, rfl, hr, hro, hp, rfl, fun z hz => by simp at hz⟩
      | some z0' =>
        simp only [rzr_set_int, eo, e, obind, pure_bind]
        refine ⟨r, some o, rfl, hr, hro, hp, rfl, fun z hz => ?_⟩
        simp only [Option.some.injEq] at hz
        subst hz
        exact ⟨vo, fun _ => by rw [rz0, fo]; simp⟩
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
    refine ⟨⟨x4, y2, rz, 0⟩, rzr.map fun _ => h2, rfl, hr, fun _ => ⟨by rw [f8]; exact mul_ne_zero z0 hh, key.1⟩,
      by rw [toPtJ_fin rfl]; exact key.2, by cases rzr <;> rfl, fun z hz => ?_⟩
    cases rzr with
    | none => simp at hz
    | some z' =>
      simp only [Option.map_some, Option.some.injEq] at hz
      subst hz
      exact ⟨v5, fun _ => f8⟩

end Group
