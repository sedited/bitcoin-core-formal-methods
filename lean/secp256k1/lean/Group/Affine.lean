import Group.Zinv

namespace Group

open Field Spec Modinv

theorem ge_set_gej_zinv_spec (chk : Bool) (b : F) (a : Gej) (zi : Fe) (ha : GejOK a) (hz : Valid zi)
    (mz : zi.magnitude ≤ 8) (ai : a.infinity = 0) :
    ∃ r, ge_set_gej_zinv chk a zi = some r ∧ GeOK r ∧ r.infinity = 0 ∧ toF r.x = toF a.x * toF zi ^ 2 ∧
      toF r.y = toF a.y * toF zi ^ 3 ∧ (toF zi * toF a.z = 1 → JOn b a → GeOn b r ∧ toPt b r = toPtJ b a) := by
  have mx := ha.mx
  have my := ha.my
  have z0 := hz.mag.1
  obtain ⟨zi2, e1, v1, m1, -, f1⟩ := fe_sqr_F chk zi hz mz
  obtain ⟨zi3, e2, v2, m2, -, f2⟩ := fe_mul_F chk zi2 zi v1 hz (by omega) (by omega)
  obtain ⟨rx, e3, v3, m3, -, f3⟩ := fe_mul_F chk a.x zi2 ha.x v1 (by omega) (by omega)
  obtain ⟨ry, e4, v4, m4, -, f4⟩ := fe_mul_F chk a.y zi3 ha.y v2 (by omega) (by omega)
  have hr : GeOK ⟨rx, ry, 0⟩ := geOK_mk v3 v4 (by omega) (by omega) (Or.inl rfl)
  simp only [ge_set_gej_zinv]
  rw [gej_verify_ok chk _ ha, obind, fe_verify_ok chk _ hz, obind, vbind _ (by simp [ai]), e1, obind, e2, obind,
    e3, obind, e4, obind, ge_verify_ok chk _ hr, obind]
  have fx : toF rx = toF a.x * toF zi ^ 2 := by rw [f3, f1]
  have fy : toF ry = toF a.y * toF zi ^ 3 := by rw [f4, f2, f1]; ring
  refine ⟨_, rfl, hr, rfl, fx, fy, fun hzz hon => ?_⟩
  obtain ⟨zz0, o⟩ := hon ai
  have zi0 : toF zi ≠ 0 := left_ne_zero_of_mul (by rw [hzz]; exact one_ne_zero)
  refine ⟨fun _ => ?_, ?_⟩
  · simp only [fx, fy]
    unfold OnJ at o ⊢
    have e : toF a.z = (toF zi)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hzz)
    rw [e] at o
    field_simp at o ⊢
    linear_combination o
  · rw [toPt_fin rfl, toPtJ_fin ai]
    simp only [fx, fy]
    rw [← ptJ_scale b (toF a.x) (toF a.y) (toF a.z) (toF zi) zi0, hzz]
    congr 1 <;> ring

theorem ge_set_ge_zinv_spec (chk : Bool) (b : F) (a : Ge) (zi : Fe) (ha : GeOK a) (hz : Valid zi)
    (mz : zi.magnitude ≤ 8) (ai : a.infinity = 0) :
    ∃ r, ge_set_ge_zinv chk a zi = some r ∧ GeOK r ∧ r.infinity = 0 ∧ toF r.x = toF a.x * toF zi ^ 2 ∧
      toF r.y = toF a.y * toF zi ^ 3 ∧ (toF zi ≠ 0 → GeOnZ b a (toF zi)⁻¹ → GeOn b r ∧ toPt b r = toPtZ b a (toF zi)⁻¹) := by
  have mx := ha.mx
  have my := ha.my
  have z0 := hz.mag.1
  obtain ⟨zi2, e1, v1, m1, -, f1⟩ := fe_sqr_F chk zi hz mz
  obtain ⟨zi3, e2, v2, m2, -, f2⟩ := fe_mul_F chk zi2 zi v1 hz (by omega) (by omega)
  obtain ⟨rx, e3, v3, m3, -, f3⟩ := fe_mul_F chk a.x zi2 ha.x v1 (by omega) (by omega)
  obtain ⟨ry, e4, v4, m4, -, f4⟩ := fe_mul_F chk a.y zi3 ha.y v2 (by omega) (by omega)
  have hr : GeOK ⟨rx, ry, 0⟩ := geOK_mk v3 v4 (by omega) (by omega) (Or.inl rfl)
  simp only [ge_set_ge_zinv]
  rw [ge_verify_ok chk _ ha, obind, fe_verify_ok chk _ hz, obind, vbind _ (by simp [ai]), e1, obind, e2, obind,
    e3, obind, e4, obind, ge_verify_ok chk _ hr, obind]
  have fx : toF rx = toF a.x * toF zi ^ 2 := by rw [f3, f1]
  have fy : toF ry = toF a.y * toF zi ^ 3 := by rw [f4, f2, f1]; ring
  refine ⟨_, rfl, hr, rfl, fx, fy, fun zi0 hon => ?_⟩
  obtain ⟨-, o⟩ := hon ai
  refine ⟨fun _ => ?_, ?_⟩
  · simp only [fx, fy]
    exact onJ_scale b a _ zi0 o
  · rw [toPt_fin rfl, toPtZ_scale b a _ zi0 ai]
    simp only [fx, fy]

theorem inv_exists (chk : Bool) (x : Fe) (hx : Valid x) (h0 : H0c) :
    ∃ r, fe_inv chk x = some r ∧ Valid r ∧ r.magnitude ≤ 1 ∧ (toF x ≠ 0 → toF r = (toF x)⁻¹) := by
  obtain ⟨r, h1, h2, -, h4, -, -⟩ := fe_inv_spec chk x hx (h0 _ (Nat.mod_lt _ (by decide)))
  refine ⟨r, h1, h2, by rw [h4]; split <;> decide, fun hz => ?_⟩
  obtain ⟨r', h1', -, -, -, h5'⟩ := fe_inv_F chk x hx h0 hz
  rw [h1] at h1'
  cases h1'
  exact h5'

theorem inv_var_exists (chk : Bool) (fuel : ℕ) (hfuel : 12 ≤ fuel) (x : Fe) (hx : Valid x) (h0 : H0) :
    ∃ r, fe_inv_var chk fuel x = some r ∧ Valid r ∧ r.magnitude ≤ 1 ∧ (toF x ≠ 0 → toF r = (toF x)⁻¹) := by
  obtain ⟨r, h1, h2, -, h4, -, -⟩ := fe_inv_var_spec chk fuel hfuel x hx (h0 _ (Nat.mod_lt _ (by decide)))
  refine ⟨r, h1, h2, by rw [h4]; split <;> decide, fun hz => ?_⟩
  obtain ⟨r', h1', -, -, -, h5'⟩ := fe_inv_var_F chk fuel hfuel x hx h0 hz
  rw [h1] at h1'
  cases h1'
  exact h5'

theorem affine_rep (b X Y Z : F) (hZ : Z ≠ 0) (h : OnJ b X Y Z) :
    OnJ b (X * Z⁻¹ ^ 2) (Y * (Z⁻¹ * Z⁻¹ ^ 2)) 1 ∧ ptJ b (X * Z⁻¹ ^ 2) (Y * (Z⁻¹ * Z⁻¹ ^ 2)) 1 = ptJ b X Y Z := by
  constructor
  · unfold OnJ at h ⊢
    field_simp
    linear_combination h
  · rw [← ptJ_scale b X Y Z Z⁻¹ (inv_ne_zero hZ)]
    congr 1
    · ring
    · ring
    · field_simp

theorem ge_set_gej_spec (chk : Bool) (b : F) (a : Gej) (ha : GejOK a) (hon : JOn b a) (h0 : H0c) :
    ∃ r a', ge_set_gej chk a = some (r, a') ∧ GeOK r ∧ GejOK a' ∧ r.infinity = a.infinity ∧
      a'.infinity = a.infinity ∧ r.x = a'.x ∧ r.y = a'.y ∧ toF a'.z = 1 ∧ GeOn b r ∧ JOn b a' ∧
      toPt b r = toPtJ b a ∧ toPtJ b a' = toPtJ b a := by
  have mx := ha.mx
  have my := ha.my
  obtain ⟨az, e1, v1, m1, f1⟩ := inv_exists chk a.z ha.z h0
  have z0 := v1.mag.1
  obtain ⟨z2, e2, v2, m2, -, f2⟩ := fe_sqr_F chk az v1 (by omega)
  obtain ⟨z3, e3, v3, m3, -, f3⟩ := fe_mul_F chk az z2 v1 v2 (by omega) (by omega)
  obtain ⟨ax, e4, v4, m4, -, f4⟩ := fe_mul_F chk a.x z2 ha.x v2 (by omega) (by omega)
  obtain ⟨ay, e5, v5, m5, -, f5⟩ := fe_mul_F chk a.y z3 ha.y v3 (by omega) (by omega)
  obtain ⟨one, e6, v6, -, m6, f6, -⟩ := fe_set_int_F chk 1 (by decide) (by decide)
  simp only [show ((1 : Int) = 0) = False by decide, ite_false] at m6
  have fone : toF one = 1 := by rw [f6]; simp
  have ha' : GejOK ⟨ax, ay, one, a.infinity⟩ := gejOK_mk v4 v5 v6 (by omega) (by omega) (by omega) ha.inf
  have hr : GeOK ⟨ax, ay, a.infinity⟩ := geOK_mk v4 v5 (by omega) (by omega) ha.inf
  simp only [ge_set_gej]
  rw [gej_verify_ok chk _ ha, obind, e1, obind, e2, obind, e3, obind, e4, obind, e5, obind, e6, obind,
    gej_verify_ok chk _ ha', obind, ge_verify_ok chk _ hr, obind]
  by_cases ai : a.infinity = 0
  · obtain ⟨zz, o⟩ := hon ai
    have fz := f1 zz
    have k := affine_rep b _ _ _ zz o
    have fx : toF ax = toF a.x * (toF a.z)⁻¹ ^ 2 := by rw [f4, f2, fz]
    have fy : toF ay = toF a.y * ((toF a.z)⁻¹ * (toF a.z)⁻¹ ^ 2) := by rw [f5, f3, f2, fz]
    refine ⟨_, _, rfl, hr, ha', rfl, rfl, rfl, rfl, fone, fun _ => ?_, fun _ => ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [fx, fy]; exact k.1
    · simp only [fone]; exact one_ne_zero
    · simp only [fx, fy, fone]; exact k.1
    · rw [toPt_fin ai, toPtJ_fin ai]; simp only [fx, fy]; exact k.2
    · rw [toPtJ_fin (a := ⟨ax, ay, one, a.infinity⟩) ai, toPtJ_fin ai]; simp only [fx, fy, fone]; exact k.2
  · refine ⟨_, _, rfl, hr, ha', rfl, rfl, rfl, rfl, fone, fun q => absurd q ai, fun q => absurd q ai, ?_, ?_⟩
    · rw [toPt_inf ai, toPtJ_inf ai]
    · rw [toPtJ_inf (a := ⟨ax, ay, one, a.infinity⟩) ai, toPtJ_inf ai]

theorem ge_set_gej_var_spec (chk : Bool) (b : F) (fuel : ℕ) (hfuel : 12 ≤ fuel) (a : Gej) (ha : GejOK a)
    (hon : JOn b a) (h0 : H0) :
    ∃ r a', ge_set_gej_var chk fuel a = some (r, a') ∧ GeOK r ∧ GejOK a' ∧ r.infinity = a.infinity ∧
      a'.infinity = a.infinity ∧ GeOn b r ∧ JOn b a' ∧ toPt b r = toPtJ b a ∧ toPtJ b a' = toPtJ b a ∧
      (a.infinity = 0 → r.x = a'.x ∧ r.y = a'.y ∧ toF a'.z = 1) := by
  have mx := ha.mx
  have my := ha.my
  simp only [ge_set_gej_var]
  rw [gej_verify_ok chk _ ha, obind, gej_is_infinity_spec chk _ ha, obind]
  by_cases ai : a.infinity = 0
  · rw [bne_inf _ ai]
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨zz, o⟩ := hon ai
    obtain ⟨az, e1, v1, m1, f1⟩ := inv_var_exists chk fuel hfuel a.z ha.z h0
    have z0 := v1.mag.1
    obtain ⟨z2, e2, v2, m2, -, f2⟩ := fe_sqr_F chk az v1 (by omega)
    obtain ⟨z3, e3, v3, m3, -, f3⟩ := fe_mul_F chk az z2 v1 v2 (by omega) (by omega)
    obtain ⟨ax, e4, v4, m4, -, f4⟩ := fe_mul_F chk a.x z2 ha.x v2 (by omega) (by omega)
    obtain ⟨ay, e5, v5, m5, -, f5⟩ := fe_mul_F chk a.y z3 ha.y v3 (by omega) (by omega)
    obtain ⟨one, e6, v6, -, m6, f6, -⟩ := fe_set_int_F chk 1 (by decide) (by decide)
    simp only [show ((1 : Int) = 0) = False by decide, ite_false] at m6
    have fone : toF one = 1 := by rw [f6]; simp
    have ha' : GejOK ⟨ax, ay, one, a.infinity⟩ := gejOK_mk v4 v5 v6 (by omega) (by omega) (by omega) ha.inf
    obtain ⟨exy, hr⟩ := ge_set_xy_spec chk ax ay v4 v5 (by omega) (by omega)
    rw [e1, obind, e2, obind, e3, obind, e4, obind, e5, obind, e6, obind, exy, obind]
    simp only [pure_bind, gej_verify_ok chk _ ha', ge_verify_ok chk _ hr, obind]
    have fz := f1 zz
    have k := affine_rep b _ _ _ zz o
    have fx : toF ax = toF a.x * (toF a.z)⁻¹ ^ 2 := by rw [f4, f2, fz]
    have fy : toF ay = toF a.y * ((toF a.z)⁻¹ * (toF a.z)⁻¹ ^ 2) := by rw [f5, f3, f2, fz]
    refine ⟨_, _, rfl, hr, ha', ai.symm, rfl, fun _ => ?_, fun _ => ⟨?_, ?_⟩, ?_, ?_, fun _ => ⟨rfl, rfl, fone⟩⟩
    · simp only [fx, fy]; exact k.1
    · simp only [fone]; exact one_ne_zero
    · simp only [fx, fy, fone]; exact k.1
    · rw [toPt_fin rfl, toPtJ_fin ai]; simp only [fx, fy]; exact k.2
    · rw [toPtJ_fin (a := ⟨ax, ay, one, a.infinity⟩) ai, toPtJ_fin ai]; simp only [fx, fy, fone]; exact k.2
  · rw [bne_inf' _ ai]
    simp only [ite_true]
    obtain ⟨r, e, hr, ri⟩ := ge_set_infinity_spec chk
    rw [e, obind]
    simp only [pure_bind, gej_verify_ok chk _ ha, ge_verify_ok chk _ hr, obind]
    have ai1 : a.infinity = 1 := by rcases ha.inf with q | q <;> simp_all
    refine ⟨r, a, rfl, hr, ha, by rw [ri, ai1], rfl, fun q => absurd q (by rw [ri]; decide), hon, ?_, rfl,
      fun q => absurd q ai⟩
    rw [toPt_inf (by rw [ri]; decide), toPtJ_inf ai]

end Group
