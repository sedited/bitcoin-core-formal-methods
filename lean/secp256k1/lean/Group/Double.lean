import Group.Basic

namespace Group

open Field Spec Modinv

def NoY (b : F) : Prop := ∀ X Y Z : F, Z ≠ 0 → OnJ b X Y Z → Y ≠ 0

theorem noY_7 (C : F) (hC : C ≠ 0) : NoY (7 * C ^ 6) := fun X Y Z hZ h => y_ne_zero C X Y Z hC hZ h

theorem bne_inf (i : Int) (h : i = 0) : (i != 0) = false := by subst h; rfl

theorem bne_inf' (i : Int) (h : i ≠ 0) : (i != 0) = true := by simp [h]

theorem double_impl_spec (chk : Bool) (a : Gej) (h : GejOK a) :
    ∃ r, gej_double_impl chk a = some r ∧ GejOK r ∧ r.infinity = a.infinity ∧
      toF r.x = (3 * toF a.x ^ 2 / 2) ^ 2 + 2 * -(toF a.x * toF a.y ^ 2) ∧
      toF r.y = -((3 * toF a.x ^ 2 / 2) * (toF r.x + -(toF a.x * toF a.y ^ 2)) + (toF a.y ^ 2) ^ 2) ∧
      toF r.z = toF a.y * toF a.z := by
  have mx := h.mx
  have my := h.my
  have mz := h.mz
  have x0 := h.x.mag.1
  have y0 := h.y.mag.1
  have z0 := h.z.mag.1
  obtain ⟨rz, e1, v1, m1, -, f1⟩ := fe_mul_F chk a.z a.y h.z h.y (by omega) (by omega)
  obtain ⟨s, e2, v2, m2, -, f2⟩ := fe_sqr_F chk a.y h.y (by omega)
  obtain ⟨l, e3, v3, m3, -, f3⟩ := fe_sqr_F chk a.x h.x (by omega)
  obtain ⟨l2, e4, v4, m4, -, f4⟩ := fe_mul_int_F chk l 3 v3 (by decide) (by decide) (by omega)
  obtain ⟨l3, e5, v5, m5, -, f5⟩ := fe_half_F chk l2 v4 (by omega)
  obtain ⟨t, e6, v6, m6, -, f6⟩ := fe_negate_F chk s 1 v2 (by decide) (by decide) (by omega)
  obtain ⟨t2, e7, v7, m7, -, f7⟩ := fe_mul_F chk t a.x v6 h.x (by omega) (by omega)
  obtain ⟨rx, e8, v8, m8, -, f8⟩ := fe_sqr_F chk l3 v5 (by omega)
  obtain ⟨rx2, e9, v9, m9, -, f9⟩ := fe_add_F chk rx t2 v8 v7 (by omega)
  obtain ⟨rx3, e10, v10, m10, -, f10⟩ := fe_add_F chk rx2 t2 v9 v7 (by omega)
  obtain ⟨s2, e11, v11, m11, -, f11⟩ := fe_sqr_F chk s v2 (by omega)
  obtain ⟨t3, e12, v12, m12, -, f12⟩ := fe_add_F chk t2 rx3 v7 v10 (by omega)
  obtain ⟨ry, e13, v13, m13, -, f13⟩ := fe_mul_F chk t3 l3 v12 v5 (by omega) (by omega)
  obtain ⟨ry2, e14, v14, m14, -, f14⟩ := fe_add_F chk ry s2 v13 v11 (by omega)
  obtain ⟨ry3, e15, v15, m15, -, f15⟩ := fe_negate_F chk ry2 2 v14 (by decide) (by decide) (by omega)
  simp only [gej_double_impl]
  rw [e1, obind, e2, obind, e3, obind, e4, obind, e5, obind, e6, obind, e7, obind, e8, obind, e9, obind, e10, obind,
    e11, obind, e12, obind, e13, obind, e14, obind, e15, obind]
  refine ⟨_, rfl, gejOK_mk v10 v15 v1 (by omega) (by omega) (by omega) h.inf, rfl, ?_, ?_, ?_⟩
  · rw [f10, f9, f8, f7, f6, f5, f4, f3, f2]; push_cast; ring
  · rw [f15, f14, f13, f12, f11, f7, f6, f5, f4, f3, f2]; push_cast; ring
  · rw [f1]; ring

theorem gej_double_spec (chk : Bool) (b : F) (hb : b ≠ 0) (hY : NoY b) (a : Gej) (h : GejOK a) (hon : JOn b a) :
    ∃ r, gej_double chk a = some r ∧ GejOK r ∧ r.infinity = a.infinity ∧ JOn b r ∧
      toPtJ b r = toPtJ b a + toPtJ b a ∧ toF r.z = toF a.y * toF a.z := by
  obtain ⟨r, e, hr, ri, fx, fy, fz⟩ := double_impl_spec chk a h
  simp only [gej_double]
  rw [gej_verify_ok chk _ h, obind, e, obind, gej_verify_ok chk _ hr, obind]
  refine ⟨r, rfl, hr, ri, ?_, ?_, fz⟩
  · by_cases hi : a.infinity = 0
    · obtain ⟨z0, o⟩ := hon hi
      have y0 := hY _ _ _ z0 o
      have k := ptJ_dbl_eq b _ _ _ _ _ _ hb z0 y0 o fx fy fz
      intro _
      exact ⟨by rw [fz]; exact mul_ne_zero y0 z0, k.1⟩
    · intro hr0; exact absurd (ri ▸ hr0) hi
  · by_cases hi : a.infinity = 0
    · obtain ⟨z0, o⟩ := hon hi
      have y0 := hY _ _ _ z0 o
      have k := ptJ_dbl_eq b _ _ _ _ _ _ hb z0 y0 o fx fy fz
      rw [toPtJ_fin (ri ▸ hi), toPtJ_fin hi, k.2]
    · rw [toPtJ_inf (by rw [ri]; exact hi), toPtJ_inf hi, add_zero]

theorem gej_double_var_spec (chk : Bool) (b : F) (hb : b ≠ 0) (hY : NoY b) (a : Gej) (h : GejOK a) (hon : JOn b a)
    (rzr : Option Fe) :
    ∃ r rz, gej_double_var chk a rzr = some (r, rz) ∧ GejOK r ∧ r.infinity = a.infinity ∧ JOn b r ∧
      toPtJ b r = toPtJ b a + toPtJ b a ∧ rz.isSome = rzr.isSome ∧
      ∀ z, rz = some z → Valid z ∧ (a.infinity = 0 → toF r.z = toF a.z * toF z) ∧ (a.infinity ≠ 0 → toF z = 1) := by
  simp only [gej_double_var]
  rw [gej_verify_ok chk _ h, obind]
  by_cases hi : a.infinity = 0
  · rw [bne_inf _ hi]
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨y1, ey, vy, -, -, fy⟩ := fe_normalize_weak_F chk a.y h.y
    obtain ⟨r, e, hr, ri, hro, hp, fz⟩ := gej_double_spec chk b hb hY a h hon
    cases rzr with
    | none =>
      simp only [e, obind, pure_bind, gej_verify_ok chk _ hr, rzr_verify]
      refine ⟨r, none, rfl, hr, ri, hro, hp, rfl, fun z hz => by simp at hz⟩
    | some z0 =>
      simp only [ey, e, obind, pure_bind, gej_verify_ok chk _ hr, rzr_verify, fe_verify_ok chk _ vy]
      refine ⟨r, some y1, rfl, hr, ri, hro, hp, rfl, fun z hz => ?_⟩
      simp only [Option.some.injEq] at hz
      subst hz
      exact ⟨vy, fun _ => by rw [fz, fy, mul_comm], fun q => absurd hi q⟩
  · rw [bne_inf' _ hi]
    simp only [ite_true]
    obtain ⟨r, e, hr, ri, -⟩ := gej_set_infinity_spec chk
    obtain ⟨o, eo, vo, -, -, fo, -⟩ := fe_set_int_F chk 1 (by decide) (by decide)
    have hro : JOn b r := fun q => absurd q (by rw [ri]; decide)
    have hp : toPtJ b r = toPtJ b a + toPtJ b a := by
      rw [toPtJ_inf (by rw [ri]; decide), toPtJ_inf hi, add_zero]
    cases rzr with
    | none =>
      simp only [rzr_set_int, e, obind, pure_bind, gej_verify_ok chk _ hr, rzr_verify]
      exact ⟨r, none, rfl, hr, by rw [ri]; rcases h.inf with q | q <;> simp_all, hro, hp, rfl, fun z hz => by simp at hz⟩
    | some z0 =>
      simp only [rzr_set_int, e, eo, obind, pure_bind, gej_verify_ok chk _ hr, rzr_verify, fe_verify_ok chk _ vo]
      refine ⟨r, some o, rfl, hr, by rw [ri]; rcases h.inf with q | q <;> simp_all, hro, hp, rfl, fun z hz => ?_⟩
      simp only [Option.some.injEq] at hz
      subst hz
      exact ⟨vo, fun q => absurd q hi, fun _ => by rw [fo]; simp⟩

end Group
