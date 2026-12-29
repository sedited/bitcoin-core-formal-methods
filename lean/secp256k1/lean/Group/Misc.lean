import Group.Basic

namespace Group

open Field Spec Modinv

theorem gej_eq_x_var_spec (chk : Bool) (x : Fe) (a : Gej) (hx : Valid x) (mx : x.magnitude ≤ 8) (ha : GejOK a)
    (ai : a.infinity = 0) : gej_eq_x_var chk x a = some (decide (toF x * toF a.z ^ 2 = toF a.x)) := by
  have amx := ha.mx
  have amz := ha.mz
  have x0 := hx.mag.1
  obtain ⟨r1, e1, v1, m1, -, f1⟩ := fe_sqr_F chk a.z ha.z (by omega)
  obtain ⟨r2, e2, v2, m2, -, f2⟩ := fe_mul_F chk r1 x v1 hx (by omega) (by omega)
  simp only [gej_eq_x_var]
  rw [fe_verify_ok chk _ hx, obind, gej_verify_ok chk _ ha, obind, vbind _ (by simp [ai]), e1, obind, e2, obind,
    fe_equal_F chk r2 a.x v2 ha.x (by omega) (by omega), f2, f1, mul_comm]

theorem gej_eq_x_var_point (chk : Bool) (b : F) (x : Fe) (a : Gej) (hx : Valid x) (mx : x.magnitude ≤ 8)
    (ha : GejOK a) (ai : a.infinity = 0) (hon : JOn b a) (hb : b ≠ 0) :
    gej_eq_x_var chk x a = some (decide (xOf (toPtJ b a) = some (toF x))) := by
  rw [gej_eq_x_var_spec chk x a hx mx ha ai]
  obtain ⟨z0, o⟩ := hon ai
  rw [toPtJ_fin ai, ptJ_some hb z0 o]
  simp only [xOf, Option.some.injEq]
  congr 1
  apply propext
  constructor
  · intro h; rw [← h]; field_simp
  · intro h; rw [← h]; field_simp

theorem ge_is_valid_var_spec (chk : Bool) (a : Ge) (ha : GeOK a) :
    ge_is_valid_var chk a = some (decide (a.infinity = 0 ∧ toF a.y ^ 2 = toF a.x ^ 3 + 7)) := by
  have amx := ha.mx
  have amy := ha.my
  have x0 := ha.x.mag.1
  have y0 := ha.y.mag.1
  simp only [ge_is_valid_var]
  rw [ge_verify_ok chk _ ha, obind]
  by_cases ai : a.infinity = 0
  · obtain ⟨y2, e1, v1, m1, -, f1⟩ := fe_sqr_F chk a.y ha.y (by omega)
    obtain ⟨x2, e2, v2, m2, -, f2⟩ := fe_sqr_F chk a.x ha.x (by omega)
    obtain ⟨x3, e3, v3, m3, -, f3⟩ := fe_mul_F chk x2 a.x v2 ha.x (by omega) (by omega)
    obtain ⟨x4, e4, v4, m4, -, f4⟩ := fe_add_int_F chk x3 B v3 (by omega) (by decide) (by decide)
    simp only [ai, bne_self_eq_false, Bool.false_eq_true, ite_false]
    rw [e1, obind, e2, obind, e3, obind, e4, obind, fe_equal_F chk y2 x4 v1 v4 (by omega) (by omega), f1, f4, f3, f2]
    simp only [Option.some.injEq, true_and, B]
    constructor
  · have : (a.infinity != 0) = true := by simp [ai]
    simp only [this, ite_true, ai, false_and, decide_false]
    rfl

end Group
