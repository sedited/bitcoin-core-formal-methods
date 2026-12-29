import MagConst.Const
import Group.Xo

namespace MagConst

open Field Spec Modinv Group Ecmult Scalar

theorem ite_chk_some {chk : Bool} {x : Option Unit} (h : chk = true → x = some ()) :
    (if chk = true then x else pure ()) = some () := by
  cases chk
  · rfl
  · exact h rfl

theorem xOf_ptJ {b X Y Z : F} (hb : b ≠ 0) (hZ : Z ≠ 0) (h : OnJ b X Y Z) : xOf (ptJ b X Y Z) = some (X / Z ^ 2) := by
  rw [ptJ_some hb hZ h]
  rfl

theorem ecmult_const_xonly_spec (chk : Bool) (h0 : H0c) (n d : Fe) (hn : Valid n) (mn : n.magnitude ≤ 8)
    (hd : Valid d) (md : d.magnitude ≤ 8) (hd0 : toF d ≠ 0) (hx : IsSquare ((toF n / toF d) ^ 3 + 7)) (q : Sc)
    (hq : sval q < N) (hq0 : sval q ≠ 0) :
    ∃ r, ecmult_const_xonly chk n (some d) q true = some (some r) ∧ Valid r ∧ r.magnitude = 1 ∧
      ∃ P : Pt 7, xOf P = some (toF n / toF d) ∧ xOf ((sval q) • P) = some (toF r) := by
  have n0 := hn.mag.1
  have d0 := hd.mag.1
  obtain ⟨g1, e1, v1, m1, -, f1⟩ := fe_sqr_F chk n hn mn
  obtain ⟨g2, e2, v2, m2, -, f2⟩ := fe_mul_F chk g1 n v1 hn (by omega) mn
  obtain ⟨b1, e3, v3, m3, -, f3⟩ := fe_sqr_F chk d hd md
  obtain ⟨b2, e4, v4, m4, -, f4⟩ := fe_mul_int_F chk b1 B v3 (by decide) (by decide) (by rw [m3]; decide)
  have mb2 : b2.magnitude = 7 := by rw [m4, m3]; rfl
  obtain ⟨b3, e5, v5, m5, -, f5⟩ := fe_mul_F chk b2 d v4 hd (by omega) md
  obtain ⟨g, e6, v6, m6, -, f6⟩ := fe_add_F chk g2 b3 v2 v5 (by omega)
  have mg : g.magnitude = 2 := by rw [m6, m2, m5]; decide
  have hvm : verify_magnitude chk g 2 = some () := vmag chk g 2 (by decide) (by decide) (by omega)
  obtain ⟨x, e7, v7, m7, -, f7⟩ := fe_mul_F chk g n v6 hn (by omega) mn
  obtain ⟨y, e8, v8, m8, -, f8⟩ := fe_sqr_F chk g v6 (by omega)
  obtain ⟨e9, hp⟩ := ge_set_xy_spec chk x y v7 v8 (by omega) (by omega)
  set N' := toF n
  set D := toF d with hD
  have hg : toF g = N' ^ 3 + 7 * D ^ 3 := by
    rw [f6, f2, f1, f5, f4, f3]; simp only [B]; push_cast; ring
  obtain ⟨c, hc⟩ := hx
  have hc0 : c ≠ 0 := by
    intro e; rw [e, mul_zero] at hc; exact c_ne_zero _ hc
  set v := D ^ 2 * c with hvdef
  have hv0 : v ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd0) hc0
  have hv2 : v ^ 2 = D * toF g := by
    rw [hg, hvdef]
    have : (N' / D) ^ 3 + 7 = c * c := hc
    rw [div_pow, div_add' _ _ _ (pow_ne_zero 3 hd0), div_eq_iff (pow_ne_zero 3 hd0)] at this
    linear_combination (-D) * this
  have hg0 : toF g ≠ 0 := by
    intro e; rw [e, mul_zero] at hv2; exact hv0 (pow_eq_zero_iff (by norm_num) |>.mp hv2)
  have hon : GeOn (7 * v ^ 6) ⟨x, y, 0⟩ := by
    intro _
    show OnJ (7 * v ^ 6) (toF x) (toF y) 1
    unfold OnJ
    rw [f7, f8, show v ^ 6 = (v ^ 2) ^ 3 by ring, hv2]
    rw [hg]
    ring
  obtain ⟨rj, erj, hrj, hrjon, hrjpt⟩ := ecmult_const_gej_spec chk v hv0 ⟨x, y, 0⟩ hp hon q hq
  have hb7 : (7 : F) * v ^ 6 ≠ 0 := mul_ne_zero seven_ne (pow_ne_zero 6 hv0)
  have hP0 : toPt (7 * v ^ 6) ⟨x, y, 0⟩ ≠ 0 := by
    rw [toPt_fin rfl, ptJ_some hb7 one_ne_zero (hon rfl)]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _
  have hqP : (sval q) • toPt (7 * v ^ 6) ⟨x, y, 0⟩ ≠ 0 :=
    ord7 v hv0 _ hP0 (sval q) (Nat.pos_of_ne_zero hq0) (by rw [n_eq_N]; exact hq)
  have rji : rj.infinity = 0 := toPtJ_ne_inf (by rw [hrjpt]; exact hqP) hrj.inf
  obtain ⟨hz0, hrjo⟩ := hrjon rji
  have mrz := hrj.mz
  obtain ⟨i1, e10, v10, m10, -, f10⟩ := fe_sqr_F chk rj.z hrj.z (by omega)
  obtain ⟨i2, e11, v11, m11, -, f11⟩ := fe_mul_F chk i1 g v10 v6 (by omega) (by omega)
  obtain ⟨i3, e12, v12, m12, -, f12⟩ := fe_mul_F chk i2 d v11 hd (by omega) md
  have hi30 : toF i3 ≠ 0 := by
    rw [f12, f11, f10]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz0) hg0) hd0
  obtain ⟨i4, e13, v13, -, m13, f13⟩ := fe_inv_F chk i3 v12 h0 hi30
  have mi4 : i4.magnitude = 1 := by rw [m13, m12]; rfl
  have mrx := hrj.mx
  obtain ⟨r, e14, v14, m14, -, f14⟩ := fe_mul_F chk rj.x i4 hrj.x v13 (by omega) (by omega)
  refine ⟨r, ?_, v14, m14, ?_⟩
  · simp only [ecmult_const_xonly, xonly_g]
    rw [e1, obind, e2, obind]
    cases chk
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [e3, obind, vbind _ (by decide), e4, obind, e5, obind, e6, obind]
      simp only [pure_bind]
      rw [hvm, obind, e7, obind, e8, obind, e9, obind, erj, obind, e10, obind, e11, obind, e12, obind, e13, obind,
        e14, obind]
      rfl
    · simp only [ite_true]
      rw [fe_normalizes_to_zero_F true d hd, obind, vcheck_ok (by simp; exact hd0), obind, e3, obind, vbind _ (by decide),
        e4, obind, e5, obind, e6, obind]
      simp only [pure_bind]
      rw [hvm, obind, e7, obind, e8, obind, e9, obind, is_zero_ok true q hq, obind, vcheck_ok (by simp [hq0]), obind,
        erj, obind, gej_is_infinity_spec true rj hrj, obind, vcheck_ok (by simp [rji]), obind, e10, obind, e11, obind,
        e12, obind, e13, obind, e14, obind]
      rfl
  · have hpsi : psi 7 v seven_ne hv0 (ptJ 7 (toF x) (toF y) v) = toPt (7 * v ^ 6) ⟨x, y, 0⟩ := by
      rw [psi_ptJ, div_self hv0, toPt_fin rfl]
    refine ⟨ptJ 7 (toF x) (toF y) v, ?_, ?_⟩
    · have ho : OnJ 7 (toF x) (toF y) v := by
        have := hon rfl
        unfold OnJ at this ⊢
        rw [one_pow, mul_one] at this
        linear_combination this
      rw [xOf_ptJ seven_ne hv0 ho, hv2, f7]
      field_simp
    · have hQ : (sval q) • ptJ 7 (toF x) (toF y) v = ptJ 7 (toF rj.x) (toF rj.y) (toF rj.z * v) := by
        apply (psi 7 v seven_ne hv0).injective
        rw [map_nsmul, hpsi, ← hrjpt, toPtJ_fin rji, psi_ptJ, mul_div_cancel_right₀ _ hv0]
      have ho : OnJ 7 (toF rj.x) (toF rj.y) (toF rj.z * v) := by
        unfold OnJ at hrjo ⊢
        linear_combination hrjo
      rw [hQ, xOf_ptJ seven_ne (mul_ne_zero hz0 hv0) ho, f14, f13, f12, f11, f10, mul_pow, hv2, ← hD]
      congr 1
      field_simp

end MagConst
