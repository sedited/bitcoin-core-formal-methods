import Group.Basic
import Spec.Std
import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace Group

open Field Spec Modinv

theorem p_odd : p % 2 = 1 := by decide

theorem neg_val_parity (y : F) (hy : y ≠ 0) : (-y).val % 2 ≠ y.val % 2 := by
  rw [ZMod.neg_val, ite_eq_right hy]
  have h1 := ZMod.val_lt y
  have h2 : y.val ≠ 0 := fun e => hy ((ZMod.val_eq_zero y).mp e)
  have h3 := p_odd
  omega

theorem c_ne_zero (x : F) : x ^ 3 + 7 ≠ 0 := by
  intro h
  exact no_cube_neg7 x (by linear_combination h)

theorem sqrt_pow (c : F) (hc : c ≠ 0) (hs : IsSquare c) : (c ^ ((p + 1) / 4)) ^ 2 = c := by
  have e := (ZMod.euler_criterion p hc).mp hs
  rw [← pow_mul, show (p + 1) / 4 * 2 = p / 2 + 1 by decide, pow_succ, e, one_mul]

theorem ptJ_one (b X Y : F) (hb : b ≠ 0) (h : Y ^ 2 = X ^ 3 + b) :
    ptJ b X Y 1 = .some X Y (nonsingular_of b X Y hb h) := by
  have := ptJ_some' (b := b) (x := X) (y := Y) (Z := 1) hb one_ne_zero h
  simp only [one_pow, mul_one] at this
  exact this

theorem ge_set_xo_var_spec (chk : Bool) (x : Fe) (odd : Int) (hx : Valid x) (mx : x.magnitude ≤ 4)
    (hodd : odd = 0 ∨ odd = 1) :
    ∃ r ret, ge_set_xo_var chk x odd = some (r, ret) ∧ GeOK r ∧ r.infinity = 0 ∧ r.x = x ∧ (ret = 0 ∨ ret = 1) ∧
      (ret = 1 ↔ IsSquare (toF x ^ 3 + 7)) ∧ (ret = 1 → toF r.y ^ 2 = toF x ^ 3 + 7) ∧
      (toF r.y).val % 2 = odd.toNat ∧ toF r.y ≠ 0 := by
  have x0 := hx.mag.1
  obtain ⟨x2, e1, v1, m1, -, f1⟩ := fe_sqr_F chk x hx (by omega)
  obtain ⟨x3, e2, v2, m2, -, f2⟩ := fe_mul_F chk x x2 hx v1 (by omega) (by omega)
  obtain ⟨x4, e3, v3, m3, -, f3⟩ := fe_add_int_F chk x3 B v2 (by omega) (by decide) (by decide)
  have fc : toF x4 = toF x ^ 3 + 7 := by rw [f3, f2, f1]; simp [B]; ring
  obtain ⟨ry, ret, e4, v4, m4, -, hsq, hroot⟩ := fe_sqrt_F chk x4 v3 (by omega)
  have hsq0 := (fe_sqrt_spec chk x4 v3 (by omega))
  obtain ⟨ry', ret', e4', -, -, -, -, -, hneg, -⟩ := hsq0
  rw [e4] at e4'
  simp only [Option.some.injEq, Prod.mk.injEq] at e4'
  obtain ⟨rfl, rfl⟩ := e4'
  obtain ⟨ry2, e5, v5, m5, n5, f5, -⟩ := fe_normalize_var_F chk ry v4
  obtain ⟨o, e6, ho⟩ := fe_is_odd_F chk ry2 v5 n5
  have ry0 : toF ry ≠ 0 := by
    intro hz
    by_cases hr : ret = true
    · have := hroot hr
      rw [hz, fc] at this
      exact c_ne_zero _ (by rw [← this]; ring)
    · have hn := hneg (by simpa using hr)
      have : (toF ry) ^ 2 + toF x4 = 0 := by
        unfold toF
        rw [sq, ← Nat.cast_mul, ← Nat.cast_add, natF_zero]
        exact hn
      rw [hz, fc] at this
      exact c_ne_zero _ (by rw [← this]; ring)
  simp only [ge_set_xo_var]
  rw [fe_verify_ok chk _ hx, obind, e1, obind, e2, obind, e3, obind, e4, obind]
  simp only
  rw [e5, obind, e6, obind]
  have hparity : ∃ ry3, (if (o.toNat : Int) != odd then fe_negate_unchecked chk ry2 1 else pure ry2) = some ry3 ∧
      Valid ry3 ∧ ry3.magnitude ≤ 2 ∧ (toF ry3 = toF ry2 ∨ toF ry3 = -toF ry2) ∧ (toF ry3).val % 2 = odd.toNat := by
    have hy2 : toF ry2 ≠ 0 := by rw [f5]; exact ry0
    have hb : o.toNat = (toF ry2).val % 2 := ho
    by_cases hc : ((o.toNat : Int) != odd) = true
    · rw [ite_eq_left hc]
      obtain ⟨ng, en, vn, mn, -, fn⟩ := fe_negate_F chk ry2 1 v5 (by decide) (by decide) (by omega)
      refine ⟨ng, en, vn, by omega, Or.inr fn, ?_⟩
      rw [fn]
      have := neg_val_parity _ hy2
      have hne : (o.toNat : Int) ≠ odd := by simpa using hc
      rcases hodd with rfl | rfl <;> simp at hne ⊢ <;> omega
    · rw [ite_eq_right hc]
      refine ⟨ry2, rfl, v5, by omega, Or.inl rfl, ?_⟩
      have heq : (o.toNat : Int) = odd := by simpa using hc
      rcases hodd with rfl | rfl <;> simp at heq ⊢ <;> omega
  obtain ⟨ry3, e7, v7, m7, hor, hpar⟩ := hparity
  rw [ite_bind_eq, e7, obind]
  have hr : GeOK ⟨x, ry3, 0⟩ := geOK_mk hx v7 mx (by omega) (Or.inl rfl)
  rw [ge_verify_ok chk _ hr, obind]
  have r3 : toF ry3 ^ 2 = toF ry ^ 2 := by rcases hor with h | h <;> rw [h, f5]; ring
  refine ⟨_, _, rfl, hr, rfl, rfl, by cases ret <;> simp, ?_, ?_, hpar, ?_⟩
  · rw [← fc]
    cases ret
    · simp only [Bool.false_eq_true, ite_false]
      constructor
      · intro h; exact absurd h (by decide)
      · intro h; exact absurd (hsq.mpr h) (by decide)
    · simp only [ite_true]
      exact ⟨fun _ => hsq.mp rfl, fun _ => trivial⟩
  · intro h
    have : ret = true := by cases ret <;> simp_all
    simp only at r3 ⊢
    rw [r3, hroot this, fc]
  · rcases hor with h | h <;> rw [h, f5]
    · exact ry0
    · exact neg_ne_zero.mpr ry0

theorem ge_set_xo_var_liftXo (chk : Bool) (x : Fe) (odd : Int) (hx : Valid x) (mx : x.magnitude ≤ 4)
    (hodd : odd = 0 ∨ odd = 1) (v : ℕ) (hv : toF x = (v : F)) (hvp : v < p) :
    ∃ r ret, ge_set_xo_var chk x odd = some (r, ret) ∧ GeOK r ∧
      (ret = 1 → liftXo v (decide (odd = 1)) = some (toPt 7 r)) ∧ (ret = 0 → liftXo v (decide (odd = 1)) = none) := by
  obtain ⟨r, ret, e, hr, ri, rx, h01, hsq, hroot, hpar, ry0⟩ := ge_set_xo_var_spec chk x odd hx mx hodd
  refine ⟨r, ret, e, hr, fun h1 => ?_, fun h0 => ?_⟩
  · have hs := hsq.mp h1
    have hy := hroot h1
    have hc0 := c_ne_zero (toF x)
    unfold liftXo
    rw [ite_eq_left hvp]
    simp only
    rw [← hv]
    have hy2 := sqrt_pow _ hc0 hs
    rw [dite_eq_left hy2]
    generalize hod : decide (odd = 1) = od
    have ho : od.toNat = odd.toNat := by rw [← hod]; rcases hodd with rfl | rfl <;> rfl
    have hpar' : (toF r.y).val % 2 = od.toNat := by rw [ho]; exact hpar
    generalize hY : (toF x ^ 3 + 7) ^ ((p + 1) / 4) = Y at hy2
    have Y0 : Y ≠ 0 := by
      intro h; rw [h] at hy2; exact hc0 (by rw [← hy2]; ring)
    have hlt : od.toNat < 2 := by cases od <;> decide
    have key : (if Y.val % 2 = od.toNat then Y else -Y) = toF r.y := by
      have hsq2 : (if Y.val % 2 = od.toNat then Y else -Y) ^ 2 = toF r.y ^ 2 := by
        rw [hy]
        split
        · exact hy2
        · rw [neg_sq]; exact hy2
      have hpar2 : (if Y.val % 2 = od.toNat then Y else -Y).val % 2 = od.toNat := by
        split
        · assumption
        · have := neg_val_parity Y Y0
          omega
      have h3 : ((if Y.val % 2 = od.toNat then Y else -Y) - toF r.y) *
          ((if Y.val % 2 = od.toNat then Y else -Y) + toF r.y) = 0 := by
        linear_combination hsq2
      rcases mul_eq_zero.mp h3 with h | h
      · exact sub_eq_zero.mp h
      · exfalso
        have e2 : (if Y.val % 2 = od.toNat then Y else -Y) = -toF r.y := eq_neg_of_add_eq_zero_left h
        rw [e2] at hpar2
        exact neg_val_parity _ ry0 (by rw [hpar2, hpar'])
    simp only [key, hpar', ite_true]
    rw [toPt_fin ri, rx, ptJ_one 7 _ _ seven_ne hy]
    rfl
  · have hns : ¬ IsSquare (toF x ^ 3 + 7) := by
      intro hs; have := hsq.mpr hs; rw [h0] at this; exact absurd this (by decide)
    unfold liftXo
    rw [ite_eq_left hvp]
    simp only
    rw [← hv]
    rw [dite_eq_right]
    intro hy2
    exact hns ⟨(toF x ^ 3 + 7) ^ ((p + 1) / 4), by rw [sq] at hy2; exact hy2.symm⟩

end Group
