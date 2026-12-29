import Field.Small
import Field.Euler

namespace Field

open Modinv

def Pw (A e : Nat) (x : Fe) : Prop := Valid x ∧ x.magnitude ≤ 8 ∧ val x.n % P = A ^ e % P

theorem pw_congr {A e e' : Nat} {x : Fe} (h : e = e') (hx : Pw A e x) : Pw A e' x := h ▸ hx

theorem sqr_step (chk : Bool) (A e : Nat) (x : Fe) (hx : Pw A e x) :
    ∃ y, fe_sqr chk x = some y ∧ Pw A (e * 2) y ∧ y.magnitude = 1 ∧ y.normalized = 0 := by
  obtain ⟨hv, hm, he⟩ := hx
  obtain ⟨y, hy, yv, ym, yn, yval⟩ := fe_sqr_spec chk x hv hm
  refine ⟨y, hy, ⟨yv, by omega, ?_⟩, ym, yn⟩
  rw [yval, Nat.mul_mod, he, ← Nat.mul_mod, ← Nat.pow_add, show e + e = e * 2 by omega]

theorem mul_step (chk : Bool) (A e1 e2 : Nat) (x y : Fe) (hx : Pw A e1 x) (hy : Pw A e2 y) :
    ∃ z, fe_mul chk x y = some z ∧ Pw A (e1 + e2) z := by
  obtain ⟨xv, xm, xe⟩ := hx
  obtain ⟨yv, ym, ye⟩ := hy
  obtain ⟨z, hz, zv, zm, -, zval⟩ := fe_mul_spec chk x y xv yv xm ym
  refine ⟨z, hz, zv, by omega, ?_⟩
  rw [zval, Nat.mul_mod, xe, ye, ← Nat.mul_mod, ← Nat.pow_add]

theorem sqrn_step (chk : Bool) (A : Nat) : ∀ n e x, Pw A e x → ∃ y, sqrn chk n x = some y ∧ Pw A (e * 2 ^ n) y
  | 0, e, x, hx => ⟨x, rfl, by rw [Nat.pow_zero, Nat.mul_one]; exact hx⟩
  | n + 1, e, x, hx => by
    obtain ⟨y, hy, py, -⟩ := sqr_step chk A e x hx
    obtain ⟨z, hz, pz⟩ := sqrn_step chk A n _ y py
    refine ⟨z, ?_, ?_⟩
    · simp only [sqrn]; rw [hy, obind, hz]
    · rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, ← Nat.mul_assoc]; exact pz

theorem sqrt_math (A : Nat) :
    ((A ^ (QE * 2) % P = A % P) ↔ IsSq A) ∧ (¬ (A ^ (QE * 2) % P = A % P) → (A ^ (QE * 2) + A) % P = 0) :=
  let h := sqrt_math_g P HE (QE * 2) P_gt P_odd HE_two QE_two (by omega) fermat sq_eq_one_P A
  ⟨h.1, h.2.1⟩

theorem issq_mod (a b : Nat) (h : a % P = b % P) : IsSq a ↔ IsSq b := by
  simp only [IsSq, h]

theorem fe_sqrt_spec (chk : Bool) (a : Fe) (ha : Valid a) (hm : a.magnitude ≤ 8) :
    ∃ r ret, fe_sqrt chk a = some (r, ret) ∧ Valid r ∧ r.magnitude = 1 ∧ r.normalized = 0 ∧
      (ret = true ↔ IsSq (val a.n)) ∧
      (ret = true → val r.n * val r.n % P = val a.n % P) ∧
      (ret = false → (val r.n * val r.n + val a.n) % P = 0) ∧
      ∃ s, val r.n % P = s * s % P := by
  generalize hA : val a.n = A
  have p1 : Pw A 1 a := ⟨ha, hm, by rw [Nat.pow_one, hA]⟩
  obtain ⟨x2a, h1, q1, -⟩ := sqr_step chk A 1 a p1
  obtain ⟨x2, h2, q2⟩ := mul_step chk A _ _ x2a a q1 p1
  obtain ⟨x3a, h3, q3, -⟩ := sqr_step chk A _ x2 q2
  obtain ⟨x3, h4, q4⟩ := mul_step chk A _ _ x3a a q3 p1
  obtain ⟨x6a, h5, q5⟩ := sqrn_step chk A 3 _ x3 q4
  obtain ⟨x6, h6, q6⟩ := mul_step chk A _ _ x6a x3 q5 q4
  obtain ⟨x9a, h7, q7⟩ := sqrn_step chk A 3 _ x6 q6
  obtain ⟨x9, h8, q8⟩ := mul_step chk A _ _ x9a x3 q7 q4
  obtain ⟨x11a, h9, q9⟩ := sqrn_step chk A 2 _ x9 q8
  obtain ⟨x11, h10, q10⟩ := mul_step chk A _ _ x11a x2 q9 q2
  obtain ⟨x22a, h11, q11⟩ := sqrn_step chk A 11 _ x11 q10
  obtain ⟨x22, h12, q12⟩ := mul_step chk A _ _ x22a x11 q11 q10
  obtain ⟨x44a, h13, q13⟩ := sqrn_step chk A 22 _ x22 q12
  obtain ⟨x44, h14, q14⟩ := mul_step chk A _ _ x44a x22 q13 q12
  obtain ⟨x88a, h15, q15⟩ := sqrn_step chk A 44 _ x44 q14
  obtain ⟨x88, h16, q16⟩ := mul_step chk A _ _ x88a x44 q15 q14
  obtain ⟨x176a, h17, q17⟩ := sqrn_step chk A 88 _ x88 q16
  obtain ⟨x176, h18, q18⟩ := mul_step chk A _ _ x176a x88 q17 q16
  obtain ⟨x220a, h19, q19⟩ := sqrn_step chk A 44 _ x176 q18
  obtain ⟨x220, h20, q20⟩ := mul_step chk A _ _ x220a x44 q19 q14
  obtain ⟨x223a, h21, q21⟩ := sqrn_step chk A 3 _ x220 q20
  obtain ⟨x223, h22, q22⟩ := mul_step chk A _ _ x223a x3 q21 q4
  obtain ⟨t1a, h23, q23⟩ := sqrn_step chk A 23 _ x223 q22
  obtain ⟨t1b, h24, q24⟩ := mul_step chk A _ _ t1a x22 q23 q12
  obtain ⟨t1c, h25, q25⟩ := sqrn_step chk A 6 _ t1b q24
  obtain ⟨t1d, h26, q26⟩ := mul_step chk A _ _ t1c x2 q25 q2
  obtain ⟨t1e, h27, q27, -⟩ := sqr_step chk A _ t1d q26
  obtain ⟨r, h28, q28, rm, rn⟩ := sqr_step chk A _ t1e q27
  have qr : Pw A QE r := pw_congr (by rw [QE, P_eq]) q28
  obtain ⟨t, h29, qt, tm, -⟩ := sqr_step chk A _ r qr
  obtain ⟨rv, -, re⟩ := qr
  obtain ⟨tv, -, te⟩ := qt
  have heq := fe_equal_spec chk t a tv ha (by omega) (by omega)
  rw [hA, te] at heq
  obtain ⟨hsq, hng⟩ := sqrt_math A
  have rsq : val r.n * val r.n % P = A ^ (QE * 2) % P := by
    rw [Nat.mul_mod, re, ← Nat.mul_mod, ← Nat.pow_add, show QE + QE = QE * 2 by omega]
  refine ⟨r, decide (A ^ (QE * 2) % P = A % P), ?_, rv, rm, rn, ?_, ?_, ?_, ?_⟩
  · simp only [fe_sqrt]
    rw [fe_verify_ok chk a ha, obind, vm_ok chk a 8 (by decide) (by decide) hm, obind, h1, obind, h2, obind, h3, obind,
      h4, obind, h5, obind, h6, obind, h7, obind, h8, obind, h9, obind, h10, obind, h11, obind, h12, obind, h13, obind,
      h14, obind, h15, obind, h16, obind, h17, obind, h18, obind, h19, obind, h20, obind, h21, obind, h22, obind, h23,
      obind, h24, obind, h25, obind, h26, obind, h27, obind, h28, obind, h29, obind, heq, obind]
    cases chk
    · rfl
    · by_cases hc : A ^ (QE * 2) % P = A % P
      · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
        rfl
      · obtain ⟨n, hn, nv, nm, -, nval⟩ := fe_negate_spec true t 1 tv (by decide) (by decide) (by omega)
        obtain ⟨u, hu, uv, um, -, uval⟩ := fe_normalize_var_spec true n nv
        have hb := fe_equal_spec true u a uv ha (by omega) (by omega)
        have hz := hng hc
        have hu1 : val u.n % P = A % P := by
          rw [uval]
          simp only [show (1 : Int).toNat = 1 from rfl] at nval
          rw [hA] at hb
          simp only [P] at *
          omega
        rw [hA, hu1] at hb
        simp only [hc, decide_false, Bool.not_false, ite_true]
        rw [hn, obind, hu, obind, hb, obind, vbind _ (by simp)]
        rfl
  · rw [decide_eq_true_iff]; exact hsq
  · intro h; rw [rsq]; exact of_decide_eq_true h
  · intro h
    rw [Nat.add_mod, rsq, ← Nat.add_mod]
    exact hng (of_decide_eq_false h)
  · refine ⟨A ^ (QE / 2), ?_⟩
    rw [re, ← Nat.pow_add, show QE / 2 + QE / 2 = QE by have := QE_even; omega]

theorem fe_is_square_var_verify (x : Fe) (hx : Valid x) (b : Bool) (h : fe_is_square_var true x = some b) :
    b = true ↔ IsSq (val x.n) := by
  simp only [fe_is_square_var, ite_true] at h
  rw [fe_verify_ok true x hx, obind] at h
  obtain ⟨t, ht, tv, tm, -, tval⟩ := fe_normalize_weak_spec true x hx
  obtain ⟨r, ret, hr, -, -, -, hret, -⟩ := fe_sqrt_spec true t tv (by omega)
  cases hi : impl_is_square_var true x with
  | none => rw [hi] at h; exact absurd h (by simp)
  | some v =>
    rw [hi, obind, ht, obind, hr, obind] at h
    by_cases hv : (v == ret) = true
    · rw [vbind _ hv] at h
      have e1 : v = b := by simpa using h
      have e2 : v = ret := by simpa using hv
      rw [← e1, e2, ← issq_mod _ _ tval]
      exact hret
    · simp [vcheck, hv] at h

theorem impl_is_square_var_spec (chk : Bool) (x : Fe) (hx : Valid x) :
    ∃ t sq, Valid t ∧ t.normalized = 1 ∧ val t.n = val x.n % P ∧ (sq = true ↔ IsSq (val x.n)) ∧
      impl_is_square_var chk x = if val x.n % P = 0 then some true else
        (jacobi64_maybe_var chk (to_signed62 t.n) const_modinfo_fe).bind
          (fun j => if j = 0 then some sq else some (decide (j ≥ 0))) := by
  obtain ⟨t, ht, tv, tm, tn, tval⟩ := fe_normalize_var_spec chk x hx
  obtain ⟨r, ret, hr, -, -, -, hret, -⟩ := fe_sqrt_spec chk t tv (by omega)
  have e : val t.n % P = val x.n % P := by rw [tval, Nat.mod_mod]
  refine ⟨t, ret, tv, tn, tval, by rw [hret]; exact issq_mod _ _ e, ?_⟩
  simp only [impl_is_square_var]
  rw [ht, obind, fe_is_zero_spec chk t tv tn, obind, e]
  by_cases hz : val x.n % P = 0
  · simp [hz]
  · simp only [hz, decide_false, Bool.false_eq_true, ite_false]
    cases hj : jacobi64_maybe_var chk (to_signed62 t.n) const_modinfo_fe with
    | none => rfl
    | some j =>
      simp only [Option.bind_some]
      by_cases j0 : j = 0
      · subst j0
        simp only [ite_true]
        rw [obind, hr]
        rfl
      · simp [j0]

end Field
