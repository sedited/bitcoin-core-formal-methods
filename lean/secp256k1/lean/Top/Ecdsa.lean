import Top.Norm
import Ecmult.Contract
import Scalar.Reduce512

namespace Top

open Field Spec Group Modinv Scalar Ecmult

def H0n : Prop := ∀ x : ℕ, x < Scalar.N → (vstate (-1) (Scalar.N : Int) (x : Int) 724).g = 0

theorem const_order_valid : Valid const_order_as_fe := by
  refine ⟨⟨by decide, by decide⟩, Or.inr rfl, fun _ => by decide, by simp only [MagOK]; decide,
    fun _ => by simp only [NormOK, Field.val]; decide⟩

theorem const_pmn_valid : Valid const_p_minus_order := by
  refine ⟨⟨by decide, by decide⟩, Or.inr rfl, fun _ => by decide, by simp only [MagOK]; decide,
    fun _ => by simp only [NormOK, Field.val]; decide⟩

theorem const_order_F : toF const_order_as_fe = (n : F) := by
  unfold toF
  congr 1

theorem const_pmn_val : (toF const_p_minus_order).val = p - n := by
  rw [toF_val]
  decide

theorem eq_cast_iff (x : F) (v : ℕ) (hv : v < p) : x = (v : F) ↔ x.val = v := by
  constructor
  · rintro rfl
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv]
  · intro h
    rw [← h, ZMod.natCast_zmod_val]

theorem mod_n_cases (v r : ℕ) (hv : v < p) (hr : r < n) : v % n = r ↔ v = r ∨ v = r + n := by
  have hpn : p < 2 * n := by decide
  constructor
  · intro h
    have e := Nat.div_add_mod v n
    have hq : v / n < 2 := by rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
    interval_cases hh : v / n <;> omega
  · rintro (rfl | rfl)
    · exact Nat.mod_eq_of_lt hr
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]

theorem ecdsaValid_mod (P : Pt 7) (m r s : ℕ) : ecdsaValid P (m % n) r s = ecdsaValid P m r s := by
  simp only [ecdsaValid, Nat.mod_mod]

theorem inv_cast (s sn : ℕ) (h : sn * s % n = 1) : (sn : ZMod n) = (s : ZMod n)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← Nat.cast_mul, ← ZMod.natCast_mod, h, Nat.cast_one]

theorem u_val (a sn s : ℕ) (h : sn * s % n = 1) : (((a : ℕ) : ZMod n) * (s : ZMod n)⁻¹).val = sn * a % n := by
  rw [← inv_cast s sn h, ← Nat.cast_mul, ZMod.val_natCast, Nat.mul_comm]

theorem some_of_fin (pr : Gej) (hi : pr.infinity = 0) (hon : JOn 7 pr) :
    ∃ x y h, toPtJ 7 pr = (.some x y h : Pt 7) := by
  obtain ⟨z0, o⟩ := hon hi
  rw [toPtJ_fin hi, ptJ_some seven_ne z0 o]
  exact ⟨_, _, _, rfl⟩

theorem xcmp (chk : Bool) (pr : Gej) (hpr : GejOK pr) (hi : pr.infinity = 0) (hon : JOn 7 pr)
    (x y : F) (hxy : (Eb 7).toAffine.Nonsingular x y) (hR : toPtJ 7 pr = .some x y hxy) (r : ℕ) (hr : r < n) (rs : Sc) (sv : sval rs = r) :
    (do
      let c ← Scalar.get_b32 chk rs
      let (xr, range) ← fe_set_b32_limit chk feU (at32 c 0)
      vcheck chk range
      let e1 ← gej_eq_x_var chk xr pr
      if e1 then return true
      let cmp ← fe_cmp_var chk xr const_p_minus_order
      if cmp ≥ 0 then return false
      let xr ← fe_add chk xr const_order_as_fe
      gej_eq_x_var chk xr pr) = some (decide (x.val % n = r)) := by
  have hpn : n < p := by decide
  obtain ⟨c, ec, cl, cv⟩ := get_b32_spec chk rs (by rw [sv]; exact hr)
  have hb : b32 (at32 c 0) = r := by
    rw [at32_b32 _ _ (by omega), List.drop_zero, List.take_of_length_le (by omega), cv, sv]
  obtain ⟨xr, ok, e1, hok, hv⟩ := fe_set_b32_limit_F chk feU (at32 c 0)
  have hok' : ok = true := by rw [hok, hb, P_eq_p]; simpa using lt_trans hr hpn
  obtain ⟨vx, mx, nx, fx, gx⟩ := hv hok'
  rw [hb] at fx gx
  rw [ec, obind, e1, obind, hok']
  simp only
  rw [vbind _ rfl, gej_eq_x_var_point chk 7 xr pr vx (by omega) hpr hi hon seven_ne, hR]
  simp only [xOf, Option.some.injEq, fx]
  have xv := ZMod.val_lt x
  by_cases h1 : x = (r : F)
  · have : x.val = r := (eq_cast_iff x r (lt_trans hr hpn)).mp h1
    simp only [h1, decide_true]
    rw [show (r : F).val = r by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_trans hr hpn)], Nat.mod_eq_of_lt hr]
    simp
  · have hx1 : x.val ≠ r := fun h => h1 ((eq_cast_iff x r (lt_trans hr hpn)).mpr h)
    simp only [h1, decide_false]
    rw [fe_cmp_var_F chk xr const_p_minus_order vx const_pmn_valid nx rfl, obind, gx, const_pmn_val]
    by_cases h2 : r < p - n
    · have hc : ¬ ((if r > p - n then (1 : Int) else if r < p - n then -1 else 0) ≥ 0) := by
        rw [ite_eq_right (by omega), ite_eq_left h2]; decide
      rw [ite_eq_right Bool.false_ne_true, obind, ite_eq_right hc]
      obtain ⟨xr2, e3, v3, m3, -, f3⟩ := fe_add_F chk xr const_order_as_fe vx const_order_valid
        (by rw [mx]; decide)
      rw [e3, obind, gej_eq_x_var_point chk 7 xr2 pr v3 (by rw [m3, mx]; decide) hpr hi hon seven_ne, hR]
      simp only [xOf, Option.some.injEq, f3, fx, const_order_F]
      rw [show (r : F) + (n : F) = ((r + n : ℕ) : F) by push_cast; rfl]
      have key : (x = ((r + n : ℕ) : F)) ↔ x.val % n = r := by
        rw [eq_cast_iff x _ (by omega), mod_n_cases _ _ xv hr]
        constructor <;> intro h <;> omega
      simp only [key]
    · have hc : ((if r > p - n then (1 : Int) else if r < p - n then -1 else 0) ≥ 0) := by
        rw [ite_eq_right h2]; split <;> decide
      rw [ite_eq_right Bool.false_ne_true, obind, ite_eq_left hc]
      have key : ¬ x.val % n = r := by rw [mod_n_cases _ _ xv hr]; omega
      simp [key]

theorem ecdsa_sig_verify_spec (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej) (hE : EcmultContract ecm)
    (h0 : H0n) (r s m : Sc) (hr : sval r < n) (hs : sval s < n) (hm : sval m < n) (q : Ge) (hq : GeOK q)
    (_qi : q.infinity = 0) (qon : GeOn 7 q) :
    ecdsa_sig_verify chk ecm r s q m = some (ecdsaValid (toPt 7 q) (sval m) (sval r) (sval s)) := by
  simp only [ecdsa_sig_verify]
  rw [is_zero_ok chk r hr, obind]
  by_cases r0 : sval r = 0
  · simp only [r0, decide_true, ite_true, ecdsaValid, show ¬ (1 ≤ 0) by decide, false_and, ite_false]
    rfl
  simp only [r0, decide_false, Bool.false_eq_true, ite_false]
  rw [is_zero_ok chk s hs, obind]
  by_cases s0 : sval s = 0
  · simp only [s0, decide_true, ite_true, ecdsaValid, show ¬ (1 ≤ 0) by decide, false_and, and_false, ite_false]
    rfl
  simp only [s0, decide_false, Bool.false_eq_true, ite_false]
  obtain ⟨sn, e1, snl, snv⟩ := inverse_var_spec chk fuel (by decide) s hs (h0 _ hs)
  rw [ite_eq_right s0] at snv
  obtain ⟨u1, e2, u1v⟩ := mul_spec chk sn m snl hm
  obtain ⟨u2, e3, u2v⟩ := mul_spec chk sn r snl hr
  obtain ⟨pj, e4, hpj, -, -, -, -, pon, pt⟩ := gej_set_ge_spec chk 7 q hq
  obtain ⟨pr, e5, hpr, pron, prt⟩ := hE chk pj u2 u1 hpj (pon qon) (by rw [u2v]; exact Nat.mod_lt _ (by decide))
    (by rw [u1v]; exact Nat.mod_lt _ (by decide))
  rw [e1, obind, e2, obind, e3, obind, e4, obind, e5, obind, gej_is_infinity_spec chk pr hpr, obind]
  have hR : toPtJ 7 pr = ((((sval m % n : ℕ) : ZMod n) * ((sval s : ℕ) : ZMod n)⁻¹).val) • G +
      ((((sval r : ℕ) : ZMod n) * ((sval s : ℕ) : ZMod n)⁻¹).val) • toPt 7 q := by
    rw [prt, pt, u_val _ _ _ snv, u_val _ _ _ snv, u1v, u2v, N_eq, Nat.mod_eq_of_lt hm, add_comm]
  unfold ecdsaValid
  have hc : 1 ≤ sval r ∧ sval r < n ∧ 1 ≤ sval s ∧ sval s < n := ⟨by omega, hr, by omega, hs⟩
  rw [ite_eq_left hc]
  simp only
  rw [← hR]
  by_cases pi : pr.infinity = 0
  · obtain ⟨x, y, hxy, hx⟩ := some_of_fin pr pi pron
    simp only [pi, bne_self_eq_false, Bool.false_eq_true, ite_false]
    rw [xcmp chk pr hpr pi pron x y hxy hx (sval r) hr r rfl, hx]
  · have : (pr.infinity != 0) = true := by simp [pi]
    simp only [this, ite_true]
    rw [toPtJ_inf pi]
    rfl

theorem ecdsa_verify_spec (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej) (hE : EcmultContract ecm)
    (h0 : H0n) (r s : ℕ) (hr : r < n) (hs : s < n) (msg32 : List UInt8) (hm : msg32.length = 32) (P : Pt 7)
    (hP : P ≠ 0) :
    ecdsa_verify chk ecm (sigBytes r s) msg32 (ptBytes P) = some (ecdsaValidLowS P (beNat msg32) r s) := by
  obtain ⟨m, em, mv⟩ := set_b32_spec chk (at32 msg32 0)
  have hb : b32 (at32 msg32 0) = beNat msg32 := by
    rw [at32_b32 _ _ (by omega), List.drop_zero, List.take_of_length_le (by omega), beNat_eq]
  rw [hb, N_eq] at mv
  obtain ⟨a, b, el, va, vb⟩ := signature_load_spec r s hr hs
  simp only [ecdsa_verify]
  rw [em, obind, el]
  simp only
  rw [is_high_spec chk b (by rw [vb]; exact hs), obind, vb, NH_eq]
  unfold ecdsaValidLowS
  by_cases h : n / 2 < s
  · simp only [h, ite_true, show ((1 : Int32) != 0) = true by decide]
    have : ¬ s ≤ n / 2 := by omega
    simp [this]
  · simp only [h, ite_false, show ((0 : Int32) != 0) = false by decide, Bool.false_eq_true]
    obtain ⟨g, eg, hg, gi, gon, gp, -, -⟩ := pubkey_load_spec chk P hP
    rw [eg, obind, ecdsa_sig_verify_spec chk ecm hE h0 a b m (by rw [va]; exact hr) (by rw [vb]; exact hs)
      (by rw [mv]; exact Nat.mod_lt _ (by decide)) g hg gi gon, gp, va, vb, mv, ecdsaValid_mod]
    have : s ≤ n / 2 := by omega
    simp [this]

end Top
