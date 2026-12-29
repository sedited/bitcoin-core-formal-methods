import MagConst.Impl
import Top.Ecdsa
import Top.Sig
import Group.Xo
import Group.Affine
import Ecmult.Correct

namespace MagConst

open Field Spec Modinv Group Ecmult Scalar Top

noncomputable def recoverSpec (r s m recid : ℕ) : Option (Pt 7) :=
  if r = 0 ∨ s = 0 then none else
  match liftXo (r + if recid / 2 % 2 = 1 then n else 0) (decide (recid % 2 = 1)) with
  | none => none
  | some R =>
    let Q := (((s : ZMod n) * (r : ZMod n)⁻¹).val) • R + ((-((m : ZMod n) * (r : ZMod n)⁻¹)).val) • G
    if Q = 0 then none else some Q

theorem neg_val_eq (a : ZMod n) (x : ℕ) (h : a.val = x) : (-a).val = (n - x) % n := by
  have hx : x < n := by rw [← h]; exact ZMod.val_lt a
  by_cases a0 : a = 0
  · subst a0
    rw [ZMod.val_zero] at h
    subst h
    simp
  · rw [ZMod.neg_val, ite_eq_right a0, h, Nat.mod_eq_of_lt]
    have : x ≠ 0 := by intro e; apply a0; rw [← ZMod.val_eq_zero, h, e]
    omega

theorem recover_tail_spec (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej) (hE : EcmultContract ecm)
    (h0 : H0) (h0n : H0n) (r s m : Sc) (hr : sval r < N) (hs : sval s < N) (hm : sval m < N) (recid : ℕ)
    (_hrec : recid < 4) (r0 : ¬ sval r = 0) (s0 : ¬ sval s = 0) (x : Fe) (v : ℕ) (hx : Valid x)
    (mxx : x.magnitude ≤ 4) (hxv : toF x = (v : F)) (hvp : v < p)
    (hvdef : v = sval r + (if recid / 2 % 2 = 1 then n else 0)) :
    ∃ res, recover_tail chk ecm r s m (recid : Int) x = some res ∧
      res.map (toPt 7) = recoverSpec (sval r) (sval s) (sval m) recid ∧
      ∀ pk, res = some pk → GeOK pk ∧ pk.infinity = 0 ∧ GeOn 7 pk := by
  have hodd : (recid : Int) % 2 = ((recid % 2 : ℕ) : Int) := by push_cast; rfl
  have hodd01 : (recid : Int) % 2 = 0 ∨ (recid : Int) % 2 = 1 := by omega
  have hspec0 : recoverSpec (sval r) (sval s) (sval m) recid =
      match liftXo (sval r + if recid / 2 % 2 = 1 then n else 0) (decide (recid % 2 = 1)) with
      | none => none
      | some R =>
        let Q := (((sval s : ZMod n) * (sval r : ZMod n)⁻¹).val) • R +
          ((-((sval m : ZMod n) * (sval r : ZMod n)⁻¹)).val) • G
        if Q = 0 then none else some Q := by
    simp [recoverSpec, r0, s0]
  simp only [recover_tail]
  obtain ⟨g, ret, eg, hg, gi, gxe, h01, -, hroot, -, -⟩ := ge_set_xo_var_spec chk x ((recid : Int) % 2) hx mxx hodd01
  obtain ⟨g', ret', eg', -, l1, l0⟩ := ge_set_xo_var_liftXo chk x ((recid : Int) % 2) hx mxx hodd01 v hxv hvp
  rw [eg] at eg'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eg')
  have hdec : decide ((recid : Int) % 2 = 1) = decide (recid % 2 = 1) := by
    rw [hodd]; simp only [decide_eq_decide]; omega
  rw [hdec] at l1 l0
  rw [eg, obind]
  rcases h01 with h | h
  · subst h
    refine ⟨none, by simp, ?_, fun pk h => by cases h⟩
    rw [hspec0, ← hvdef, l0 rfl]
    rfl
  have hgon : GeOn 7 g := by
    intro _
    have := hroot h
    unfold OnJ
    rw [one_pow, mul_one, gxe]
    exact this
  simp only [h, show ((1 : Int) == 0) = false from by decide, Bool.false_eq_true, ite_false]
  obtain ⟨xj, exj, hxj, -, -, -, -, xjon, xjpt⟩ := gej_set_ge_spec chk 7 g hg
  obtain ⟨rn, ern, rnl, rnv⟩ := inverse_var_spec chk Top.fuel (by decide) r hr (h0n _ hr)
  rw [ite_eq_right r0] at rnv
  obtain ⟨u1a, eu1a, u1av⟩ := mul_spec chk rn m rnl hm
  have u1al : sval u1a < N := by rw [u1av]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, eu1, u1v⟩ := negate_spec chk u1a u1al
  obtain ⟨u2, eu2, u2v⟩ := mul_spec chk rn s rnl hs
  obtain ⟨qj, eqj, hqj, qjon, qjpt⟩ := hE chk xj u2 u1 hxj (xjon hgon) (by rw [u2v]; exact Nat.mod_lt _ (by decide))
    (by rw [u1v]; exact Nat.mod_lt _ (by decide))
  obtain ⟨pk, qj', epk, hpk, hqj', pki, qj'i, pkon, -, pkpt, -, -⟩ :=
    ge_set_gej_var_spec chk 7 Top.fuel (by decide) qj hqj qjon h0
  rw [exj, obind, ern, obind, eu1a, obind, eu1, obind, eu2, obind, eqj, obind, epk, obind]
  rw [gej_is_infinity_spec chk qj' hqj', obind, qj'i]
  have hQ : toPtJ 7 qj = (((sval s : ZMod n) * (sval r : ZMod n)⁻¹).val) • toPt 7 g +
      ((-((sval m : ZMod n) * (sval r : ZMod n)⁻¹)).val) • G := by
    rw [qjpt, xjpt, u2v, u1v, u1av, u_val _ _ _ rnv, neg_val_eq _ _ (u_val _ _ _ rnv)]
    rfl
  rw [hspec0, ← hvdef, l1 h]
  dsimp only
  by_cases qi : qj.infinity = 0
  · have hne : toPtJ 7 qj ≠ 0 := by
      obtain ⟨z0, o⟩ := qjon qi
      rw [toPtJ_fin qi, ptJ_some seven_ne z0 o]
      exact WeierstrassCurve.Affine.Point.some_ne_zero _
    rw [hQ] at hne
    refine ⟨some pk, by simp [qi], ?_, fun pk' h => ?_⟩
    · rw [ite_eq_right hne]
      simp only [Option.map_some]
      rw [pkpt, hQ]
    · cases h
      exact ⟨hpk, by rw [pki]; exact qi, pkon⟩
  · have hz : toPtJ 7 qj = 0 := toPtJ_inf qi
    rw [hQ] at hz
    refine ⟨none, by simp [qi], ?_, fun pk' h => by cases h⟩
    rw [ite_eq_left hz]
    rfl

theorem ecdsa_sig_recover_spec (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej) (hE : EcmultContract ecm)
    (h0 : H0) (h0n : H0n) (r s m : Sc) (hr : sval r < N) (hs : sval s < N) (hm : sval m < N) (recid : ℕ)
    (hrec : recid < 4) :
    ∃ res, ecdsa_sig_recover chk ecm r s m (recid : Int) = some res ∧
      res.map (toPt 7) = recoverSpec (sval r) (sval s) (sval m) recid ∧
      ∀ pk, res = some pk → GeOK pk ∧ pk.infinity = 0 ∧ GeOn 7 pk := by
  have hpn : n < p := by decide
  have hNn : N = n := rfl
  simp only [ecdsa_sig_recover]
  rw [is_zero_ok chk r hr, obind]
  by_cases r0 : sval r = 0
  · refine ⟨none, by simp [r0], by simp [recoverSpec, r0], fun pk h => by cases h⟩
  simp only [r0, decide_false, Bool.false_eq_true, ite_false]
  rw [is_zero_ok chk s hs, obind]
  by_cases s0 : sval s = 0
  · refine ⟨none, by simp [s0], by simp [recoverSpec, s0], fun pk h => by cases h⟩
  simp only [s0, decide_false, Bool.false_eq_true, ite_false]
  obtain ⟨c, ec, cl, cv⟩ := get_b32_spec chk r hr
  have hb : b32 (at32 c 0) = sval r := by
    rw [at32_b32 _ _ (by omega), List.drop_zero, List.take_of_length_le (by omega), cv]
  obtain ⟨fx, ok, e1, hok, hv⟩ := fe_set_b32_limit_F chk feU (at32 c 0)
  have hok' : ok = true := by rw [hok, hb, P_eq_p]; simpa using lt_trans hr hpn
  obtain ⟨vx, mx, nx, fxv, gx⟩ := hv hok'
  rw [hb] at fxv gx
  rw [ec, obind, e1, obind, hok', vbind _ rfl]
  have hhi : ((recid : Int) % 4 / 2 != 0) = decide (recid / 2 % 2 = 1) := by
    have : recid = 0 ∨ recid = 1 ∨ recid = 2 ∨ recid = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hodd : (recid : Int) % 2 = ((recid % 2 : ℕ) : Int) := by push_cast; rfl
  have hodd01 : (recid : Int) % 2 = 0 ∨ (recid : Int) % 2 = 1 := by omega
  rw [hhi]
  have hspec0 : recoverSpec (sval r) (sval s) (sval m) recid =
      match liftXo (sval r + if recid / 2 % 2 = 1 then n else 0) (decide (recid % 2 = 1)) with
      | none => none
      | some R =>
        let Q := (((sval s : ZMod n) * (sval r : ZMod n)⁻¹).val) • R +
          ((-((sval m : ZMod n) * (sval r : ZMod n)⁻¹)).val) • G
        if Q = 0 then none else some Q := by
    simp [recoverSpec, r0, s0]
  by_cases hhi2 : recid / 2 % 2 = 1
  · simp only [hhi2, decide_true, ite_true]
    rw [fe_cmp_var_F chk fx const_p_minus_order vx const_pmn_valid nx rfl, obind, gx, const_pmn_val]
    by_cases h2 : sval r < p - n
    · have hc : ¬ ((if sval r > p - n then (1 : Int) else if sval r < p - n then -1 else 0) ≥ 0) := by
        rw [ite_eq_right (by omega), ite_eq_left h2]; decide
      rw [ite_eq_right hc]
      obtain ⟨fx2, e3, v3, m3, -, f3⟩ := fe_add_F chk fx const_order_as_fe vx const_order_valid (by rw [mx]; decide)
      rw [e3, obind]
      exact recover_tail_spec chk ecm hE h0 h0n r s m hr hs hm recid hrec r0 s0 fx2 (sval r + n) v3
        (by rw [m3, mx]; decide) (by rw [f3, fxv, const_order_F]; push_cast; rfl) (by omega) (by rw [ite_eq_left hhi2])
    · have hc : ((if sval r > p - n then (1 : Int) else if sval r < p - n then -1 else 0) ≥ 0) := by
        rw [ite_eq_right h2]; split <;> decide
      rw [ite_eq_left hc]
      refine ⟨none, rfl, ?_, fun pk h => by cases h⟩
      rw [hspec0, ite_eq_left hhi2]
      have : liftXo (sval r + n) (decide (recid % 2 = 1)) = none := by
        unfold liftXo; rw [ite_eq_right (by omega)]
      rw [this]
      rfl
  · simp only [hhi2, decide_false, Bool.false_eq_true, ite_false]
    exact recover_tail_spec chk ecm hE h0 h0n r s m hr hs hm recid hrec r0 s0 fx (sval r) vx (by rw [mx]; decide) fxv
      (lt_trans hr hpn) (by rw [ite_eq_right hhi2, Nat.add_zero])


noncomputable def recoverOut (r s m recid : ℕ) : Int × List UInt8 :=
  match recoverSpec r s m recid with
  | some Q => (1, ptBytes Q)
  | none => (0, zeros64)

theorem ecdsa_recover_spec (chk : Bool) (h0 : H0) (h0n : H0n) (r s : Sc) (hr : sval r < N) (hs : sval s < N)
    (recid : ℕ) (hrec : recid < 4) (msg : List UInt8) (hm : msg.length = 32) :
    ecdsa_recover chk Ecmult.ecmult (signature_save r s ++ [UInt8.ofNat recid]) msg =
      some (recoverOut (sval r) (sval s) (beNat msg % n) recid) := by
  have hl : signature_load (signature_save r s ++ [UInt8.ofNat recid]) = (r, s) := by
    simp only [signature_load, signature_save]
    have h1 := scOf_scBytes [] (scBytes s ++ [UInt8.ofNat recid]) r
    have h2 := scOf_scBytes (scBytes r) [UInt8.ofNat recid] s
    simp only [List.nil_append, scBytes_length, List.length_nil] at h1 h2
    rw [← List.append_assoc] at h1
    rw [h1, h2]
  have hg : (signature_save r s ++ [UInt8.ofNat recid]).getD 64 0 = UInt8.ofNat recid := by
    have hlen : (signature_save r s).length = 64 := by simp [signature_save, scBytes_length]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
    rfl
  have hrn : (UInt8.ofNat recid).toNat = recid := by simp; omega
  obtain ⟨mm, em, mv⟩ := set_b32_spec chk (at32 msg 0)
  have hb : b32 (at32 msg 0) = beNat msg := by
    rw [at32_b32 _ _ (by omega), List.drop_zero, List.take_of_length_le (by omega), beNat_eq]
  rw [hb] at em mv
  have hml : sval mm < N := by rw [mv]; exact Nat.mod_lt _ (by decide)
  obtain ⟨res, eres, hres, hok⟩ := ecdsa_sig_recover_spec chk Ecmult.ecmult Ecmult.ecmult_contract h0 h0n r s mm hr hs hml
    recid hrec
  simp only [ecdsa_recover, hl, hg, hrn]
  rw [vbind _ (by simp; omega), em, obind]
  dsimp only
  rw [eres, obind]
  unfold recoverOut
  rw [show beNat msg % n = sval mm from mv.symm, ← hres]
  cases res with
  | none => rfl
  | some pk =>
    obtain ⟨hpk, pki, pkon⟩ := hok pk rfl
    simp only [Option.map_some]
    rw [pubkey_save_spec chk pk hpk pki pkon]
    rfl

theorem recoverable_parse_spec (chk : Bool) (input64 : List UInt8) (hl : input64.length = 64) (recid : ℕ)
    (hrec : recid < 4) :
    ∃ ret sig, recoverable_signature_parse_compact chk input64 (recid : Int) = some (ret, sig) ∧
      ((ret = 1 ∧ ∃ r s : Sc, sval r = beNat (input64.take 32) ∧ sval s = beNat (input64.drop 32) ∧
          sval r < N ∧ sval s < N ∧ sig = signature_save r s ++ [UInt8.ofNat recid]) ∨
        (ret = 0 ∧ (n ≤ beNat (input64.take 32) ∨ n ≤ beNat (input64.drop 32)))) := by
  have hb1 : b32 (at32 input64 0) = beNat (input64.take 32) := by
    rw [at32_b32 _ _ (by omega), beNat_eq, List.drop_zero]
  have hb2 : b32 (at32 input64 32) = beNat (input64.drop 32) := by
    rw [at32_b32 _ _ (by omega), beNat_eq, List.take_of_length_le (by simp; omega)]
  obtain ⟨r, e1, v1⟩ := set_b32_spec chk (at32 input64 0)
  obtain ⟨s, e2, v2⟩ := set_b32_spec chk (at32 input64 32)
  rw [hb1] at e1 v1
  rw [hb2] at e2 v2
  simp only [recoverable_signature_parse_compact]
  rw [ite_eq_right (by simp; omega), e1, obind, e2, obind]
  have hrn : ((recid : Int).toNat) = recid := by simp
  rw [hrn]
  by_cases c1 : beNat (input64.take 32) < N
  · by_cases c2 : beNat (input64.drop 32) < N
    · refine ⟨1, _, by simp [show ¬ N ≤ beNat (input64.take 32) by omega, show ¬ N ≤ beNat (input64.drop 32) by omega],
        Or.inl ⟨rfl, r, s, by rw [v1, Nat.mod_eq_of_lt c1], by rw [v2, Nat.mod_eq_of_lt c2], by rw [v1]; exact Nat.mod_lt _ (by decide),
        by rw [v2]; exact Nat.mod_lt _ (by decide), rfl⟩⟩
    · refine ⟨0, zeros65, by simp [show N ≤ beNat (input64.drop 32) by omega], Or.inr ⟨rfl, Or.inr (by rw [← N_eq]; omega)⟩⟩
  · refine ⟨0, zeros65, by simp [show N ≤ beNat (input64.take 32) by omega], Or.inr ⟨rfl, Or.inl (by rw [← N_eq]; omega)⟩⟩

end MagConst
