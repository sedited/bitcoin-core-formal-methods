import MagConst.Frac3
import MagConst.Xonly
import MagConst.Half
import Top.Load
import Top.Parse

namespace MagConst

open Field Spec Modinv Group Scalar Top

theorem at32_beNat_lo (l : List UInt8) (hl : l.length = 64) : b32 (at32 l 0) = beNat (l.take 32) := by
  rw [at32_b32 _ _ (by omega), beNat_eq, List.drop_zero]

theorem at32_beNat_hi (l : List UInt8) (hl : l.length = 64) : b32 (at32 l 32) = beNat (l.drop 32) := by
  rw [at32_b32 _ _ (by omega), beNat_eq, List.take_of_length_le (by simp; omega)]

theorem ellswift_decode_spec (hsq : SqOK) (h0 : H0) (chk : Bool) (ell64 : List UInt8) (hl : ell64.length = 64) :
    ∃ P : Pt 7, xOf P = some (swiftX (beNat (ell64.take 32) : F) (beNat (ell64.drop 32) : F)) ∧
      (yOf P).map (fun y => y.val % 2) = some ((beNat (ell64.drop 32) : F).val % 2) ∧
      ellswift_decode chk ell64 = some (1, ptBytes P) := by
  obtain ⟨u, eu, vu, mu, -, fu⟩ := fe_set_b32_mod_F chk (at32 ell64 0)
  obtain ⟨t0, et0, vt0, mt0, -, ft0⟩ := fe_set_b32_mod_F chk (at32 ell64 32)
  obtain ⟨t, et, vt, mt, nt, ft, -⟩ := fe_normalize_var_F chk t0 vt0
  rw [at32_beNat_lo _ hl] at fu
  rw [at32_beNat_hi _ hl] at ft0
  obtain ⟨xn, xd, ef, vxn, mxn, vxd, mxd, hxd0, hsqx, hval⟩ := xswiftec_frac_var_spec hsq chk u t vu (by omega) vt
    (by omega)
  obtain ⟨xi, exi, vxi, -, mxi, fxi⟩ := fe_inv_var_F chk Top.fuel (by decide) xd vxd h0 hxd0
  have mxi' : xi.magnitude ≤ 1 := by rw [mxi]; split <;> omega
  obtain ⟨x, ex, vx, mx, -, fx⟩ := fe_mul_F chk xn xi vxn vxi (by omega) (by omega)
  have hxv : toF x = toF xn / toF xd := by rw [fx, fxi, div_eq_mul_inv]
  obtain ⟨o, eo, fo⟩ := fe_is_odd_F chk t vt nt
  have ho01 : (o.toNat : Int) = 0 ∨ (o.toNat : Int) = 1 := by
    have : (toF t).val % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [fo]; omega
  obtain ⟨g, ret, eg, hg, gi, gx, h01, hiff, hroot, hpar, -⟩ := ge_set_xo_var_spec chk x (o.toNat : Int) vx (by omega)
    ho01
  have hret : ret = 1 := hiff.mpr (by rw [hxv]; exact hsqx)
  have hy := hroot hret
  have hgon : GeOn 7 g := by
    intro _
    unfold OnJ
    rw [one_pow, mul_one, gx]
    exact hy
  have hsave := pubkey_save_spec chk g hg gi hgon
  obtain ⟨hn, hP⟩ := toPt_some g gi hgon
  refine ⟨toPt 7 g, ?_, ?_, ?_⟩
  · rw [hP]
    show some (toF g.x) = _
    rw [gx, hxv, hval, ft, ft0, fu]
  · rw [hP]
    show some ((toF g.y).val % 2) = _
    rw [hpar, Int.toNat_natCast, fo, ft, ft0]
  · simp only [ellswift_decode, swiftec_var, xswiftec_var]
    rw [eu, obind, et0, obind, et, obind, ef, obind]
    dsimp only
    rw [exi, obind, ex, obind, eo, obind, eg, obind]
    dsimp only
    rw [pure_bind, hsave, obind]
    rfl

theorem ellswift_xdh_x_spec (hsq : SqOK) (h0 : H0c) (chk : Bool) (ell_a64 ell_b64 seckey32 : List UInt8)
    (ha : ell_a64.length = 64) (hb : ell_b64.length = 64) (hk : seckey32.length = 32) (party : Int) :
    ∃ (sx : List UInt8) (P : Pt 7) (X : F),
      ellswift_xdh_x chk ell_a64 ell_b64 seckey32 party =
        some (sx, decide (beNat seckey32 < n ∧ beNat seckey32 ≠ 0)) ∧
      xOf P = some (swiftX (beNat ((if party != 0 then ell_a64 else ell_b64).take 32) : F)
        (beNat ((if party != 0 then ell_a64 else ell_b64).drop 32) : F)) ∧
      xOf ((if beNat seckey32 < n ∧ beNat seckey32 ≠ 0 then beNat seckey32 else 1) • P) = some X ∧
      sx.length = 32 ∧ bval sx = X.val := by
  set theirs := if party != 0 then ell_a64 else ell_b64 with htheirs
  have htl : theirs.length = 64 := by rw [htheirs]; split <;> assumption
  obtain ⟨u, eu, vu, mu, -, fu⟩ := fe_set_b32_mod_F chk (at32 theirs 0)
  obtain ⟨t, et, vt, mt, -, ft⟩ := fe_set_b32_mod_F chk (at32 theirs 32)
  rw [at32_beNat_lo _ htl] at fu
  rw [at32_beNat_hi _ htl] at ft
  obtain ⟨xn, xd, ef, vxn, mxn, vxd, mxd, hxd0, hsqx, hval⟩ := xswiftec_frac_var_spec hsq chk u t vu (by omega) vt
    (by omega)
  obtain ⟨s, es, sv⟩ := set_b32_seckey_spec chk (at32 seckey32 0)
  have hkb : b32 (at32 seckey32 0) = beNat seckey32 := by
    rw [at32_b32 _ _ (by omega), beNat_eq, List.drop_zero, List.take_of_length_le (by omega)]
  rw [hkb, show (N : ℕ) = n from rfl] at es
  rw [hkb] at sv
  have hsl : sval s < N := by rw [sv]; exact Nat.mod_lt _ (by decide)
  set k' := (if beNat seckey32 < n ∧ beNat seckey32 ≠ 0 then beNat seckey32 else 1) with hk'
  have hflag : ∃ s2, scalar_cmov chk s scalar_one
      (if decide (beNat seckey32 < n ∧ beNat seckey32 ≠ 0) = true then 0 else 1) = some s2 ∧ sval s2 = k' ∧
        sval s2 < N ∧ sval s2 ≠ 0 := by
    by_cases hv : beNat seckey32 < n ∧ beNat seckey32 ≠ 0
    · obtain ⟨s2, es2, sv2⟩ := scalar_cmov_sval chk s scalar_one 0 hsl (by decide) (Or.inl rfl)
      refine ⟨s2, by rw [decide_eq_true hv, ite_eq_left rfl]; exact es2, ?_, ?_, ?_⟩
      · rw [sv2, hk', ite_eq_right (by decide), ite_eq_left hv, sv, Nat.mod_eq_of_lt (show beNat seckey32 < N from hv.1)]
      · rw [sv2, ite_eq_right (by decide)]; exact hsl
      · rw [sv2, ite_eq_right (by decide), sv, Nat.mod_eq_of_lt (show beNat seckey32 < N from hv.1)]; exact hv.2
    · obtain ⟨s2, es2, sv2⟩ := scalar_cmov_sval chk s scalar_one 1 hsl (by decide) (Or.inr rfl)
      refine ⟨s2, by rw [decide_eq_false hv, ite_eq_right Bool.false_ne_true]; exact es2, ?_, ?_, ?_⟩
      · rw [sv2, hk', ite_eq_left rfl, ite_eq_right hv]; rfl
      · rw [sv2, ite_eq_left rfl]; decide
      · rw [sv2, ite_eq_left rfl]; decide
  obtain ⟨s2, es2, hs2, hs2l, hs20⟩ := hflag
  obtain ⟨r, er, vr, mr, P, hP1, hP2⟩ := ecmult_const_xonly_spec chk h0 xn xd vxn (by omega) vxd (by omega) hxd0 hsqx
    s2 hs2l hs20
  obtain ⟨px, epx, vpx, mpx, npx, fpx, -⟩ := fe_normalize_F chk r vr
  obtain ⟨sx, esx, lsx, bsx⟩ := fe_get_b32_F chk px vpx npx
  refine ⟨sx, P, toF r, ?_, ?_, ?_, lsx, by rw [bsx, fpx]⟩
  · simp only [ellswift_xdh_x]
    rw [← htheirs, eu, obind, et, obind, ef, obind]
    dsimp only
    rw [es, obind]
    dsimp only
    rw [es2, obind, er, obind, obind, epx, obind, esx, obind]
    rfl
  · rw [hP1, hval, fu, ft]
  · rw [← hs2]; exact hP2

end MagConst
