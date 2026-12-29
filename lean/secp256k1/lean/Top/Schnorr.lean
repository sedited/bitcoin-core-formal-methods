import Top.Xonly
import Top.Ecdsa
import Top.ShaEq
import Bip340.LibsecpImpl
import Group.Affine
import Spec.ExecStd

namespace Top

open Field Spec Group Modinv Scalar Ecmult

theorem liftXo_some (x : ℕ) (o : Bool) (P : Pt 7) (h : liftXo x o = some P) : P ≠ 0 := by
  have hr := liftXoE_rep x o
  rw [h] at hr
  cases hE : liftXoE x o with
  | none => rw [hE] at hr; exact absurd hr id
  | some e =>
    rw [hE] at hr
    obtain ⟨a, b⟩ := e
    obtain ⟨-, -, hh, rfl⟩ := hr
    intro e
    cases e

theorem neg_smul_mod (P : Pt 7) (e : ℕ) (he : e < n) : ((n - e) % n) • P = -(e • P) := by
  by_cases e0 : e = 0
  · subst e0
    simp
  · rw [Nat.mod_eq_of_lt (by omega), sub_nsmul _ (le_of_lt he), SecpOrder.n_smul_eq_zero, zero_add]

theorem tag_eq : Bip340.challengeTag = "BIP0340/challenge".toUTF8.toList := by decide +kernel

theorem challenge_eq (x : List UInt8) :
    beNat (taggedHash "BIP0340/challenge" x) = Bip340.int (Bip340.tagged_hash Bip340.challengeTag x) := by
  rw [taggedHash_eq, Bip340.int, Bip340.tagged_hash, tag_eq, beNat_eq]

theorem schnorrsig_verify_spec (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej) (hE : EcmultContract ecm)
    (h0 : H0) (hs0 : Libsecp.Sha) (hb0 : hs0.buf.length = 64) (pk msg sig : List UInt8) (hpk : pk.length = 32)
    (hsig : sig.length = 64) (hmsg : msg.length < 2 ^ 61 - 128) (P : Pt 7) (hP : liftX (beNat pk) = some P) :
    schnorrsig_verify chk ecm hs0 sig msg (ptBytes P) = some (bip340Valid pk msg sig) := by
  have hP0 := liftXo_some _ _ P hP
  obtain ⟨g, eg, hg, gi, gon, gp, gxn, gyn⟩ := pubkey_load_spec chk P hP0
  obtain ⟨hgp, egp⟩ := toPt_some g gi gon
  match P, hP, hP0, gp with
  | .zero, _, h, _ => exact absurd rfl h
  | .some px py hpy, hP, _, gp =>
  rw [egp] at gp
  have tx : toF g.x = px := by injection gp
  have hb1 : b32 (at32 sig 0) = beNat (sig.take 32) := by
    rw [at32_b32 _ _ (by omega), beNat_eq, List.drop_zero]
  have hb2 : b32 (at32 sig 32) = beNat (sig.drop 32) := by
    rw [at32_b32 _ _ (by omega), beNat_eq, List.take_of_length_le (by simp; omega)]
  unfold bip340Valid
  rw [ite_eq_left ⟨hpk, hsig⟩, hP]
  simp only
  obtain ⟨rx, ok, e1, hok, hv⟩ := fe_set_b32_limit_F chk feU (at32 sig 0)
  simp only [schnorrsig_verify]
  rw [e1, obind]
  simp only
  by_cases hr : beNat (sig.take 32) < p
  · have hok' : ok = true := by rw [hok, hb1, P_eq_p]; simpa using hr
    obtain ⟨vr, mr, nr, fr, gr⟩ := hv hok'
    rw [hb1] at fr gr
    rw [hok']
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    obtain ⟨s, e2, sv⟩ := set_b32_spec chk (at32 sig 32)
    rw [hb2] at e2 sv
    rw [e2, obind]
    simp only
    by_cases hs : beNat (sig.drop 32) < n
    · rw [N_eq, Nat.mod_eq_of_lt hs] at sv
      simp only [show ¬ (Scalar.N ≤ beNat (sig.drop 32)) by rw [N_eq]; omega, ite_false,
        show ((0 : Int) != 0) = false by decide, Bool.false_eq_true]
      rw [ite_eq_left ⟨hr, hs⟩]
      simp only [xonly_pubkey_load]
      rw [eg, obind]
      obtain ⟨buf, e3, bl, bv⟩ := fe_get_b32_F chk g.x hg.x gxn
      rw [e3, obind]
      have hbuf : be32 px.val = buf := by rw [← tx, ← bv, be32_bval _ bl]
      have hrb : be32 (beNat (sig.take 32)) = sig.take 32 := by
        rw [beNat_eq, be32_bval _ (by simp; omega)]
      obtain ⟨e, e4, ev⟩ := Bip340.schnorrsig_challenge_spec' chk hs0 hb0 (sig.take 32) buf msg (by simp; omega) bl
        hmsg
      rw [e4, obind]
      have hev : sval e = beNat (taggedHash "BIP0340/challenge" (be32 (beNat (sig.take 32)) ++ be32 px.val ++ msg)) % n := by
        rw [ev, hrb, hbuf, challenge_eq, N_eq]
      have hel : sval e < N := by rw [hev, N_eq]; exact Nat.mod_lt _ (by decide)
      obtain ⟨e', e5, ev'⟩ := negate_spec chk e hel
      rw [e5, obind]
      obtain ⟨pj, e6, hpj, -, -, -, -, pon, pt⟩ := gej_set_ge_spec chk 7 g hg
      rw [e6, obind]
      obtain ⟨rj, e7, hrj, rjon, rjt⟩ := hE chk pj e' s hpj (pon gon) (by rw [ev']; exact Nat.mod_lt _ (by decide))
        (by rw [sv]; exact hs)
      rw [e7, obind]
      obtain ⟨r, rj', e8, hr8, -, ri, -, ron, -, rpt, -, -⟩ := ge_set_gej_var_spec chk 7 fuel (by decide) rj hrj rjon h0
      rw [e8, obind]
      simp only
      rw [ge_is_infinity_spec chk r hr8, obind]
      have hR : toPtJ 7 rj = beNat (sig.drop 32) • G -
          (beNat (taggedHash "BIP0340/challenge" (be32 (beNat (sig.take 32)) ++ be32 px.val ++ msg)) % n) •
            WeierstrassCurve.Affine.Point.some px py hpy := by
        rw [rjt, pt, egp, gp, ev', hev, sv, N_eq, neg_smul_mod _ _ (Nat.mod_lt _ (by decide)), sub_eq_add_neg, add_comm]
      rw [← hR, ← rpt]
      by_cases r0 : r.infinity = 0
      · obtain ⟨hrr, er⟩ := toPt_some r r0 ron
        rw [er]
        simp only [r0, bne_self_eq_false, Bool.false_eq_true, ite_false]
        obtain ⟨ry, e9, v9, -, n9, f9, -⟩ := fe_normalize_var_F chk r.y hr8.y
        obtain ⟨o, e10, ho⟩ := fe_is_odd_F chk ry v9 n9
        rw [e9, obind, e10, obind]
        rw [f9] at ho
        by_cases hodd : (toF r.y).val % 2 = 0
        · have o0 : o = 0 := UInt64.toNat_inj.mp (by rw [ho, hodd]; rfl)
          simp only [o0, bne_self_eq_false, Bool.false_eq_true, ite_false]
          rw [fe_equal_F chk rx r.x vr hr8.x (by omega) (by have := hr8.mx; omega), fr]
          have key : ((beNat (sig.take 32) : ℕ) : F) = toF r.x ↔ (toF r.x).val = beNat (sig.take 32) := by
            rw [eq_comm, eq_cast_iff _ _ hr]
          simp only [key, hodd, true_and]
        · have o1 : (o != 0) = true := by
            have : o ≠ 0 := fun h => hodd (by rw [← ho, h]; rfl)
            simpa using this
          simp only [o1, ite_true, hodd, false_and, decide_false]
          rfl
      · have : (r.infinity != 0) = true := by simp [r0]
        simp only [this, ite_true]
        rw [toPt_inf r0]
        rfl
    · have ho : (if Scalar.N ≤ beNat (sig.drop 32) then (1 : Int) else 0) = 1 := by rw [N_eq, ite_eq_left (by omega)]
      rw [ho]
      simp only [show ((1 : Int) != 0) = true by decide, ite_true]
      rw [ite_eq_right (by omega)]
      rfl
  · have hok' : ok = false := by rw [hok, hb1, P_eq_p]; simpa using hr
    rw [hok']
    simp only [Bool.not_false, ite_true]
    rw [ite_eq_right (by omega)]
    rfl

end Top
