import Sign.Keys
import Sign.Builtin
import Sign.BipNonce
import Sign.Bip340Core
import Top.Schnorr

namespace Sign

open Field Spec Group Scalar MagGen Top Modinv WeierstrassCurve.Affine

theorem at32_kp (seckey X : List UInt8) (hk : seckey.length = 32) : b32 (at32 (seckey ++ X) 0) = beNat seckey := by
  rw [at32_b32 _ _ (by simp [hk]), List.drop_zero, List.take_left' hk, beNat_eq]

theorem keypair_load_spec (chk : Bool) (seckey : List UInt8) (hk : seckey.length = 32)
    (hv : 1 ≤ beNat seckey ∧ beNat seckey < n) :
    ∃ sk g, keypair_load chk (seckey ++ ptBytes (beNat seckey • G)) = some (sk, g) ∧ sval sk = beNat seckey ∧
      GeOK g ∧ g.infinity = 0 ∧ GeOn 7 g ∧ toPt 7 g = beNat seckey • G ∧ g.x.normalized = 1 ∧
      g.y.normalized = 1 := by
  obtain ⟨x, y, hxy, hK⟩ := gen_nonzero (beNat seckey) hv.1 hv.2
  have hP0 : beNat seckey • G ≠ 0 := by
    rw [hK]
    exact Point.some_ne_zero hxy
  obtain ⟨g, eg, hg, gi, gon, gp, gxn, gyn⟩ := pubkey_load_spec chk (beNat seckey • G) hP0
  obtain ⟨sec, es, vs⟩ := set_b32_seckey_spec chk (at32 (seckey ++ ptBytes (beNat seckey • G)) 0)
  rw [at32_kp _ _ hk] at es vs
  have hval : decide (beNat seckey < N ∧ beNat seckey ≠ 0) = true := by
    rw [N_eq]; simp only [decide_eq_true_eq]; omega
  refine ⟨sec, g, ?_, by rw [vs, N_eq, Nat.mod_eq_of_lt hv.2], hg, gi, gon, gp, gxn, gyn⟩
  unfold keypair_load keypair_seckey_load
  rw [List.drop_left' hk, eg, obind, es, obind, hval]
  rfl

theorem schnorrsig_sign_internal_spec (chk : Bool) (h0 : H0c) (ctx : GenCtx) (hc : GenInv ctx)
    (hb : ctx.built ≠ 0) (msg seckey : List UInt8) (hm : msg.length < 2 ^ 60) (hk : seckey.length = 32)
    (hv : 1 ≤ beNat seckey ∧ beNat seckey < n) (ndata : Option (List UInt8))
    (hd : ∀ d, ndata = some d → d.length = 32) :
    schnorrsig_sign_internal chk ctx msg (seckey ++ ptBytes (beNat seckey • G)) none ndata =
      some (match bip340Sign seckey msg (ndata.getD zeros32) with
        | some sig => (1, sig)
        | none => (0, zeros64)) := by
  obtain ⟨sk, g, ekl, vsk, hg, gi, gon, gp, gxn, gyn⟩ := keypair_load_spec chk seckey hk hv
  obtain ⟨px, py, hP, eP⟩ := gen_nonzero (beNat seckey) hv.1 hv.2
  obtain ⟨-, hgx, hgy⟩ := pt_coords g gon px py hP (gp.trans eP)
  obtain ⟨odd, eodd, vodd⟩ := fe_is_odd_F chk g.y hg.y gyn
  rw [hgy] at vodd
  have hskl : sval sk < N := by rw [vsk, N_eq]; exact hv.2
  generalize hdE : (if py.val % 2 = 0 then beNat seckey else n - beNat seckey) = dE
  obtain ⟨sk', esk', vsk'⟩ : ∃ sk', neg_if chk sk (odd != 0) = some sk' ∧ sval sk' = dE := by
    by_cases ho : py.val % 2 = 0
    · have : (odd != 0) = false := by
        have : odd = 0 := UInt64.toNat_inj.mp (by rw [vodd, ho]; rfl)
        simp [this]
      rw [neg_if, this]
      exact ⟨sk, rfl, by rw [vsk, ← hdE, ite_eq_left ho]⟩
    · have : (odd != 0) = true := by
        have : odd ≠ 0 := fun h => ho (by rw [← vodd, h]; rfl)
        simpa using this
      rw [neg_if, this]
      obtain ⟨r, er, vr⟩ := negate_spec chk sk hskl
      refine ⟨r, er, ?_⟩
      rw [vr, vsk, ← hdE, ite_eq_right ho, N_eq, Nat.mod_eq_of_lt (by omega)]
  have hdEn : dE < n := by rw [← hdE]; split <;> omega
  obtain ⟨skb, eskb, skbl, skbv⟩ := get_b32_spec chk sk' (by rw [vsk', N_eq]; exact hdEn)
  have hskb : skb = be32 dE := by rw [← be32_bval skb skbl, skbv, vsk']
  obtain ⟨pkb, epkb, pkbl, pkbv⟩ := fe_get_b32_F chk g.x hg.x gxn
  have hpkb : pkb = be32 px.val := by rw [← be32_bval pkb pkbl, pkbv, hgx]
  generalize hrand : Spec.taggedHash "BIP0340/nonce" (Spec.xorB (be32 dE)
    (Spec.taggedHash "BIP0340/aux" (ndata.getD zeros32)) ++ be32 px.val ++ msg) = rand
  have hrl : rand.length = 32 := hrand ▸ tag_len _ _
  have enonce := nonce_bip340_spec chk msg (be32 dE) (be32 px.val) (be32_len _) (be32_len _) hm ndata hd
  rw [hrand] at enonce
  obtain ⟨k, ek, vk⟩ := set_b32_spec chk (bget rand)
  rw [b32_bget rand hrl] at ek vk
  have hkl : sval k < N := by rw [vk]; exact Nat.mod_lt _ (by decide)
  generalize hk' : bval rand % n = k' at vk
  rw [N_eq, hk'] at vk
  have hk'n : k' < n := hk' ▸ Nat.mod_lt _ (by decide)
  generalize hkeff : (if k' = 0 then 1 else k') = keff
  have hkeff1 : 1 ≤ keff ∧ keff < n := by rw [← hkeff]; split <;> omega
  obtain ⟨kk, ekk, vkk⟩ : ∃ kk, scalar_cmov chk k MagGen.scalar_one
      (if ((1 : Int) != 0 && !decide (sval k = 0)) = true then 0 else 1) = some kk ∧ sval kk = keff := by
    by_cases hz : k' = 0
    · have : ((1 : Int) != 0 && !decide (sval k = 0)) = false := by simp [vk, hz]
      rw [this]
      exact ⟨_, cmov1 chk k _ hkl (by decide), by rw [← hkeff, ite_eq_left hz]; rfl⟩
    · have : ((1 : Int) != 0 && !decide (sval k = 0)) = true := by simp [vk, hz]
      rw [this]
      exact ⟨_, cmov0 chk k _ hkl (by decide), by rw [vk, ← hkeff, ite_eq_right hz]⟩
  obtain ⟨R, eR, hRok, hRon, hRpt⟩ := ecmult_gen_ge_spec chk h0 ctx hc kk (by rw [vkk, N_eq]; exact hkeff1.2)
  rw [vkk] at hRpt
  obtain ⟨rx, ry, hR, eRpt⟩ := gen_nonzero keff hkeff1.1 hkeff1.2
  obtain ⟨-, hRx, hRy⟩ := pt_coords R hRon rx ry hR (hRpt.trans eRpt)
  obtain ⟨ryn, e1, vry, -, nry, fry, -⟩ := fe_normalize_var_F chk R.y hRok.y
  obtain ⟨oddr, e2, voddr⟩ := fe_is_odd_F chk ryn vry nry
  rw [fry, hRy] at voddr
  generalize hkE : (if ry.val % 2 = 0 then keff else n - keff) = kE
  obtain ⟨kk', ekk', vkk'⟩ : ∃ kk', neg_if chk kk (oddr != 0) = some kk' ∧ sval kk' = kE := by
    by_cases ho : ry.val % 2 = 0
    · have : (oddr != 0) = false := by
        have : oddr = 0 := UInt64.toNat_inj.mp (by rw [voddr, ho]; rfl)
        simp [this]
      rw [neg_if, this]
      exact ⟨kk, rfl, by rw [vkk, ← hkE, ite_eq_left ho]⟩
    · have : (oddr != 0) = true := by
        have : oddr ≠ 0 := fun h => ho (by rw [← voddr, h]; rfl)
        simpa using this
      rw [neg_if, this]
      obtain ⟨r, er, vr⟩ := negate_spec chk kk (by rw [vkk, N_eq]; exact hkeff1.2)
      refine ⟨r, er, ?_⟩
      rw [vr, vkk, ← hkE, ite_eq_right ho, N_eq, Nat.mod_eq_of_lt (by omega)]
  have hkEn : kE < n := by rw [← hkE]; split <;> omega
  obtain ⟨rxn, e3, vrx, -, nrx, frx, -⟩ := fe_normalize_var_F chk R.x hRok.x
  obtain ⟨sig0, e4, sig0l, sig0v⟩ := fe_get_b32_F chk rxn vrx nrx
  have hsig0 : sig0 = be32 rx.val := by rw [← be32_bval sig0 sig0l, sig0v, frx, hRx]
  obtain ⟨e, ee, ve⟩ := Bip340.schnorrsig_challenge_spec' chk freshSha rfl sig0 pkb msg sig0l pkbl (by omega)
  rw [hsig0, hpkb, ← challenge_eq, N_eq] at ve
  generalize hev : beNat (taggedHash "BIP0340/challenge" (be32 rx.val ++ be32 px.val ++ msg)) % n = ev at ve
  have hel : sval e < N := by rw [ve, N_eq, ← hev]; exact Nat.mod_lt _ (by decide)
  obtain ⟨m1, em1, vm1⟩ := mul_spec chk e sk' hel (by rw [vsk', N_eq]; exact hdEn)
  obtain ⟨m2, em2, vm2⟩ := add_spec chk m1 kk' (by rw [vm1]; exact Nat.mod_lt _ (by decide))
    (by rw [vkk', N_eq]; exact hkEn)
  have hm2l : sval m2 < N := by rw [vm2]; exact Nat.mod_lt _ (by decide)
  obtain ⟨sig1, e5, sig1l, sig1v⟩ := get_b32_spec chk m2 hm2l
  have hsig1 : sig1 = be32 ((kE + ev * dE) % n) := by
    rw [← be32_bval sig1 sig1l, sig1v, vm2, vm1, ve, vsk', vkk', N_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_comm]
  unfold schnorrsig_sign_internal
  rw [show (ctx.built == 0) = false by simpa using hb]
  simp only [Bool.false_eq_true, ite_false]
  rw [ekl, obind]
  dsimp only
  rw [eodd, obind, esk', obind, eskb, obind, epkb, obind, hskb, hpkb, schnorrsig_nonce_none, enonce, obind]
  dsimp only
  rw [ite_eq_left hrl, ek, obind]
  dsimp only
  rw [is_zero_ok chk k hkl, obind, ekk, obind, prec_eq, eR, obind, e1, obind, e2, obind, ekk', obind, e3, obind, e4,
    obind, ← hpkb, ee, obind, em1, obind, em2, obind]
  dsimp only
  rw [e5, obind, hsig0, hsig1, bip340Sign_core]
  unfold bip340SignCore
  dsimp only
  rw [ite_eq_right (show ¬ (beNat seckey = 0 ∨ n ≤ beNat seckey) by omega), eP]
  dsimp only
  rw [hdE, hrand, beNat_eq, hk']
  by_cases hz : k' = 0
  · rw [ite_eq_left hz]
    simp only [vk, hz, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
    rfl
  · rw [ite_eq_right hz]
    have hkk : keff = k' := by rw [← hkeff, ite_eq_right hz]
    rw [hkk] at eRpt hkE
    rw [eRpt]
    dsimp only
    rw [hkE, hev]
    simp only [vk, hz, decide_false, Bool.not_false, Bool.and_true]
    rfl

end Sign
