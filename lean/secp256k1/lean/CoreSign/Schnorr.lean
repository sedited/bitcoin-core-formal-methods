import CoreSign.Pub
import Ser.Tweak
import CoreVerify.Tweak
import Sha256.CoreFinal

namespace CoreSign

open Field Spec Group Scalar MagGen Top Sign Ser CoreVerify Core CoreSha

theorem tapTweakHash_eq' (internal : List UInt8) (m : Option (List UInt8)) :
    tapTweakHash internal m = beNat (taggedHashSpec tapTweakTag (internal ++ m.getD [])) := by
  rw [tapTweakHash, taggedHash_eq, tap_tag, taggedHashSpec]

noncomputable def tweakedKey (d : ℕ) : Option (List UInt8) → Option ℕ
  | none => some d
  | some mr =>
    let t := tapTweakHash (xOnly (d • G)) (if isNull mr then none else some mr)
    if t < n ∧ (evenKey d + t) % n ≠ 0 then some ((evenKey d + t) % n) else none

theorem xOnly_len (P : Pt 7) (hP : P ≠ 0) : (xOnly P).length = 32 := by
  match P, hP with
  | .zero, h => exact absurd rfl h
  | .some x y h, _ => exact be32_len _

theorem keypair_ctor_spec (chk : Bool) (h0 : H0c) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (wbuf hbuf : List UInt8) (hw : wbuf.length = 64) (hh : hbuf.length = 64) (kd : List UInt8) (hk : kd.length = 32)
    (hv : 1 ≤ beNat kd ∧ beNat kd < n) (mr : Option (List UInt8)) (hmr : ∀ m, mr = some m → m.length = 32) :
    KeyPair.ctor chk ctx Ecmult.ecmult wbuf hbuf kd mr =
      some ((tweakedKey (beNat kd) mr).map (fun d' => be32 d' ++ ptBytes (d' • G))) := by
  have hP := nsmul_ne_zero_G hv
  unfold KeyPair.ctor
  rw [keypair_create_spec chk h0 ctx hc hb kd hk, ite_eq_left hv, obind]
  simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
  cases mr with
  | none =>
    simp only [tweakedKey, Option.map_some]
    rw [beNat_eq, be32_bval kd hk, ← beNat_eq]
    rfl
  | some mr =>
    have hml := hmr mr rfl
    obtain ⟨hasher, eh, hall⟩ := tap_tweak_hash_spec wbuf hbuf hw hh
    simp only
    unfold tweak_keypair
    rw [keypair_xonly_pub_spec chk kd hk _ hP, obind]
    simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
    rw [xonly_serialize_spec chk _ (Ser.evenPt_ne _ hP), obind]
    simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
    rw [eh, obind, xOnly_evenPt, hall generic generic_ok _ (xOnly_len _ hP) _ (by
      intro r e; split at e
      · exact absurd e (by simp)
      · simp only [Option.some.injEq] at e; rw [← e]; exact hml), obind,
      keypair_xonly_tweak_add_spec chk Ecmult.ecmult Ecmult.ecmult_contract h0 kd _ hk
        (by simp [taggedHashSpec, Sha256.sha256_len]) hv]
    simp only [tweakedKey, ← tapTweakHash_eq']
    generalize tapTweakHash (xOnly (beNat kd • G)) (if isNull mr = true then none else some mr) = t
    by_cases hcnd : t < n ∧ (evenKey (beNat kd) + t) % n ≠ 0
    · rw [ite_eq_left hcnd, ite_eq_left hcnd, obind]
      rfl
    · rw [ite_eq_right hcnd, ite_eq_right hcnd, obind]
      rfl

theorem bip_len_of_valid (pk m sig : List UInt8) (h : bip340Valid pk m sig = true) : sig.length = 64 := by
  unfold bip340Valid at h
  split at h
  · rename_i hc; exact hc.2
  · exact absurd h (by simp)

theorem kp_sign_spec (chk : Bool) (h0 : H0c) (h0f : H0) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (d : ℕ) (hv : 1 ≤ d ∧ d < n) (hash aux : List UInt8) (hm : hash.length = 32) (ha : aux.length = 32) :
    KeyPair.SignSchnorr chk ctx Ecmult.ecmult (some (be32 d ++ ptBytes (d • G))) hash aux =
      some (match bip340Sign (be32 d) hash aux with
        | some sig => (true, some sig)
        | none => (false, some (List.replicate 64 0))) := by
  have hd32 : beNat (be32 d) = d := beNat_be32 d (lt_trans hv.2 (by decide))
  have hv' : 1 ≤ beNat (be32 d) ∧ beNat (be32 d) < n := by rw [hd32]; exact hv
  have hP := nsmul_ne_zero_G hv
  have e1 := schnorrsig_sign32_spec chk h0 ctx hc hb hash (be32 d) hm (be32_len d) hv' (some aux)
    (by intro x e; simp only [Option.some.injEq] at e; rw [← e]; exact ha)
  rw [hd32] at e1
  unfold KeyPair.SignSchnorr
  simp only
  rw [e1, obind]
  simp only [Option.getD_some]
  rcases hs : bip340Sign (be32 d) hash aux with _ | sig
  · simp only [show ((0 : Int) != 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rfl
  · obtain ⟨x, y, hxy, eP, hval⟩ := bip340Sign_sound _ _ _ _ hs
    rw [hd32] at eP
    obtain ⟨y', h', eE, hy', -⟩ := evenPt_some x y hxy
    have hl : liftX (beNat (be32 x.val)) = some (evenPt (d • G)) := by
      rw [beNat_be32 _ (F_lt x), eP, eE]
      exact liftX_even x y' h' hy'
    simp only [show ((1 : Int) != 0) = true by decide, ↓reduceIte]
    rw [keypair_xonly_pub_spec chk (be32 d) (be32_len d) _ hP, obind]
    dsimp only
    rw [schnorrsig_verify_spec chk Ecmult.ecmult Ecmult.ecmult_contract h0f freshSha rfl (be32 x.val) hash sig
      (be32_len _) (bip_len_of_valid _ _ _ hval) (by omega) _ hl, obind,
      hval]
    rfl

theorem tweakedKey_valid (d : ℕ) (hv : 1 ≤ d ∧ d < n) (mr : Option (List UInt8)) (d' : ℕ)
    (h : tweakedKey d mr = some d') : 1 ≤ d' ∧ d' < n := by
  cases mr with
  | none => simp only [tweakedKey, Option.some.injEq] at h; rw [← h]; exact hv
  | some mr =>
    simp only [tweakedKey] at h
    generalize tapTweakHash (xOnly (d • G)) (if isNull mr = true then none else some mr) = t at h
    by_cases hc : t < n ∧ (evenKey d + t) % n ≠ 0
    · rw [ite_eq_left hc] at h
      simp only [Option.some.injEq] at h
      rw [← h]
      exact ⟨by omega, Nat.mod_lt _ (by decide)⟩
    · rw [ite_eq_right hc] at h
      exact absurd h (by simp)

theorem cksignschnorr_spec (chk : Bool) (h0 : H0c) (h0f : H0) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (wbuf hbuf : List UInt8) (hw : wbuf.length = 64) (hh : hbuf.length = 64) (kd : List UInt8) (hk : kd.length = 32)
    (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) (hash aux : List UInt8) (hm : hash.length = 32)
    (ha : aux.length = 32) (mr : Option (List UInt8)) (hmr : ∀ m, mr = some m → m.length = 32) :
    CKey.SignSchnorr chk ctx Ecmult.ecmult wbuf hbuf ⟨some kd, c⟩ hash mr aux =
      some (match tweakedKey (beNat kd) mr with
        | none => (false, none)
        | some d' => match bip340Sign (be32 d') hash aux with
          | some sig => (true, some sig)
          | none => (false, some (List.replicate 64 0))) := by
  unfold CKey.SignSchnorr CKey.ComputeKeyPair
  simp only
  rw [keypair_ctor_spec chk h0 ctx hc hb wbuf hbuf hw hh kd hk hv mr hmr, obind]
  rcases ht : tweakedKey (beNat kd) mr with _ | d'
  · rfl
  · rw [Option.map_some]
    exact kp_sign_spec chk h0 h0f ctx hc hb d' (tweakedKey_valid _ hv mr d' ht) hash aux hm ha

end CoreSign
