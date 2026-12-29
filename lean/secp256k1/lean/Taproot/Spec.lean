import Taproot.Impl
import Ser.Tweak
import CoreVerify.Tweak

namespace Taproot

open Field Spec Group Scalar Top Sign Ser CoreVerify CoreSha Ecmult

def tapOutput (internal : List UInt8) (merkleRoot : Option (List UInt8)) : Option (Pt 7) :=
  match liftX (beNat internal) with
  | none => none
  | some P =>
    if tapTweakHash internal merkleRoot < n ∧ P + tapTweakHash internal merkleRoot • G ≠ 0 then
      some (P + tapTweakHash internal merkleRoot • G)
    else none

theorem tapTweakHash_opt (internal : List UInt8) (m : Option (List UInt8)) :
    tapTweakHash internal m = beNat (taggedHashSpec tapTweakTag (internal ++ m.getD [])) := by
  rw [tapTweakHash, taggedHash_eq, tap_tag, taggedHashSpec]

theorem yPar_lt (Q : Pt 7) : yPar Q < 2 := by
  match Q with
  | .zero => decide
  | .some _ y _ => exact Nat.mod_lt _ (by decide)

theorem parity_bool (k : ℕ) (hk : k < 2) :
    (!((k : Int) == 0 || (k : Int) == 1)) = false ∧ ((k : Int) != 0) = decide (k = 1) := by
  interval_cases k <;> decide

theorem xonly_pubkey_tweak_add_spec (chk : Bool) (ecm : Ecm) (hE : EcmultContract ecm) (h0 : H0c) (P : Pt 7)
    (hP : P ≠ 0) (tweak32 : List UInt8) (ht : tweak32.length = 32) :
    xonly_pubkey_tweak_add chk ecm (ptBytes P) tweak32 =
      some (if beNat tweak32 < n ∧ P + beNat tweak32 • G ≠ 0 then (1, ptBytes (P + beNat tweak32 • G))
        else (0, zeros64)) := by
  rw [show xonly_pubkey_tweak_add chk ecm (ptBytes P) tweak32 = ec_pubkey_tweak_add chk ecm (ptBytes P) tweak32
    from rfl]
  exact ec_pubkey_tweak_add_spec chk ecm hE h0 P hP tweak32 ht

theorem create_taptweak_spec (chk : Bool) (ecm : Ecm) (hE : EcmultContract ecm) (h0 : H0c) (tr : TransformType)
    (hc : TrOK tr) (wbuf hbuf : List UInt8) (hw : wbuf.length = 64) (hh : hbuf.length = 64) (keydata : U256)
    (merkle_root : Option U256) :
    XOnlyPubKey.CreateTapTweak chk ecm tr wbuf hbuf keydata merkle_root =
      some ((tapOutput keydata.data (merkle_root.map U256.data)).map fun Q => (xOnly Q, decide (yPar Q = 1))) := by
  obtain ⟨hasher, eh, hall⟩ := tap_tweak_hash_spec wbuf hbuf hw hh
  simp only [XOnlyPubKey.CreateTapTweak, CoreVerify.XOnlyPubKey.HASHER_TAPTWEAK, eh, obind]
  rw [xonly_pubkey_parse_spec chk keydata.data keydata.hlen]
  unfold tapOutput
  cases hq : liftX (beNat keydata.data) with
  | none =>
    simp only [obind, show ((0 : Int) == 0) = true by decide, ite_true]
    rfl
  | some P =>
    have hP := liftXo_some _ _ P hq
    have hm : ∀ r, merkle_root.map U256.data = some r → r.length = 32 := by
      intro r e
      obtain ⟨u, -, hu⟩ := Option.map_eq_some_iff.mp e
      rw [← hu]
      exact u.hlen
    simp only [obind, show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
    rw [CoreVerify.XOnlyPubKey.ComputeTapTweakHash, hall tr hc keydata.data keydata.hlen _ hm, obind,
      xonly_pubkey_tweak_add_spec chk ecm hE h0 P hP _ (by rw [taggedHashSpec, Sha256.sha256_len]),
      ← tapTweakHash_opt]
    generalize tapTweakHash keydata.data (merkle_root.map U256.data) = t
    by_cases hcnd : t < n ∧ P + t • G ≠ 0
    · rw [ite_eq_left hcnd, ite_eq_left hcnd, obind]
      simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
      rw [xonly_from_pubkey_spec chk _ hcnd.2, obind]
      simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
      rw [xonly_serialize_spec chk _ (evenPt_ne _ hcnd.2), obind, xOnly_evenPt]
      obtain ⟨h1, h2⟩ := parity_bool _ (yPar_lt (P + t • G))
      simp only [h1, h2, Bool.false_eq_true, ite_false]
      rfl
    · rw [ite_eq_right hcnd, ite_eq_right hcnd, obind]
      simp only [show ((0 : Int) == 0) = true by decide, ite_true]
      rfl

theorem create_check_taptweak (chk : Bool) (ecm : Ecm) (hE : EcmultContract ecm) (h0 : H0c) (tr : TransformType)
    (hc : TrOK tr) (wbuf hbuf : List UInt8) (hw : wbuf.length = 64) (hh : hbuf.length = 64)
    (keydata merkle_root Q : U256) (parity : Bool)
    (h : XOnlyPubKey.CreateTapTweak chk ecm tr wbuf hbuf keydata (some merkle_root) = some (some (Q.data, parity))) :
    CoreVerify.XOnlyPubKey.CheckTapTweak chk ecm tr wbuf hbuf Q keydata merkle_root parity = some true := by
  rw [check_taptweak_spec chk ecm hE h0 tr hc wbuf hbuf hw hh Q keydata merkle_root parity]
  rw [create_taptweak_spec chk ecm hE h0 tr hc wbuf hbuf hw hh keydata (some merkle_root), Option.some.injEq,
    Option.map_some] at h
  obtain ⟨R, hR, hf⟩ := Option.map_eq_some_iff.mp h
  unfold tapOutput at hR
  unfold checkTapTweakValid
  rw [ite_eq_left keydata.hlen]
  cases hq : liftX (beNat keydata.data) with
  | none =>
    rw [hq] at hR
    exact absurd hR (by simp)
  | some P =>
    rw [hq] at hR
    simp only at hR ⊢
    generalize tapTweakHash keydata.data (some merkle_root.data) = t at hR ⊢
    by_cases hcnd : t < n ∧ P + t • G ≠ 0
    · rw [ite_eq_left hcnd, Option.some.injEq] at hR
      subst hR
      unfold tapTweakValid
      rw [ite_eq_left hcnd.1]
      have hne := hcnd.2
      revert hf hne
      generalize P + t • G = Z
      rcases Z with _ | ⟨x, y, hxy⟩
      · intro _ hne
        exact absurd rfl hne
      · intro hf _
        simp only [Prod.mk.injEq] at hf
        obtain ⟨hx, hp⟩ := hf
        rw [← hx, ← hp]
        simp only [xOnly, yPar, true_and]
        rcases Nat.mod_two_eq_zero_or_one y.val with e | e <;> simp [e]
    · rw [ite_eq_right hcnd] at hR
      exact absurd hR (by simp)

end Taproot
