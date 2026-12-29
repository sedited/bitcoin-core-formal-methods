import CoreVerify.Impl
import Top.Tweak
import Top.Schnorr
import Sha256.CoreFinal

namespace CoreVerify

open Top Spec Group Scalar Ecmult Field CoreSha

theorem tap_tag : "TapTweak".toUTF8.toList = tapTweakTag := by decide +kernel

theorem tapTweakHash_eq (internal m : List UInt8) :
    tapTweakHash internal (some m) = beNat (taggedHashSpec tapTweakTag (internal ++ m)) := by
  rw [tapTweakHash, Option.getD_some, taggedHash_eq, tap_tag, taggedHashSpec]

theorem check_taptweak_spec (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej) (hE : EcmultContract ecm)
    (h0 : H0c) (tr : TransformType) (hc : TrOK tr) (wbuf hbuf : List UInt8) (hw : wbuf.length = 64)
    (hh : hbuf.length = 64) (keydata internal merkle_root : U256) (parity : Bool) :
    XOnlyPubKey.CheckTapTweak chk ecm tr wbuf hbuf keydata internal merkle_root parity =
      some (checkTapTweakValid internal.data keydata.data (some merkle_root.data) parity) := by
  obtain ⟨hasher, eh, hall⟩ := tap_tweak_hash_spec wbuf hbuf hw hh
  simp only [XOnlyPubKey.CheckTapTweak, XOnlyPubKey.HASHER_TAPTWEAK, eh, obind]
  rw [xonly_pubkey_parse_spec chk internal.data internal.hlen]
  cases hq : liftX (beNat internal.data) with
  | none =>
    simp only [obind, show ((0 : Int) == 0) = true by decide, ite_true]
    unfold checkTapTweakValid
    rw [ite_eq_left internal.hlen, hq]
    rfl
  | some P =>
    simp only [obind, show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
    have hm : ∀ r, some merkle_root.data = some r → r.length = 32 := by
      intro r e
      simp only [Option.some.injEq] at e
      rw [← e]
      exact merkle_root.hlen
    rw [XOnlyPubKey.ComputeTapTweakHash, Option.map_some, hall tr hc internal.data internal.hlen _ hm, obind,
      Option.getD_some]
    rw [xonly_pubkey_tweak_add_check_spec chk ecm hE h0 keydata.data _ keydata.hlen
      (by rw [taggedHashSpec, Sha256.sha256_len]) _ P (liftXo_some _ _ P hq)]
    unfold checkTapTweakValid
    rw [ite_eq_left internal.hlen, hq, tapTweakHash_eq]
    cases parity <;> rfl

end CoreVerify
