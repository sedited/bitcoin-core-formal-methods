import CoreVerify.Impl
import Top.Schnorr

namespace CoreVerify

open Top Spec Group Scalar Ecmult Field

theorem verify_schnorr_spec (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej) (hE : EcmultContract ecm)
    (h0 : H0) (hs0 : Libsecp.Sha) (hb0 : hs0.buf.length = 64) (keydata msg : U256) (sigbytes : List UInt8)
    (hsig : sigbytes.length = 64) :
    XOnlyPubKey.VerifySchnorr chk ecm hs0 keydata msg sigbytes = some (bip340Valid keydata.data msg.data sigbytes) := by
  simp only [XOnlyPubKey.VerifySchnorr, hsig, ne_eq, not_true_eq_false, ite_false]
  rw [xonly_pubkey_parse_spec chk keydata.data keydata.hlen]
  cases hq : liftX (beNat keydata.data) with
  | none =>
    simp only [obind, show ((0 : Int) == 0) = true by decide, ite_true]
    unfold bip340Valid
    rw [ite_eq_left ⟨keydata.hlen, hsig⟩, hq]
    rfl
  | some P =>
    simp only [obind, show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
    exact schnorrsig_verify_spec chk ecm hE h0 hs0 hb0 keydata.data msg.data sigbytes keydata.hlen hsig
      (by rw [msg.hlen]; decide) P hq

theorem verify_schnorr_abort (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej) (hs0 : Libsecp.Sha)
    (keydata msg : U256) (sigbytes : List UInt8) (hsig : sigbytes.length ≠ 64) :
    XOnlyPubKey.VerifySchnorr chk ecm hs0 keydata msg sigbytes = none := by
  simp only [XOnlyPubKey.VerifySchnorr, hsig, ne_eq, not_false_eq_true, ite_true]

end CoreVerify
