import Converge.Hd.Main
import Converge.Full.Main
import CoreVerify.Closed

namespace CoreVerify

open Top Spec Group Scalar Core CoreSha

theorem cpubkey_verify_spec'' (chk : Bool) (k : CPubKey) (hash : U256) (vchSig : List UInt8) :
    k.Verify chk Ecmult.ecmult hash vchSig =
      some (match pubkeyParse (k.vch.take k.size), parse_der_lax chk (sigInput vchSig) with
        | some P, some (1, r, s) => ecdsaValid P (beNat hash.data) (sval r) (sval s)
        | _, _ => false) :=
  cpubkey_verify_spec' chk Converge.Full.h0n k hash vchSig

theorem cpubkey_verify_set'' (chk : Bool) (old : CPubKey) (pub : List UInt8) (hash : U256) (vchSig : List UInt8) :
    (old.Set pub).Verify chk Ecmult.ecmult hash vchSig =
      some (match pubkeyParse pub, parse_der_lax chk (sigInput vchSig) with
        | some P, some (1, r, s) => ecdsaValid P (beNat hash.data) (sval r) (sval s)
        | _, _ => false) :=
  cpubkey_verify_set' chk Converge.Full.h0n old pub hash vchSig

theorem cpubkey_verify_strict'' (chk : Bool) (k : CPubKey) (hash : U256) (sig : List UInt8) (ht : UInt8)
    (hv : is_valid_sig_encoding (sig ++ [ht]) = some true) :
    k.Verify chk Ecmult.ecmult hash sig =
      some (match pubkeyParse (k.vch.take k.size) with
        | some P => ecdsaValid P (beNat hash.data) (derR sig) (derS sig)
        | none => false) :=
  cpubkey_verify_strict' chk Converge.Full.h0n k hash sig ht hv

theorem cpubkey_verify_set_strict'' (chk : Bool) (old : CPubKey) (pub : List UInt8) (hash : U256)
    (sig : List UInt8) (ht : UInt8) (hv : is_valid_sig_encoding (sig ++ [ht]) = some true) :
    (old.Set pub).Verify chk Ecmult.ecmult hash sig =
      some (match pubkeyParse pub with
        | some P => ecdsaValid P (beNat hash.data) (derR sig) (derS sig)
        | none => false) :=
  cpubkey_verify_set_strict' chk Converge.Full.h0n old pub hash sig ht hv

theorem verify_schnorr_spec'' (chk : Bool) (hs0 : Libsecp.Sha) (hb0 : hs0.buf.length = 64)
    (keydata msg : U256) (sigbytes : List UInt8) (hsig : sigbytes.length = 64) :
    XOnlyPubKey.VerifySchnorr chk Ecmult.ecmult hs0 keydata msg sigbytes =
      some (bip340Valid keydata.data msg.data sigbytes) :=
  verify_schnorr_spec' chk Converge.Full.h0 hs0 hb0 keydata msg sigbytes hsig

theorem check_taptweak_spec'' (chk : Bool) (tr : TransformType) (hc : TrOK tr) (wbuf hbuf : List UInt8)
    (hw : wbuf.length = 64) (hh : hbuf.length = 64) (keydata internal merkle_root : U256) (parity : Bool) :
    XOnlyPubKey.CheckTapTweak chk Ecmult.ecmult tr wbuf hbuf keydata internal merkle_root parity =
      some (checkTapTweakValid internal.data keydata.data (some merkle_root.data) parity) :=
  check_taptweak_spec' chk Converge.Hd.h0c tr hc wbuf hbuf hw hh keydata internal merkle_root parity

theorem check_taptweak_generic'' (chk : Bool) (wbuf hbuf : List UInt8) (hw : wbuf.length = 64)
    (hh : hbuf.length = 64) (keydata internal merkle_root : U256) (parity : Bool) :
    XOnlyPubKey.CheckTapTweak chk Ecmult.ecmult generic wbuf hbuf keydata internal merkle_root parity =
      some (checkTapTweakValid internal.data keydata.data (some merkle_root.data) parity) :=
  check_taptweak_generic' chk Converge.Hd.h0c wbuf hbuf hw hh keydata internal merkle_root parity

end CoreVerify
