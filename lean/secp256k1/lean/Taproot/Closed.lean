import Taproot.Spec
import Converge.Hd.Main
import Ecmult.Correct

namespace Taproot

open Field Spec Group Scalar Top Sign Ser CoreVerify CoreSha

theorem xonly_pubkey_tweak_add_spec'' (chk : Bool) (P : Pt 7) (hP : P ≠ 0) (tweak32 : List UInt8)
    (ht : tweak32.length = 32) :
    xonly_pubkey_tweak_add chk Ecmult.ecmult (ptBytes P) tweak32 =
      some (if beNat tweak32 < n ∧ P + beNat tweak32 • G ≠ 0 then (1, ptBytes (P + beNat tweak32 • G))
        else (0, zeros64)) :=
  xonly_pubkey_tweak_add_spec chk Ecmult.ecmult Ecmult.ecmult_contract Converge.Hd.h0c P hP tweak32 ht

theorem xonly_parse_tweak_add'' (chk : Bool) (input32 tweak32 : List UInt8) (hl : input32.length = 32)
    (ht : tweak32.length = 32) (P : Pt 7) (hq : liftX (beNat input32) = some P) :
    xonly_pubkey_parse chk input32 = some (1, ptBytes P) ∧
      xonly_pubkey_tweak_add chk Ecmult.ecmult (ptBytes P) tweak32 =
        some (if beNat tweak32 < n ∧ P + beNat tweak32 • G ≠ 0 then (1, ptBytes (P + beNat tweak32 • G))
          else (0, zeros64)) := by
  refine ⟨?_, xonly_pubkey_tweak_add_spec'' chk P (liftXo_some _ _ P hq) tweak32 ht⟩
  rw [xonly_pubkey_parse_spec chk input32 hl, hq]

theorem create_taptweak_spec'' (chk : Bool) (tr : TransformType) (hc : TrOK tr) (wbuf hbuf : List UInt8)
    (hw : wbuf.length = 64) (hh : hbuf.length = 64) (keydata : U256) (merkle_root : Option U256) :
    XOnlyPubKey.CreateTapTweak chk Ecmult.ecmult tr wbuf hbuf keydata merkle_root =
      some ((tapOutput keydata.data (merkle_root.map U256.data)).map fun Q => (xOnly Q, decide (yPar Q = 1))) :=
  create_taptweak_spec chk Ecmult.ecmult Ecmult.ecmult_contract Converge.Hd.h0c tr hc wbuf hbuf hw hh keydata
    merkle_root

theorem create_taptweak_generic'' (chk : Bool) (wbuf hbuf : List UInt8) (hw : wbuf.length = 64)
    (hh : hbuf.length = 64) (keydata : U256) (merkle_root : Option U256) :
    XOnlyPubKey.CreateTapTweak chk Ecmult.ecmult generic wbuf hbuf keydata merkle_root =
      some ((tapOutput keydata.data (merkle_root.map U256.data)).map fun Q => (xOnly Q, decide (yPar Q = 1))) :=
  create_taptweak_spec'' chk generic generic_ok wbuf hbuf hw hh keydata merkle_root

theorem create_check_taptweak'' (chk : Bool) (tr : TransformType) (hc : TrOK tr) (wbuf hbuf : List UInt8)
    (hw : wbuf.length = 64) (hh : hbuf.length = 64) (keydata merkle_root Q : U256) (parity : Bool)
    (h : XOnlyPubKey.CreateTapTweak chk Ecmult.ecmult tr wbuf hbuf keydata (some merkle_root) =
      some (some (Q.data, parity))) :
    CoreVerify.XOnlyPubKey.CheckTapTweak chk Ecmult.ecmult tr wbuf hbuf Q keydata merkle_root parity = some true :=
  create_check_taptweak chk Ecmult.ecmult Ecmult.ecmult_contract Converge.Hd.h0c tr hc wbuf hbuf hw hh keydata
    merkle_root Q parity h

theorem create_check_taptweak_generic'' (chk : Bool) (wbuf hbuf : List UInt8) (hw : wbuf.length = 64)
    (hh : hbuf.length = 64) (keydata merkle_root Q : U256) (parity : Bool)
    (h : XOnlyPubKey.CreateTapTweak chk Ecmult.ecmult generic wbuf hbuf keydata (some merkle_root) =
      some (some (Q.data, parity))) :
    CoreVerify.XOnlyPubKey.CheckTapTweak chk Ecmult.ecmult generic wbuf hbuf Q keydata merkle_root parity =
      some true :=
  create_check_taptweak'' chk generic generic_ok wbuf hbuf hw hh keydata merkle_root Q parity h

end Taproot
