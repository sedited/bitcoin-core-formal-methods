import Ser.Tweak
import Converge.Hd.Main
import Ecmult.Correct

namespace Ser

open Field Scalar Top Spec Group Sign Ecmult WeierstrassCurve.Affine

theorem ec_pubkey_tweak_add_spec' (chk : Bool) (P : Pt 7)
    (hP : P ≠ 0) (tweak32 : List UInt8) (ht : tweak32.length = 32) :
    ec_pubkey_tweak_add chk Ecmult.ecmult (ptBytes P) tweak32 =
      some (if beNat tweak32 < n ∧ P + beNat tweak32 • G ≠ 0 then (1, ptBytes (P + beNat tweak32 • G))
        else (0, zeros64)) :=
  ec_pubkey_tweak_add_spec (h0 := Converge.Hd.h0c) (chk := chk) (ecm := Ecmult.ecmult)
    (hE := Ecmult.ecmult_contract) (P := P) (hP := hP) (tweak32 := tweak32) (ht := ht)

theorem keypair_xonly_tweak_add_spec' (chk : Bool)
    (seckey tweak32 : List UInt8) (hk : seckey.length = 32) (ht : tweak32.length = 32)
    (hv : 1 ≤ beNat seckey ∧ beNat seckey < n) :
    keypair_xonly_tweak_add chk Ecmult.ecmult (seckey ++ ptBytes (beNat seckey • G)) tweak32 =
      some (if beNat tweak32 < n ∧ (evenKey (beNat seckey) + beNat tweak32) % n ≠ 0 then
        (1, be32 ((evenKey (beNat seckey) + beNat tweak32) % n) ++
          ptBytes (((evenKey (beNat seckey) + beNat tweak32) % n) • G))
      else (0, zeros96)) :=
  keypair_xonly_tweak_add_spec (chk := chk) (ecm := Ecmult.ecmult) (hE := Ecmult.ecmult_contract)
    (h0 := Converge.Hd.h0c) (seckey := seckey) (tweak32 := tweak32) (hk := hk) (ht := ht) (hv := hv)

end Ser
