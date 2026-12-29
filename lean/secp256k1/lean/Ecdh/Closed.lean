import Ecdh.Proof
import Converge.Hd.Main
import Converge.Full.Main

namespace Ecdh

open Field Spec Group Scalar MagGen Top Sign Ser Libsecp WeierstrassCurve.Affine

theorem ecdh_spec' (chk : Bool) (P : Pt 7) (hP : P ≠ 0) (scalar : List UInt8) (hs : scalar.length = 32) :
    ecdh chk (ptBytes P) scalar .null =
      some (if 1 ≤ beNat scalar ∧ beNat scalar < n then (1, ecdhSpec (beNat scalar) P) else (0, ecdhSpec 1 P)) :=
  ecdh_spec (h0 := Converge.Hd.h0c) (chk := chk) (P := P) (hP := hP) (scalar := scalar) (hs := hs)

theorem ecdh_spec_default' (chk : Bool) (P : Pt 7) (hP : P ≠ 0) (scalar : List UInt8) (hs : scalar.length = 32) :
    ecdh chk (ptBytes P) scalar ecdh_hash_function_default =
      some (if 1 ≤ beNat scalar ∧ beNat scalar < n then (1, ecdhSpec (beNat scalar) P) else (0, ecdhSpec 1 P)) :=
  ecdh_spec_default (h0 := Converge.Hd.h0c) (chk := chk) (P := P) (hP := hP) (scalar := scalar) (hs := hs)

end Ecdh
