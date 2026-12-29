import Top.Ecdsa

namespace Top

open Spec Group Scalar Ecmult

theorem normS_lt (s : ℕ) (hs : s < n) : normS s < n := by
  unfold normS
  split <;> omega

theorem ecdsa_verify_normalized (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej) (hE : EcmultContract ecm)
    (h0 : H0n) (r s : ℕ) (hr : r < n) (hs : s < n) (msg32 : List UInt8) (hm : msg32.length = 32) (P : Pt 7)
    (hP : P ≠ 0) :
    ecdsa_verify chk ecm (sigBytes r (normS s)) msg32 (ptBytes P) = some (ecdsaValid P (beNat msg32) r s) := by
  rw [ecdsa_verify_spec chk ecm hE h0 r (normS s) hr (normS_lt s hs) msg32 hm P hP, ecdsa_normalize]

end Top
