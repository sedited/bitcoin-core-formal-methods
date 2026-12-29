import CoreVerify.Ecdsa

namespace CoreVerify

open Top Spec Group Scalar Ecmult Core Field

theorem cpubkey_verify_strict (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej) (hE : EcmultContract ecm)
    (h0 : H0n) (k : CPubKey) (hash : U256) (sig : List UInt8) (ht : UInt8)
    (hv : is_valid_sig_encoding (sig ++ [ht]) = some true) :
    k.Verify chk ecm hash sig =
      some (match pubkeyParse (k.vch.take k.size) with
        | some P => ecdsaValid P (beNat hash.data) (derR sig) (derS sig)
        | none => false) := by
  rw [cpubkey_verify_spec chk ecm hE h0]
  obtain ⟨r, s, hp, hrs⟩ := strict_lax chk sig ht hv
  rw [hp]
  cases pubkeyParse (k.vch.take k.size) with
  | none => rfl
  | some P =>
    simp only
    by_cases c : derR sig < N ∧ derS sig < N
    · rw [ite_eq_left c] at hrs
      rw [hrs.1, hrs.2]
    · rw [ite_eq_right c] at hrs
      rw [hrs.1, hrs.2]
      have hN : N = n := rfl
      unfold ecdsaValid
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem cpubkey_verify_set_strict (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej) (hE : EcmultContract ecm)
    (h0 : H0n) (old : CPubKey) (pub : List UInt8) (hash : U256) (sig : List UInt8) (ht : UInt8)
    (hv : is_valid_sig_encoding (sig ++ [ht]) = some true) :
    (old.Set pub).Verify chk ecm hash sig =
      some (match pubkeyParse pub with
        | some P => ecdsaValid P (beNat hash.data) (derR sig) (derS sig)
        | none => false) := by
  rw [cpubkey_verify_strict chk ecm hE h0 _ hash sig ht hv]
  by_cases h : CPubKey.setLen pub ≠ 0 ∧ CPubKey.setLen pub = pub.length
  · rw [set_take old pub h]
  · have hn : pubkeyParse pub = none := by
      cases hq : pubkeyParse pub with
      | none => rfl
      | some P => exact absurd (pubkeyParse_len pub P hq) h
    rw [hn, set_invalid old pub h, List.take_zero]
    rfl

end CoreVerify
