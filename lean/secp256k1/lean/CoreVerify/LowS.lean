import CoreVerify.Ecdsa

namespace CoreVerify

open Top Spec Group Scalar Core Field

theorem checklows_spec (chk : Bool) (vchSig : List UInt8) :
    CPubKey.CheckLowS chk vchSig =
      some (match parse_der_lax chk (sigInput vchSig) with
        | some (1, _, s) => decide (sval s ≤ n / 2)
        | _ => false) := by
  obtain ⟨ret, r, s, hp, h01⟩ := parse_der_lax_total chk (sigInput vchSig)
  obtain ⟨hr, hs⟩ := parse_der_lax_lt chk _ ret r s hp
  unfold CPubKey.CheckLowS
  rw [hp, obind]
  rcases h01 with rfl | rfl
  · rfl
  · simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
    rw [save_eq, signature_normalize_spec chk false _ _ hr hs, obind]
    by_cases h : n / 2 < sval s
    · simp [h]
    · simp [h]; omega

theorem checklows_strict (chk : Bool) (sig : List UInt8) (ht : UInt8)
    (hv : is_valid_sig_encoding (sig ++ [ht]) = some true) :
    CPubKey.CheckLowS chk sig = some (decide (¬ (derR sig < n ∧ n / 2 < derS sig ∧ derS sig < n))) := by
  rw [checklows_spec]
  obtain ⟨r, s, hp, hrs⟩ := strict_lax chk sig ht hv
  rw [hp]
  show some (decide (sval s ≤ n / 2)) = _
  have hN : N = n := rfl
  by_cases c : derR sig < N ∧ derS sig < N
  · rw [ite_eq_left c] at hrs
    rw [hrs.2]
    simp only [Option.some.injEq, decide_eq_decide]
    omega
  · rw [ite_eq_right c] at hrs
    rw [hrs.2]
    simp only [Option.some.injEq, decide_eq_decide]
    omega

end CoreVerify
