import CoreVerify.Impl
import CoreVerify.Der
import Top.Final
import Top.Schnorr

namespace CoreVerify

open Top Spec Group Scalar Ecmult Core Field

theorem pubkeyParse_ne (b : List UInt8) (P : Pt 7) (h : pubkeyParse b = some P) : P ≠ 0 := by
  cases b with
  | nil => simp [pubkeyParse] at h
  | cons t rest =>
    simp only [pubkeyParse] at h
    split at h
    · exact liftXo_some _ _ P h
    · split at h
      · split at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            intro e
            cases e
          · simp at h
        · simp at h
      · simp at h

theorem save_eq (r s : Sc) : signature_save r s = sigBytes (sval r) (sval s) := by
  simp only [signature_save, sigBytes, scBytes_eq]

theorem take_size_nil (k : CPubKey) (h : ¬ k.size > 0) : k.vch.take k.size = [] := by
  rw [show k.size = 0 by omega, List.take_zero]

theorem cpubkey_verify_spec (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej) (hE : EcmultContract ecm)
    (h0 : H0n) (k : CPubKey) (hash : U256) (vchSig : List UInt8) :
    k.Verify chk ecm hash vchSig =
      some (match pubkeyParse (k.vch.take k.size), parse_der_lax chk (sigInput vchSig) with
        | some P, some (1, r, s) => ecdsaValid P (beNat hash.data) (sval r) (sval s)
        | _, _ => false) := by
  obtain ⟨ret, r, s, hp, h01⟩ := parse_der_lax_total chk (sigInput vchSig)
  obtain ⟨hr, hs⟩ := parse_der_lax_lt chk _ ret r s hp
  by_cases hv : k.size > 0
  · have hiv : k.IsValid = true := by simp [CPubKey.IsValid, hv]
    simp only [CPubKey.Verify, hiv, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [ec_pubkey_parse_spec]
    cases hq : pubkeyParse (k.vch.take k.size) with
    | none => rfl
    | some P =>
      have hP := pubkeyParse_ne _ P hq
      simp only [obind, show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false, hp]
      rcases h01 with rfl | rfl
      · rfl
      · simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
        rw [save_eq, signature_normalize_spec chk true _ _ hr hs, obind]
        simp only [ite_true]
        exact ecdsa_verify_normalized chk ecm hE h0 (sval r) (sval s) hr hs hash.data hash.hlen P hP
  · have hiv : k.IsValid = false := by simp [CPubKey.IsValid, hv]
    simp only [CPubKey.Verify, hiv, Bool.not_false, ite_true, take_size_nil k hv]
    rfl

theorem pubkeyParse_len (b : List UInt8) (P : Pt 7) (h : pubkeyParse b = some P) :
    CPubKey.setLen b ≠ 0 ∧ CPubKey.setLen b = b.length := by
  cases b with
  | nil => simp [pubkeyParse] at h
  | cons t rest =>
    simp only [pubkeyParse] at h
    simp only [CPubKey.setLen, reduceCtorEq, ite_false, List.getD_cons_zero, getLen, List.length_cons]
    split at h
    · rename_i c
      obtain ⟨ht, hl⟩ := c
      simp only [ht, ite_true]
      omega
    · split at h
      · rename_i c0 c
        obtain ⟨ht, hl⟩ := c
        have : ¬ (t = 2 ∨ t = 3) := by
          rcases ht with rfl | rfl | rfl <;> decide
        simp only [this, ht, ite_true, ite_false]
        omega
      · simp at h

theorem set_take (old : CPubKey) (b : List UInt8) (h : CPubKey.setLen b ≠ 0 ∧ CPubKey.setLen b = b.length) :
    (old.Set b).vch.take (old.Set b).size = b := by
  have hb : b ≠ [] := by
    intro e
    simp [e, CPubKey.setLen] at h
  have hs : (old.Set b).vch = b ++ old.vch.drop (CPubKey.setLen b) := by
    simp only [CPubKey.Set, dite_eq_left h]
  have hz : (old.Set b).size = b.length := by
    simp only [CPubKey.size, hs]
    obtain ⟨t, rest, rfl⟩ : ∃ t rest, b = t :: rest := by
      cases b with
      | nil => exact absurd rfl hb
      | cons t rest => exact ⟨t, rest, rfl⟩
    have := h.2
    simp only [CPubKey.setLen, reduceCtorEq, ite_false, List.getD_cons_zero] at this
    simp only [List.cons_append, List.getD_cons_zero]
    exact this
  rw [hz, hs, List.take_left]

theorem set_invalid (old : CPubKey) (b : List UInt8) (h : ¬ (CPubKey.setLen b ≠ 0 ∧ CPubKey.setLen b = b.length)) :
    (old.Set b).size = 0 := by
  simp only [CPubKey.Set, dite_eq_right h, CPubKey.Invalidate, CPubKey.size, List.getD_cons_zero]
  decide

theorem cpubkey_verify_set (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej) (hE : EcmultContract ecm)
    (h0 : H0n) (old : CPubKey) (pub : List UInt8) (hash : U256) (vchSig : List UInt8) :
    (old.Set pub).Verify chk ecm hash vchSig =
      some (match pubkeyParse pub, parse_der_lax chk (sigInput vchSig) with
        | some P, some (1, r, s) => ecdsaValid P (beNat hash.data) (sval r) (sval s)
        | _, _ => false) := by
  rw [cpubkey_verify_spec chk ecm hE h0]
  by_cases h : CPubKey.setLen pub ≠ 0 ∧ CPubKey.setLen pub = pub.length
  · rw [set_take old pub h]
  · have hn : pubkeyParse pub = none := by
      cases hq : pubkeyParse pub with
      | none => rfl
      | some P => exact absurd (pubkeyParse_len pub P hq) h
    rw [hn, set_invalid old pub h, List.take_zero]
    rfl

end CoreVerify
