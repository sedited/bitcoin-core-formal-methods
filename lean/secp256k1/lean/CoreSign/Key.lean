import CoreSign.Schnorr

namespace CoreSign

open Field Spec Group Scalar MagGen Top Sign Ser CoreVerify Core

theorem ckey_check_spec (chk : Bool) (vch : List UInt8) (hk : vch.length = 32) :
    CKey.Check chk vch = some (decide (1 ≤ beNat vch ∧ beNat vch < n)) := by
  unfold CKey.Check
  rw [ec_seckey_verify_spec chk vch hk, obind]
  by_cases h : 1 ≤ beNat vch ∧ beNat vch < n
  · simp [h]
  · simp [h]

theorem ckey_set_spec (chk : Bool) (key : CKey) (vch : List UInt8) (c : Bool) :
    CKey.Set chk key vch c =
      some (if vch.length = 32 ∧ 1 ≤ beNat vch ∧ beNat vch < n then ⟨some vch, c⟩ else ⟨none, key.compressed⟩) := by
  unfold CKey.Set
  by_cases hl : vch.length = 32
  · simp only [hl, ne_eq, not_true_eq_false, ite_false, true_and]
    rw [ckey_check_spec chk vch hl, obind]
    by_cases h : 1 ≤ beNat vch ∧ beNat vch < n
    · simp [h]
    · simp [h]
  · simp [hl]

theorem ckey_set_valid (chk : Bool) (key : CKey) (vch : List UInt8) (c : Bool) :
    (CKey.Set chk key vch c).map CKey.IsValid = some (decide (vch.length = 32 ∧ 1 ≤ beNat vch ∧ beNat vch < n)) := by
  rw [ckey_set_spec]
  by_cases h : vch.length = 32 ∧ 1 ≤ beNat vch ∧ beNat vch < n
  · simp [h, CKey.IsValid]
  · simp only [Option.map_some, ite_eq_right h, CKey.IsValid, Option.isSome_none]
    simp [h]

theorem ckey_set_some (chk : Bool) (key k : CKey) (vch : List UInt8) (c : Bool) (h : CKey.Set chk key vch c = some k)
    (hv : k.IsValid = true) :
    k = ⟨some vch, c⟩ ∧ vch.length = 32 ∧ 1 ≤ beNat vch ∧ beNat vch < n := by
  rw [ckey_set_spec, Option.some.injEq] at h
  by_cases hc : vch.length = 32 ∧ 1 ≤ beNat vch ∧ beNat vch < n
  · rw [ite_eq_left hc] at h
    exact ⟨h.symm, hc⟩
  · rw [ite_eq_right hc] at h
    subst h
    exact absurd hv (by simp [CKey.IsValid])

theorem keypair_assign_spec (self other : Option (List UInt8)) : KeyPair.assign self other = other := by
  cases self <;> cases other <;> rfl

theorem keypair_copy_spec (other : Option (List UInt8)) : KeyPair.copy other = other :=
  keypair_assign_spec _ _

theorem keypair_move_spec (other : Option (List UInt8)) : KeyPair.move other = (other, KeyPair.default) := rfl

theorem keypair_moveassign_spec (self other : Option (List UInt8)) :
    KeyPair.moveAssign self other = (other, KeyPair.default) := by
  cases self <;> rfl

theorem keypair_default_sign (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (hash aux : List UInt8) :
    KeyPair.SignSchnorr chk ctx ecm KeyPair.default hash aux = some (false, none) := rfl

theorem keypair_assign_sign (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (self other : Option (List UInt8))
    (hash aux : List UInt8) :
    KeyPair.SignSchnorr chk ctx ecm (KeyPair.assign self other) hash aux = KeyPair.SignSchnorr chk ctx ecm other hash aux := by
  rw [keypair_assign_spec]

theorem keypair_assign_empty_sign (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (self : Option (List UInt8))
    (hash aux : List UInt8) :
    KeyPair.SignSchnorr chk ctx ecm (KeyPair.assign self KeyPair.default) hash aux = some (false, none) := by
  rw [keypair_assign_spec]; rfl

theorem keypair_copy_sign (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (other : Option (List UInt8)) (hash aux : List UInt8) :
    KeyPair.SignSchnorr chk ctx ecm (KeyPair.copy other) hash aux = KeyPair.SignSchnorr chk ctx ecm other hash aux := by
  rw [keypair_copy_spec]

theorem keypair_move_sign (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (other : Option (List UInt8)) (hash aux : List UInt8) :
    KeyPair.SignSchnorr chk ctx ecm (KeyPair.move other).1 hash aux = KeyPair.SignSchnorr chk ctx ecm other hash aux ∧
      KeyPair.SignSchnorr chk ctx ecm (KeyPair.move other).2 hash aux = some (false, none) := ⟨rfl, rfl⟩

theorem keypair_moveassign_sign (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (self other : Option (List UInt8))
    (hash aux : List UInt8) :
    KeyPair.SignSchnorr chk ctx ecm (KeyPair.moveAssign self other).1 hash aux =
        KeyPair.SignSchnorr chk ctx ecm other hash aux ∧
      KeyPair.SignSchnorr chk ctx ecm (KeyPair.moveAssign self other).2 hash aux = some (false, none) := by
  rw [keypair_moveassign_spec]; exact ⟨rfl, rfl⟩

theorem computekeypair_copy_sign (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (wbuf hbuf : List UInt8) (key : CKey)
    (hash : List UInt8) (mr : Option (List UInt8)) (aux : List UInt8) :
    (CKey.ComputeKeyPair chk ctx ecm wbuf hbuf key mr >>= fun kp =>
      KeyPair.SignSchnorr chk ctx ecm (KeyPair.copy kp) hash aux) =
      CKey.SignSchnorr chk ctx ecm wbuf hbuf key hash mr aux := by
  simp only [keypair_copy_spec]
  rfl

theorem computekeypair_assign_sign (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (wbuf hbuf : List UInt8) (key : CKey)
    (self : Option (List UInt8)) (hash : List UInt8) (mr : Option (List UInt8)) (aux : List UInt8) :
    (CKey.ComputeKeyPair chk ctx ecm wbuf hbuf key mr >>= fun kp =>
      KeyPair.SignSchnorr chk ctx ecm (KeyPair.assign self kp) hash aux) =
      CKey.SignSchnorr chk ctx ecm wbuf hbuf key hash mr aux := by
  simp only [keypair_assign_spec]
  rfl

end CoreSign
