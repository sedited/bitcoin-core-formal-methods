import Ell.Exec
import Ell.Decode

namespace Spec

def ecdhXE (theirs : List UInt8) (d : ℕ) : Option (List UInt8) :=
  match xswiftecOE (beNat (theirs.take 32) % p) (beNat (theirs.drop 32) % p) with
  | none => none
  | some X =>
    match liftXoE X false with
    | none => none
    | some e =>
      match toAff (smulJ d (ofAff (some e))) with
      | none => none
      | some (x, _) => some (be32 x)

def v2EcdhE (d : ℕ) (theirs ours : List UInt8) (initiating : Bool) : Option (List UInt8) :=
  (ecdhXE theirs d).map fun x32 =>
    if initiating then taggedHash bip324Tag (ours ++ theirs ++ x32) else taggedHash bip324Tag (theirs ++ ours ++ x32)

theorem xswiftecOE_some (u t : ℕ) (hu : u < p) (ht : t < p) :
    ∃ X, xswiftecOE u t = some X ∧ X < p ∧ (X : F) = xswiftec (u : F) (t : F) := by
  have e := xswiftecOE_cast u t hu ht
  rw [xswiftecO_eq] at e
  rcases h : xswiftecOE u t with _ | X
  · rw [h] at e; cases e
  · rw [h, Option.map_some, Option.some.injEq] at e
    refine ⟨X, rfl, xswiftecOE_lt u t X h, ?_⟩
    rw [e, xswiftec_eq]

theorem ecdhXE_eq (theirs : List UInt8) (d : ℕ) (hd : d < 2 ^ 300) :
    ecdhXE theirs d = ellswiftEcdhXonly theirs d := by
  obtain ⟨X, eX, hXl, hXF⟩ := xswiftecOE_some (beNat (theirs.take 32) % p) (beNat (theirs.drop 32) % p)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [ZMod.natCast_mod, ZMod.natCast_mod] at hXF
  unfold ecdhXE ellswiftEcdhXonly
  rw [eX, ← hXF, val_cast hXl]
  simp only []
  have hrep := liftXoE_rep X false
  unfold liftX
  generalize liftXoE X false = e at hrep ⊢
  generalize liftXo X false = P at hrep ⊢
  rcases e with _ | e <;> rcases P with _ | P
  · rfl
  · exact absurd hrep (by simp [ORep])
  · exact absurd hrep (by simp [ORep])
  · simp only [ORep] at hrep
    have hR := toAff_rep _ _ (smulJ_rep d _ P (ofAff_rep _ _ hrep) hd)
    simp only []
    generalize toAff (smulJ d (ofAff (some e))) = r at hR ⊢
    rcases r with _ | ⟨x, y⟩
    · simp only [Rep] at hR
      rw [hR]
    · obtain ⟨hx, -, hh, hQ⟩ := hR
      rw [hQ]
      simp only [val_cast hx]

theorem v2EcdhE_eq (d : ℕ) (hd : d < 2 ^ 300) (theirs ours : List UInt8) (initiating : Bool) :
    v2EcdhE d theirs ours initiating = v2Ecdh d theirs ours initiating := by
  unfold v2EcdhE v2Ecdh
  rw [ecdhXE_eq theirs d hd]
  cases ellswiftEcdhXonly theirs d <;> rfl

end Spec
