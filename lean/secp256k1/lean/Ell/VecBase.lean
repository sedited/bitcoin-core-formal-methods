import Ell.ExecEcdh
import Spec.Vec

namespace Spec

def invCheck (l : List (ℕ × ℕ × List (Option ℕ))) : Bool :=
  l.all fun v => (List.range 8).all fun c => xswiftecInvE (v.2.1 % p) (v.1 % p) c == v.2.2.getD c none

def decCheck (l : List (String × ℕ)) : Bool :=
  l.all fun v => xswiftecOE (beNat ((hexv v.1).take 32) % p) (beNat ((hexv v.1).drop 32) % p) == some v.2

def xdhCheck (l : List (String × String × String × Bool × String)) : Bool :=
  l.all fun v => decide (beNat (hexv v.1) < 2 ^ 300) &&
    v2EcdhE (beNat (hexv v.1)) (hexv v.2.2.1) (hexv v.2.1) v.2.2.2.1 == some (hexv v.2.2.2.2)

theorem inv_of_exec (l : List (ℕ × ℕ × List (Option ℕ))) (h : invCheck l = true) :
    ∀ v ∈ l, ∀ c < 8, xswiftecInv (v.2.1 : F) (v.1 : F) c = (v.2.2.getD c none).map (fun r : ℕ => (r : F)) := by
  intro v hv c hc
  have h1 := List.all_eq_true.mp h v hv
  have h2 := List.all_eq_true.mp h1 c (List.mem_range.mpr hc)
  have e : xswiftecInvE (v.2.1 % p) (v.1 % p) c = v.2.2.getD c none := by simpa using h2
  rw [← e, xswiftecInvE_cast, ZMod.natCast_mod, ZMod.natCast_mod]

theorem dec_of_exec (l : List (String × ℕ)) (h : decCheck l = true) :
    ∀ v ∈ l, xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) := by
  intro v hv
  have h1 := List.all_eq_true.mp h v hv
  have e : xswiftecOE (beNat ((hexv v.1).take 32) % p) (beNat ((hexv v.1).drop 32) % p) = some v.2 := by
    simpa using h1
  obtain ⟨X, eX, -, hXF⟩ := xswiftecOE_some _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [e, Option.some.injEq] at eX
  rw [← ZMod.natCast_mod (beNat ((hexv v.1).take 32)), ← ZMod.natCast_mod (beNat ((hexv v.1).drop 32)), ← hXF, eX]

theorem xdh_of_exec (l : List (String × String × String × Bool × String)) (h : xdhCheck l = true) :
    ∀ v ∈ l, v2Ecdh (beNat (hexv v.1)) (hexv v.2.2.1) (hexv v.2.1) v.2.2.2.1 = some (hexv v.2.2.2.2) := by
  intro v hv
  have h1 := List.all_eq_true.mp h v hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  rw [← v2EcdhE_eq _ h1.1, h1.2]

end Spec
