import Wnaf.Step

namespace Wnaf

open Scalar Modinv

theorem loop_spec (chk : Bool) (len w v : Nat) (s : Sc) (sign : Int) (C : Ctx len w v s) :
    ∀ (fuel : Nat) (st : WSt), Inv len w v sign st → (len : Int) - st.bit < fuel →
      (st.bit = len → st.carry = 0) →
      ∃ st', wloop chk len w s sign fuel st = some st' ∧ Inv len w v sign st' ∧
        st'.bit = len ∧ st'.carry = 0 := by
  intro fuel
  induction fuel with
  | zero => intro st hI hf _; have := hI.bitle; omega
  | succ fuel ih =>
    intro st hI hf hend
    simp only [wloop]
    by_cases hb : st.bit < len
    · simp only [hb, ite_true, Option.bind_eq_bind]
      obtain ⟨st', h1, h2, h3, h4⟩ : ∃ st', wbody chk len w s sign st = some st' ∧ Inv len w v sign st' ∧
          st.bit < st'.bit ∧ (st'.bit = len → st'.carry = 0) := by
        by_cases hc : ((v / 2 ^ st.bit.toNat % 2 : Nat) : Int) = st.carry
        · exact step_skip chk len w v s sign st C hI hb hc
        · exact step_digit chk len w v s sign st C hI hb hc
      rw [h1, Option.bind_some]
      exact ih st' h2 (by omega) h4
    · simp only [hb, ite_false]
      have he : st.bit = len := by have := hI.bitle; omega
      exact ⟨st, rfl, hI, he, hend he⟩

theorem init_inv (len w v : Nat) (sign : Int) (hs : sign = 1 ∨ sign = -1) (a : Nat → Int)
    (hz : ∀ j : Nat, (j : Int) < len → a j = 0) :
    Inv len w v sign ⟨a, 0, 0, -1⟩ := {
  sign1 := hs
  bit0 := Int.le_refl _
  bitle := by dsimp only; omega
  carry01 := Or.inl rfl
  recon := by simp [wsum]
  zeros := fun i _ h => hz i h
  digits := fun i h _ => by simp at h; omega
  spaced := fun i j _ hj _ _ => by simp at hj; omega
  gap := fun i h _ => by simp at h; omega
  lastlt := by dsimp only; omega
  lastm := Int.le_refl _
  lastnz := fun h => absurd h (by dsimp only; omega)
  above := fun i _ h => hz i h }

end Wnaf
