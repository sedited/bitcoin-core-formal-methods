import Spec.Curve

namespace Spec

abbrev EP := Option (ℕ × ℕ)

def egcdAux (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s0, _ => s0
  | f + 1, r0, r1, s0, s1 =>
    if r1 = 0 then s0 else egcdAux q f r1 (r0 % r1) s1 ((s0 + q - r0 / r1 * s1 % q) % q)

def invMod (q a : ℕ) : ℕ :=
  let c := egcdAux q 1000 q (a % q) 0 1
  if c * a % q = 1 then c else Prime.powMod a (q - 2) q

def Rep {b : F} : EP → Pt b → Prop
  | none, P => P = 0
  | some (x, y), P => x < p ∧ y < p ∧ ∃ h, P = .some (x : F) (y : F) h

theorem invMod_eq (q a : ℕ) [Fact q.Prime] (hq2 : 2 < q) (hq3 : q < 2 ^ 300) : ((invMod q a : ℕ) : ZMod q) = (a : ZMod q)⁻¹ := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  unfold invMod
  simp only
  split
  · rename_i h
    have h1 : ((egcdAux q 1000 q (a % q) 0 1 * a : ℕ) : ZMod q) = 1 := by
      rw [← ZMod.natCast_mod, h]; simp
    push_cast at h1
    by_cases ha : (a : ZMod q) = 0
    · rw [ha, mul_zero] at h1; exact absurd h1 zero_ne_one
    · exact eq_inv_of_mul_eq_one_left h1
  · rw [Prime.powMod_spec _ _ _ (by omega), ZMod.natCast_mod]
    push_cast
    by_cases ha : (a : ZMod q) = 0
    · rw [ha, inv_zero, zero_pow (by omega)]
    · have h := ZMod.pow_card_sub_one_eq_one ha
      have e : q - 1 = (q - 2) + 1 := by omega
      rw [e, pow_succ] at h
      exact eq_inv_of_mul_eq_one_left h

end Spec
