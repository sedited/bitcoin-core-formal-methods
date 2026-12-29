import Wnaf.Impl
import Wnaf.Arith
import Scalar.Ops3

namespace Wnaf

open Scalar Modinv

theorem i32_ok' (x : Int) (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : i32 x = some x := by
  unfold i32; rw [ite_eq_left ⟨h1, h2⟩]

theorem init_spec (len : Int) (hl0 : 0 ≤ len) (hl : len ≤ 256) :
    ∀ (fuel : Nat) (k : Int) (a : Nat → Int), 0 ≤ k → k ≤ len → len - k < fuel →
      ∃ r, init_loop len a fuel k = some r ∧ (∀ j : Nat, k ≤ j → (j : Int) < len → r j = 0) ∧
        (∀ j : Nat, (j : Int) < k → r j = a j) := by
  intro fuel
  induction fuel with
  | zero => intro k a _ _ h; omega
  | succ fuel ih =>
    intro k a hk0 hkl hf
    simp only [init_loop]
    by_cases hk : k < len
    · simp only [hk, ite_true, wset, show 0 ≤ k ∧ k < len from ⟨hk0, hk⟩, and_self, ite_true, Option.bind_eq_bind,
        Option.bind_some]
      rw [i32_ok' _ (by omega) (by omega), Option.bind_some]
      obtain ⟨r, hr, hz, hp⟩ := ih (k + 1) _ (by omega) (by omega) (by omega)
      refine ⟨r, hr, ?_, ?_⟩
      · intro j h1 h2
        rcases Int.lt_or_le (j : Int) (k + 1) with h | h
        · have hjk : j = k.toNat := by omega
          rw [hp j h]; simp [hjk]
        · exact hz j h h2
      · intro j h
        rw [hp j (by omega)]
        have : j ≠ k.toNat := by omega
        simp [this]
    · simp only [hk, ite_false]
      exact ⟨a, rfl, fun j h1 h2 => by omega, fun _ _ => rfl⟩

theorem init_zero (len : Int) (a : Nat → Int) (hl0 : 0 ≤ len) (hl : len ≤ 256) :
    ∃ r, init_loop len a (len.toNat + 1) 0 = some r ∧ ∀ j : Nat, (j : Int) < len → r j = 0 := by
  obtain ⟨r, hr, hz, _⟩ := init_spec len hl0 hl (len.toNat + 1) 0 a (by decide) hl0 (by omega)
  exact ⟨r, hr, fun j h => hz j (by omega) h⟩

theorem verify_tail_ok (chk : Bool) (s : Sc) (hs : sval s < N) (len : Nat) (hfit : sval s < 2 ^ len) :
    ∀ (fuel : Nat) (vb : Int), (len : Int) ≤ vb → vb ≤ 256 → 256 - vb < fuel → verify_tail chk s fuel vb = some () := by
  intro fuel
  induction fuel with
  | zero => intro vb _ _ h; omega
  | succ fuel ih =>
    intro vb hvb hv2 hf
    simp only [verify_tail]
    by_cases h : vb < 256
    · simp only [h, ite_true]
      have hu : (UInt32.ofInt vb).toNat = vb.toNat := u32_ofInt vb (by omega) (by omega)
      obtain ⟨x, hx, ex⟩ := get_bits_limb32_spec chk s (UInt32.ofInt vb) 1 hs (by decide) (by decide)
        (by rw [hu]; simp; omega) (by rw [hu]; simp)
      have hz : x.toNat = 0 := by
        rw [ex, hu]
        have hlt : sval s < 2 ^ vb.toNat :=
          Nat.lt_of_lt_of_le hfit (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.div_eq_of_lt hlt]; simp
      have hx0 : (x == 0) = true := by
        rw [beq_iff_eq]; exact UInt32.toNat_inj.mp (by rw [hz]; rfl)
      simp only [hx, Option.bind_eq_bind, Option.bind_some, hx0, vcheck]
      simp
      exact ih (vb + 1) (by omega) (by omega) (by omega)
    · simp only [h, ite_false]

end Wnaf
