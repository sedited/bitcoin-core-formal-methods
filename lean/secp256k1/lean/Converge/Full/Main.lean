import Converge.Full.Chk
import Rep.Field
import Top.Ecdsa

namespace Converge.Full

open Converge Divsteps Modinv

theorem hyp (M : Int) (hM : 0 < M) : (F M).Hyp :=
  ⟨by show 1 ≤ 2; decide, by show 2 ≤ 2; decide, by show 0 < 14; decide,
    by show (0 : Int) < (aN : Int); decide +kernel, by show (0 : Int) < 1099511627776; decide, hM, trans_all M⟩

theorem conv (MN : Nat) (hpos : 0 < (MN : Int)) (hodd : (MN : Int) % 2 = 1)
    (hfin : finAll 724 2 14 MN aN 1099511627776 YN 724 = true) (hst : startOK 1099511627776 (MN : Int) U0 = true) :
    ∀ x : Nat, x < MN → (vstate (-1) (MN : Int) (x : Int) 724).g = 0 := by
  intro x hx
  have endh : (F (MN : Int)).EndHyp 724 (fun p => (YN p : Int)) :=
    ⟨ybound_all _, fun k hk => fin_sound 724 hfin k hk⟩
  have startF : ∀ y : Int, 0 ≤ y → y < (F (MN : Int)).M → (F (MN : Int)).InSet 0 (F (MN : Int)).M y := by
    intro y hy0 hy1
    show Holds (E (0 % 14)) ((F (MN : Int)).b ^ (0 + 1) * (MN : Int)) ((F (MN : Int)).b ^ (0 + 1) * y)
      ((MN : Int) * (F (MN : Int)).a ^ 0)
    rw [show 0 % 14 = 0 from rfl, e0, pow_one, pow_zero, Int.mul_one]
    exact start_sound hst (by decide) hy0 (by change y < (MN : Int) at hy1; omega)
  unfold vstate
  exact Fam.converge (hyp _ hpos) endh hodd startF (x : Int) (by omega)
    (by show (x : Int) < (MN : Int); exact_mod_cast hx)
    (vinit (-1) (MN : Int) x) rfl rfl rfl

theorem h0 : Spec.H0 := by
  intro x hx
  have hP : Field.P = 115792089237316195423570985008687907853269984665640564039457584007908834671663 := by
    decide +kernel
  rw [hP] at hx ⊢
  exact conv _ (by decide +kernel) (by decide +kernel) finP startP x hx

theorem h0n : Top.H0n := by
  intro x hx
  have hN : Scalar.N = 115792089237316195423570985008687907852837564279074904382605163141518161494337 := rfl
  rw [hN] at hx ⊢
  exact conv _ (by decide +kernel) (by decide +kernel) finN startN x hx

end Converge.Full
