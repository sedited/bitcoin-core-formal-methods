import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Cycle.Type
import SecpOrder.Count
import SecpOrder.Torsion
import SecpOrder.ExecSpec
import SecpOrder.NG

namespace SecpOrder

open Spec (p n Gx Gy G Eb Pt p_prime n_prime seven_ne two_ne)

open WeierstrassCurve WeierstrassCurve.Affine

theorem G_ne_zero : G ≠ 0 := by
  unfold G Spec.mk
  exact Point.some_ne_zero _

theorem n_smul_G : n • G = 0 := by
  have hR : Red (some (Gx, Gy)) := by
    intro a b e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.1, ← e.2]
    exact ⟨Gx_lt, Gy_lt⟩
  have h := (mulN_spec 256 n (some (Gx, Gy)) G hR rfl (by decide +kernel)).2
  rw [mulN_n_G] at h
  exact toOpt_eq_none.mp h.symm

instance : Fact n.Prime := ⟨n_prime⟩

theorem addOrderOf_G : addOrderOf G = n := by
  rcases (Nat.dvd_prime n_prime).mp (addOrderOf_dvd_of_nsmul_eq_zero n_smul_G) with h | h
  · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h) G_ne_zero
  · exact h

theorem n_dvd_card : n ∣ Nat.card (Pt 7) := addOrderOf_G ▸ addOrderOf_dvd_natCard G

theorem card_not_even : ¬ 2 ∣ Nat.card (Pt 7) := by
  intro h
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' 2 h
  have h2 : 2 • x = 0 := hx ▸ addOrderOf_nsmul_eq_zero x
  rw [no_two_torsion x h2, addOrderOf_zero] at hx
  omega

theorem card_points_eq_n : Nat.card (Pt 7) = n := by
  obtain ⟨m, hm⟩ := n_dvd_card
  have hle := card_points_le
  have hpos : 0 < Nat.card (Pt 7) := Nat.card_pos
  have h3 : 2 * p + 1 < 3 * n := by decide +kernel
  rw [hm] at hle hpos
  have hm3 : m < 3 := by
    by_contra hc
    have : n * 3 ≤ n * m := Nat.mul_le_mul_left n (by omega)
    omega
  interval_cases m
  · simp at hpos
  · simpa using hm
  · exact absurd ⟨n, by rw [hm, mul_comm]⟩ card_not_even

theorem isAddCyclic_points : IsAddCyclic (Pt 7) :=
  isAddCyclic_of_addOrderOf_eq_card G (addOrderOf_G.trans card_points_eq_n.symm)

theorem zmultiples_G_eq_top : AddSubgroup.zmultiples G = ⊤ :=
  AddSubgroup.eq_top_of_card_eq _ (by rw [Nat.card_zmultiples, addOrderOf_G, card_points_eq_n])

theorem exists_nsmul_G_lt (P : Pt 7) : ∃ k < n, P = k • G := by
  have hP : P ∈ AddSubgroup.zmultiples G := zmultiples_G_eq_top ▸ AddSubgroup.mem_top P
  rw [← mem_multiples_iff_mem_zmultiples] at hP
  obtain ⟨k, hk⟩ := (AddSubmonoid.mem_multiples_iff _ _).mp hP
  refine ⟨k % n, Nat.mod_lt _ n_prime.pos, ?_⟩
  rw [← addOrderOf_G, mod_addOrderOf_nsmul, hk]

theorem exists_nsmul_G (P : Pt 7) : ∃ k : ℕ, P = k • G :=
  (exists_nsmul_G_lt P).imp fun _ h => h.2

theorem n_smul_eq_zero (P : Pt 7) : n • P = 0 := by
  rw [← card_points_eq_n]
  exact card_nsmul_eq_zero'

end SecpOrder
