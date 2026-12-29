import MagGen.GenRep
import Mathlib.Tactic.Module

namespace MagGen

open Spec WeierstrassCurve.Affine Ecmult

theorem genHeads_ne : genHeads ≠ [] := by
  intro e; have := genHeads_len; rw [e] at this; simp at this

noncomputable def Q0 : Pt 7 := Classical.choose (dblChain6_head genHeads genHeads_chain genHeads_ne)

theorem Q0_rep : Ecmult.Rep (genHeads.headD (0, 0)) Q0 :=
  Classical.choose_spec (dblChain6_head genHeads genHeads_chain genHeads_ne)

noncomputable def Hpt : Pt 7 := -(Q0 + (31 : ℕ) • G)

theorem heads_rep (b : ℕ) (hb : b < 43) : Ecmult.Rep ((genTab.getD b []).headD (0, 0)) ((64 ^ b : ℕ) • Q0) := by
  rw [← genHeads_get b hb]
  have hq : Ecmult.Rep (genHeads.headD (0, 0)) Q0 := Q0_rep
  exact dblChain6_rep genHeads Q0 genHeads_chain hq b (by rw [genHeads_len]; exact hb)

theorem block_rep (b : ℕ) (hb : b < 43) (i : ℕ) (hi : i < 32) :
    Ecmult.Rep ((genTab.getD b []).getD i (0, 0)) ((64 ^ b : ℕ) • Q0 + i • ((2 ^ (6 * b) : ℕ) • G)) := by
  have hl := genTab_len32 b hb
  have hc := genTab_chain b hb
  have hh := heads_rep b hb
  obtain ⟨a, rest, e⟩ : ∃ a rest, genTab.getD b [] = a :: rest := by
    cases h : genTab.getD b [] with
    | nil => rw [h] at hl; simp at hl
    | cons a rest => exact ⟨a, rest, rfl⟩
  rw [e] at hl hc hh ⊢
  simp only [List.head!_cons, List.tail_cons, List.headD_cons] at hc hh
  cases i with
  | zero => simpa using hh
  | succ j =>
    have hj : j < rest.length := by simp at hl; omega
    have := chain_rep _ _ (genD_rep b hb) rest a _ hc hh j hj
    rw [show (a :: rest).getD (j + 1) (0, 0) = rest[j] by simp [List.getD_eq_getElem?_getD, hj]]
    exact this

theorem two_H : Hpt + Hpt = G := by
  have h31 := block_rep 0 (by decide) 31 (by decide)
  simp only [pow_zero, one_smul, mul_zero] at h31
  have hn := neg_rep h31
  have hd := dbl_step _ _ _ hn genH_dbl
  exact rep_unique hd G_rep

theorem genTab_rep (b : ℕ) (hb : b < 43) (i : ℕ) (hi : i < 32) :
    Ecmult.Rep ((genTab.getD b []).getD i (0, 0)) ((((2 * i : ℤ) - 63) * 2 ^ (6 * b)) • Hpt) := by
  have h := block_rep b hb i hi
  convert h using 1
  have hQ : Q0 = -Hpt - (31 : ℕ) • G := by simp only [Hpt]; abel
  have hG : G = (2 : ℤ) • Hpt := by rw [two_zsmul, two_H]
  rw [hQ, hG, show (64 : ℕ) ^ b = 2 ^ (6 * b) by rw [pow_mul]; norm_num]
  module

end MagGen
