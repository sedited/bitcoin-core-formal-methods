import Ecmult.G128
import MagGen.GenCk0
import MagGen.GenCk1
import MagGen.GenCk2
import MagGen.GenCk3
import MagGen.GenCkH

namespace MagGen

open Spec WeierstrassCurve.Affine Ecmult

theorem genTab_chain (b : ℕ) (hb : b < 43) :
    GTable.chainOk (genD.getD b (0, 0)) (genTab.getD b []).head! (genTab.getD b []).tail = true := by
  interval_cases b
  exacts [genT0_chain, genT1_chain, genT2_chain, genT3_chain, genT4_chain, genT5_chain, genT6_chain, genT7_chain, genT8_chain, genT9_chain, genT10_chain, genT11_chain, genT12_chain, genT13_chain, genT14_chain, genT15_chain, genT16_chain, genT17_chain, genT18_chain, genT19_chain, genT20_chain, genT21_chain, genT22_chain, genT23_chain, genT24_chain, genT25_chain, genT26_chain, genT27_chain, genT28_chain, genT29_chain, genT30_chain, genT31_chain, genT32_chain, genT33_chain, genT34_chain, genT35_chain, genT36_chain, genT37_chain, genT38_chain, genT39_chain, genT40_chain, genT41_chain, genT42_chain]

theorem rep_unique {q : ℕ × ℕ} {P Q : Pt 7} (h1 : Ecmult.Rep q P) (h2 : Ecmult.Rep q Q) : P = Q := by
  obtain ⟨-, -, -, rfl⟩ := h1
  obtain ⟨-, -, -, rfl⟩ := h2
  rfl

theorem onCurve_F {x y : ℕ} (h : GTable.onCurve x y = true) : (y : F) ^ 2 = (x : F) ^ 3 + 7 := by
  simp only [GTable.onCurve, beq_iff_eq] at h
  have h' := congrArg (fun m : ℕ => (m : F)) h
  simp only [c_fmul, c_fadd] at h'
  push_cast at h'
  linear_combination h'

theorem rep_of_curve (q : ℕ × ℕ) (hc : GTable.onCurve q.1 q.2 = true) (h1 : q.1 < GTable.P) (h2 : q.2 < GTable.P) :
    Ecmult.Rep q (Point.some (q.1 : F) (q.2 : F) (nonsingular_of 7 _ _ seven_ne (onCurve_F hc))) :=
  ⟨by rw [← P_eq]; exact h1, by rw [← P_eq]; exact h2, _, rfl⟩

theorem rep_ptJ {q : ℕ × ℕ} {P : Pt 7} (h : Ecmult.Rep q P) : OnJ 7 (q.1 : F) (q.2 : F) 1 ∧ ptJ 7 (q.1 : F) (q.2 : F) 1 = P := by
  obtain ⟨-, -, hn, rfl⟩ := h
  have hq := (nonsingular_iff 7 _ _ seven_ne).mp hn
  refine ⟨by unfold OnJ; rw [one_pow, mul_one]; exact hq, ?_⟩
  have := ptJ_some' (b := 7) (x := (q.1 : F)) (y := (q.2 : F)) (Z := 1) seven_ne one_ne_zero hq
  simp only [one_pow, mul_one] at this
  exact this

theorem dbl6_step (p q : ℕ × ℕ) (P : Pt 7) (hp : Ecmult.Rep p P)
    (hj : GTable.jeqAffine (GTable.jiter 6 ⟨p.1, p.2, 1⟩) q.1 q.2 = true) (hc : GTable.onCurve q.1 q.2 = true)
    (hq1 : q.1 < GTable.P) (hq2 : q.2 < GTable.P) : Ecmult.Rep q ((64 : ℕ) • P) := by
  obtain ⟨on, pp⟩ := rep_ptJ hp
  have on' : OnJ 7 ((⟨p.1, p.2, 1⟩ : GTable.J).X : F) ((⟨p.1, p.2, 1⟩ : GTable.J).Y : F)
      ((⟨p.1, p.2, 1⟩ : GTable.J).Z : F) := by
    simp only [Nat.cast_one]; exact on
  obtain ⟨z0, -, pj⟩ := jiter_spec 6 ⟨p.1, p.2, 1⟩ (by simp) on'
  have e1 := jeq_ptJ _ _ _ hj z0
  have hr := rep_of_curve q hc hq1 hq2
  obtain ⟨-, pq⟩ := rep_ptJ hr
  have : Point.some (q.1 : F) (q.2 : F) (nonsingular_of 7 _ _ seven_ne (onCurve_F hc)) = (64 : ℕ) • P := by
    rw [← pq, ← e1, pj]
    simp only [Nat.cast_one]
    rw [pp]
    norm_num
  rw [← this]
  exact hr

theorem dblChain6_rep : ∀ (l : List (ℕ × ℕ)) (P : Pt 7), dblChain6 l = true → Ecmult.Rep (l.headD (0, 0)) P →
    ∀ j, j < l.length → Ecmult.Rep (l.getD j (0, 0)) ((64 ^ j : ℕ) • P)
  | [], _, _, _, j, hj => by simp at hj
  | [p], P, _, hp, j, hj => by
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    simpa using hp
  | p :: q :: rest, P, hc, hp, j, hj => by
    simp only [dblChain6, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨-, -⟩, -⟩, hjq⟩, hrest⟩ := hc
    cases j with
    | zero => simpa using hp
    | succ k =>
      have hq : Ecmult.Rep q ((64 : ℕ) • P) := by
        have hrest' := hrest
        cases rest with
        | nil =>
          simp only [dblChain6, Bool.and_eq_true, decide_eq_true_eq] at hrest'
          exact dbl6_step p q P hp hjq hrest'.1.1 hrest'.1.2 hrest'.2
        | cons r rest2 =>
          simp only [dblChain6, Bool.and_eq_true, decide_eq_true_eq] at hrest'
          exact dbl6_step p q P hp hjq hrest'.1.1.1.1 hrest'.1.1.1.2 hrest'.1.1.2
      have := dblChain6_rep (q :: rest) ((64 : ℕ) • P) hrest hq k (by simpa using hj)
      simp only [List.getD_cons_succ]
      convert this using 1
      rw [← mul_nsmul, pow_succ, mul_comm]

theorem dblChain6_head (l : List (ℕ × ℕ)) (hc : dblChain6 l = true) (hl : l ≠ []) :
    ∃ P, Ecmult.Rep (l.headD (0, 0)) P := by
  match l, hc, hl with
  | [p], hc, _ =>
    simp only [dblChain6, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨_, rep_of_curve p hc.1.1 hc.1.2 hc.2⟩
  | p :: q :: rest, hc, _ =>
    simp only [dblChain6, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨_, rep_of_curve p hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2⟩

theorem genD_rep (b : ℕ) (hb : b < 43) : Ecmult.Rep (genD.getD b (0, 0)) ((2 ^ (6 * b) : ℕ) • G) := by
  have h := dblChain6_rep genD G genD_chain (by rw [genD_head]; exact G_rep) b (by rw [genD_len]; exact hb)
  rw [pow_mul]
  exact h

theorem genHeads_len : genHeads.length = 43 := by
  simp only [genHeads, List.length_map, genTab_len]

theorem genHeads_get (b : ℕ) (hb : b < 43) : genHeads.getD b (0, 0) = (genTab.getD b []).headD (0, 0) := by
  simp only [genHeads, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by rw [genTab_len]; exact hb)]
  rfl

theorem genTab_len32 (b : ℕ) (hb : b < 43) : (genTab.getD b []).length = 32 := by
  have h := genTab_lens
  rw [List.all_eq_true] at h
  have hm : genTab.getD b [] ∈ genTab := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [genTab_len]; exact hb)]
    exact List.getElem_mem _
  simpa using h _ hm

theorem neg_rep {q : ℕ × ℕ} {Q : Pt 7} (h : Ecmult.Rep q Q) : Ecmult.Rep (q.1, GTable.fsub 0 q.2) (-Q) := by
  obtain ⟨h1, h2, hn, rfl⟩ := h
  refine ⟨h1, by rw [← P_eq]; exact fsub_lt _ _, ?_⟩
  rw [Point.neg_some]
  refine some_eq _ rfl ?_
  simp only [negY, Eb, zero_mul, sub_zero, c_fsub, Nat.cast_zero, zero_sub]

end MagGen
