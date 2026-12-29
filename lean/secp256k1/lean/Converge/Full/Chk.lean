import Converge.Full.Fam

namespace Converge.Full

open Converge

theorem bo0 : ichk U0 (boxE BXv BYv) = true := by decide +kernel

theorem yb0 : ichk U0 (boxE 1761204955006 1099511628876) = true := by decide +kernel

theorem in0 : innerOK bxv byv U0 = true := by decide +kernel

theorem bo2 : ichk U2 (boxE BXv BYv) = true := by decide +kernel

theorem yb2 : ichk U2 (boxE 1795009548006 1071001559480) = true := by decide +kernel

theorem in2 : innerOK bxv byv U2 = true := by decide +kernel

theorem bo4 : ichk U4 (boxE BXv BYv) = true := by decide +kernel

theorem yb4 : ichk U4 (boxE 1748465386547 1075472146392) = true := by decide +kernel

theorem in4 : innerOK bxv byv U4 = true := by decide +kernel

theorem bo6 : ichk U6 (boxE BXv BYv) = true := by decide +kernel

theorem yb6 : ichk U6 (boxE 1755763850685 1081030852565) = true := by decide +kernel

theorem in6 : innerOK bxv byv U6 = true := by decide +kernel

theorem bo8 : ichk U8 (boxE BXv BYv) = true := by decide +kernel

theorem yb8 : ichk U8 (boxE 1764838725742 1074592671042) = true := by decide +kernel

theorem in8 : innerOK bxv byv U8 = true := by decide +kernel

theorem bo10 : ichk U10 (boxE BXv BYv) = true := by decide +kernel

theorem yb10 : ichk U10 (boxE 1754328061732 1072149559700) = true := by decide +kernel

theorem in10 : innerOK bxv byv U10 = true := by decide +kernel

theorem bo12 : ichk U12 (boxE BXv BYv) = true := by decide +kernel

theorem yb12 : ichk U12 (boxE 1750339556226 1078805029764) = true := by decide +kernel

theorem in12 : innerOK bxv byv U12 = true := by decide +kernel

theorem inner_all : ∀ q, q < 14 → q % 2 = 0 → innerOK bxv byv (E q) = true
  | 0, _, _ => in0
  | 2, _, _ => in2
  | 4, _, _ => in4
  | 6, _, _ => in6
  | 8, _, _ => in8
  | 10, _, _ => in10
  | 12, _, _ => in12
  | 1, _, h => absurd h (by decide)
  | 3, _, h => absurd h (by decide)
  | 5, _, h => absurd h (by decide)
  | 7, _, h => absurd h (by decide)
  | 9, _, h => absurd h (by decide)
  | 11, _, h => absurd h (by decide)
  | 13, _, h => absurd h (by decide)
  | _ + 14, h, _ => absurd h (by omega)

theorem ybound_all (M : Int) : ∀ p, p < 14 → ∀ X Y s : Int, 0 < s → Holds ((F M).E p) X Y s →
    Y ≤ s * (YN p : Int) ∧ -Y ≤ s * (YN p : Int)
  | 0, _, _, _, _, hs, h => (holds_box (incl_id (ichk_sound yb0) hs.le h)).2.2
  | 2, _, _, _, _, hs, h => (holds_box (incl_id (ichk_sound yb2) hs.le h)).2.2
  | 4, _, _, _, _, hs, h => (holds_box (incl_id (ichk_sound yb4) hs.le h)).2.2
  | 6, _, _, _, _, hs, h => (holds_box (incl_id (ichk_sound yb6) hs.le h)).2.2
  | 8, _, _, _, _, hs, h => (holds_box (incl_id (ichk_sound yb8) hs.le h)).2.2
  | 10, _, _, _, _, hs, h => (holds_box (incl_id (ichk_sound yb10) hs.le h)).2.2
  | 12, _, _, _, _, hs, h => (holds_box (incl_id (ichk_sound yb12) hs.le h)).2.2
  | 1, _, _, _, _, hs, h => absurd (marker_false hs h) id
  | 3, _, _, _, _, hs, h => absurd (marker_false hs h) id
  | 5, _, _, _, _, hs, h => absurd (marker_false hs h) id
  | 7, _, _, _, _, hs, h => absurd (marker_false hs h) id
  | 9, _, _, _, _, hs, h => absurd (marker_false hs h) id
  | 11, _, _, _, _, hs, h => absurd (marker_false hs h) id
  | 13, _, _, _, _, hs, h => absurd (marker_false hs h) id
  | _ + 14, h, _, _, _, _, _ => absurd h (by omega)

theorem tail0 : Fam.TailHyp (F 0) 7 BXv BYv bxv byv :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem tail (M : Int) : Fam.TailHyp (F M) 7 BXv BYv bxv byv :=
  ⟨tail0.a, tail0.b, tail0.r, tail0.bx0, tail0.by0, tail0.c1, tail0.c2, tail0.ab⟩

theorem t0_0_0 : tchk 2 (aN : Int) 1099511627776 U0 U2 0 0 = true := by decide +kernel

theorem t0_0_1 : tchk 2 (aN : Int) 1099511627776 U0 U2 0 1 = true := by decide +kernel

theorem t0_1_0 : tchk 2 (aN : Int) 1099511627776 U0 U4 1 0 = true := by decide +kernel

theorem t0_1_3 : tchk 2 (aN : Int) 1099511627776 U0 U4 1 3 = true := by decide +kernel

theorem t0_2_0 : tchk 2 (aN : Int) 1099511627776 U0 U6 2 0 = true := by decide +kernel

theorem t0_2_7 : tchk 2 (aN : Int) 1099511627776 U0 U6 2 7 = true := by decide +kernel

theorem t0_3_0 : tchk 2 (aN : Int) 1099511627776 U0 U8 3 0 = true := by decide +kernel

theorem t0_3_15 : tchk 2 (aN : Int) 1099511627776 U0 U8 3 15 = true := by decide +kernel

theorem t0_4_0 : tchk 2 (aN : Int) 1099511627776 U0 U10 4 0 = true := by decide +kernel

theorem t0_4_31 : tchk 2 (aN : Int) 1099511627776 U0 U10 4 31 = true := by decide +kernel

theorem t0_5_0 : tchk 2 (aN : Int) 1099511627776 U0 U12 5 0 = true := by decide +kernel

theorem t0_5_63 : tchk 2 (aN : Int) 1099511627776 U0 U12 5 63 = true := by decide +kernel

theorem t0_6_0 : tchk 2 (aN : Int) 1099511627776 U0 U0 6 0 = true := by decide +kernel

theorem t0_6_127 : tchk 2 (aN : Int) 1099511627776 U0 U0 6 127 = true := by decide +kernel

theorem t2_0_0 : tchk 2 (aN : Int) 1099511627776 U2 U4 0 0 = true := by decide +kernel

theorem t2_0_1 : tchk 2 (aN : Int) 1099511627776 U2 U4 0 1 = true := by decide +kernel

theorem t2_1_0 : tchk 2 (aN : Int) 1099511627776 U2 U6 1 0 = true := by decide +kernel

theorem t2_1_3 : tchk 2 (aN : Int) 1099511627776 U2 U6 1 3 = true := by decide +kernel

theorem t2_2_0 : tchk 2 (aN : Int) 1099511627776 U2 U8 2 0 = true := by decide +kernel

theorem t2_2_7 : tchk 2 (aN : Int) 1099511627776 U2 U8 2 7 = true := by decide +kernel

theorem t2_3_0 : tchk 2 (aN : Int) 1099511627776 U2 U10 3 0 = true := by decide +kernel

theorem t2_3_15 : tchk 2 (aN : Int) 1099511627776 U2 U10 3 15 = true := by decide +kernel

theorem t2_4_0 : tchk 2 (aN : Int) 1099511627776 U2 U12 4 0 = true := by decide +kernel

theorem t2_4_31 : tchk 2 (aN : Int) 1099511627776 U2 U12 4 31 = true := by decide +kernel

theorem t2_5_0 : tchk 2 (aN : Int) 1099511627776 U2 U0 5 0 = true := by decide +kernel

theorem t2_5_63 : tchk 2 (aN : Int) 1099511627776 U2 U0 5 63 = true := by decide +kernel

theorem t2_6_0 : tchk 2 (aN : Int) 1099511627776 U2 U2 6 0 = true := by decide +kernel

theorem t2_6_127 : tchk 2 (aN : Int) 1099511627776 U2 U2 6 127 = true := by decide +kernel

theorem t4_0_0 : tchk 2 (aN : Int) 1099511627776 U4 U6 0 0 = true := by decide +kernel

theorem t4_0_1 : tchk 2 (aN : Int) 1099511627776 U4 U6 0 1 = true := by decide +kernel

theorem t4_1_0 : tchk 2 (aN : Int) 1099511627776 U4 U8 1 0 = true := by decide +kernel

theorem t4_1_3 : tchk 2 (aN : Int) 1099511627776 U4 U8 1 3 = true := by decide +kernel

theorem t4_2_0 : tchk 2 (aN : Int) 1099511627776 U4 U10 2 0 = true := by decide +kernel

theorem t4_2_7 : tchk 2 (aN : Int) 1099511627776 U4 U10 2 7 = true := by decide +kernel

theorem t4_3_0 : tchk 2 (aN : Int) 1099511627776 U4 U12 3 0 = true := by decide +kernel

theorem t4_3_15 : tchk 2 (aN : Int) 1099511627776 U4 U12 3 15 = true := by decide +kernel

theorem t4_4_0 : tchk 2 (aN : Int) 1099511627776 U4 U0 4 0 = true := by decide +kernel

theorem t4_4_31 : tchk 2 (aN : Int) 1099511627776 U4 U0 4 31 = true := by decide +kernel

theorem t4_5_0 : tchk 2 (aN : Int) 1099511627776 U4 U2 5 0 = true := by decide +kernel

theorem t4_5_63 : tchk 2 (aN : Int) 1099511627776 U4 U2 5 63 = true := by decide +kernel

theorem t4_6_0 : tchk 2 (aN : Int) 1099511627776 U4 U4 6 0 = true := by decide +kernel

theorem t4_6_127 : tchk 2 (aN : Int) 1099511627776 U4 U4 6 127 = true := by decide +kernel

theorem t6_0_0 : tchk 2 (aN : Int) 1099511627776 U6 U8 0 0 = true := by decide +kernel

theorem t6_0_1 : tchk 2 (aN : Int) 1099511627776 U6 U8 0 1 = true := by decide +kernel

theorem t6_1_0 : tchk 2 (aN : Int) 1099511627776 U6 U10 1 0 = true := by decide +kernel

theorem t6_1_3 : tchk 2 (aN : Int) 1099511627776 U6 U10 1 3 = true := by decide +kernel

theorem t6_2_0 : tchk 2 (aN : Int) 1099511627776 U6 U12 2 0 = true := by decide +kernel

theorem t6_2_7 : tchk 2 (aN : Int) 1099511627776 U6 U12 2 7 = true := by decide +kernel

theorem t6_3_0 : tchk 2 (aN : Int) 1099511627776 U6 U0 3 0 = true := by decide +kernel

theorem t6_3_15 : tchk 2 (aN : Int) 1099511627776 U6 U0 3 15 = true := by decide +kernel

theorem t6_4_0 : tchk 2 (aN : Int) 1099511627776 U6 U2 4 0 = true := by decide +kernel

theorem t6_4_31 : tchk 2 (aN : Int) 1099511627776 U6 U2 4 31 = true := by decide +kernel

theorem t6_5_0 : tchk 2 (aN : Int) 1099511627776 U6 U4 5 0 = true := by decide +kernel

theorem t6_5_63 : tchk 2 (aN : Int) 1099511627776 U6 U4 5 63 = true := by decide +kernel

theorem t6_6_0 : tchk 2 (aN : Int) 1099511627776 U6 U6 6 0 = true := by decide +kernel

theorem t6_6_127 : tchk 2 (aN : Int) 1099511627776 U6 U6 6 127 = true := by decide +kernel

theorem t8_0_0 : tchk 2 (aN : Int) 1099511627776 U8 U10 0 0 = true := by decide +kernel

theorem t8_0_1 : tchk 2 (aN : Int) 1099511627776 U8 U10 0 1 = true := by decide +kernel

theorem t8_1_0 : tchk 2 (aN : Int) 1099511627776 U8 U12 1 0 = true := by decide +kernel

theorem t8_1_3 : tchk 2 (aN : Int) 1099511627776 U8 U12 1 3 = true := by decide +kernel

theorem t8_2_0 : tchk 2 (aN : Int) 1099511627776 U8 U0 2 0 = true := by decide +kernel

theorem t8_2_7 : tchk 2 (aN : Int) 1099511627776 U8 U0 2 7 = true := by decide +kernel

theorem t8_3_0 : tchk 2 (aN : Int) 1099511627776 U8 U2 3 0 = true := by decide +kernel

theorem t8_3_15 : tchk 2 (aN : Int) 1099511627776 U8 U2 3 15 = true := by decide +kernel

theorem t8_4_0 : tchk 2 (aN : Int) 1099511627776 U8 U4 4 0 = true := by decide +kernel

theorem t8_4_31 : tchk 2 (aN : Int) 1099511627776 U8 U4 4 31 = true := by decide +kernel

theorem t8_5_0 : tchk 2 (aN : Int) 1099511627776 U8 U6 5 0 = true := by decide +kernel

theorem t8_5_63 : tchk 2 (aN : Int) 1099511627776 U8 U6 5 63 = true := by decide +kernel

theorem t8_6_0 : tchk 2 (aN : Int) 1099511627776 U8 U8 6 0 = true := by decide +kernel

theorem t8_6_127 : tchk 2 (aN : Int) 1099511627776 U8 U8 6 127 = true := by decide +kernel

theorem t10_0_0 : tchk 2 (aN : Int) 1099511627776 U10 U12 0 0 = true := by decide +kernel

theorem t10_0_1 : tchk 2 (aN : Int) 1099511627776 U10 U12 0 1 = true := by decide +kernel

theorem t10_1_0 : tchk 2 (aN : Int) 1099511627776 U10 U0 1 0 = true := by decide +kernel

theorem t10_1_3 : tchk 2 (aN : Int) 1099511627776 U10 U0 1 3 = true := by decide +kernel

theorem t10_2_0 : tchk 2 (aN : Int) 1099511627776 U10 U2 2 0 = true := by decide +kernel

theorem t10_2_7 : tchk 2 (aN : Int) 1099511627776 U10 U2 2 7 = true := by decide +kernel

theorem t10_3_0 : tchk 2 (aN : Int) 1099511627776 U10 U4 3 0 = true := by decide +kernel

theorem t10_3_15 : tchk 2 (aN : Int) 1099511627776 U10 U4 3 15 = true := by decide +kernel

theorem t10_4_0 : tchk 2 (aN : Int) 1099511627776 U10 U6 4 0 = true := by decide +kernel

theorem t10_4_31 : tchk 2 (aN : Int) 1099511627776 U10 U6 4 31 = true := by decide +kernel

theorem t10_5_0 : tchk 2 (aN : Int) 1099511627776 U10 U8 5 0 = true := by decide +kernel

theorem t10_5_63 : tchk 2 (aN : Int) 1099511627776 U10 U8 5 63 = true := by decide +kernel

theorem t10_6_0 : tchk 2 (aN : Int) 1099511627776 U10 U10 6 0 = true := by decide +kernel

theorem t10_6_127 : tchk 2 (aN : Int) 1099511627776 U10 U10 6 127 = true := by decide +kernel

theorem t12_0_0 : tchk 2 (aN : Int) 1099511627776 U12 U0 0 0 = true := by decide +kernel

theorem t12_0_1 : tchk 2 (aN : Int) 1099511627776 U12 U0 0 1 = true := by decide +kernel

theorem t12_1_0 : tchk 2 (aN : Int) 1099511627776 U12 U2 1 0 = true := by decide +kernel

theorem t12_1_3 : tchk 2 (aN : Int) 1099511627776 U12 U2 1 3 = true := by decide +kernel

theorem t12_2_0 : tchk 2 (aN : Int) 1099511627776 U12 U4 2 0 = true := by decide +kernel

theorem t12_2_7 : tchk 2 (aN : Int) 1099511627776 U12 U4 2 7 = true := by decide +kernel

theorem t12_3_0 : tchk 2 (aN : Int) 1099511627776 U12 U6 3 0 = true := by decide +kernel

theorem t12_3_15 : tchk 2 (aN : Int) 1099511627776 U12 U6 3 15 = true := by decide +kernel

theorem t12_4_0 : tchk 2 (aN : Int) 1099511627776 U12 U8 4 0 = true := by decide +kernel

theorem t12_4_31 : tchk 2 (aN : Int) 1099511627776 U12 U8 4 31 = true := by decide +kernel

theorem t12_5_0 : tchk 2 (aN : Int) 1099511627776 U12 U10 5 0 = true := by decide +kernel

theorem t12_5_63 : tchk 2 (aN : Int) 1099511627776 U12 U10 5 63 = true := by decide +kernel

theorem t12_6_0 : tchk 2 (aN : Int) 1099511627776 U12 U12 6 0 = true := by decide +kernel

theorem t12_6_127 : tchk 2 (aN : Int) 1099511627776 U12 U12 6 127 = true := by decide +kernel

theorem ph0 (M : Int) (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ (F M).m j) : (F M).TransOK 0 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ (F M).m 0 = 2 := (by decide +kernel : (2 : Int) ^ (F 0).m 0 = 2)
    rw [hC] at hc1
    have hq : (F M).E ((0 + (F M).L 0) % (F M).per) = U2 := by
      rw [show (0 + (F M).L 0) % (F M).per = 2 from (by decide : (0 + (F 0).L 0) % (F 0).per = 2)]
      exact e2
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e0) hq t0_0_0)
      (Fam.trans_of_tchk (e0) hq t0_0_1) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 1 = 4 := (by decide +kernel : (2 : Int) ^ (F 0).m 1 = 4)
    rw [hC] at hc1
    have hq : (F M).E ((0 + (F M).L 1) % (F M).per) = U4 := by
      rw [show (0 + (F M).L 1) % (F M).per = 4 from (by decide : (0 + (F 0).L 1) % (F 0).per = 4)]
      exact e4
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e0) hq t0_1_0)
      (Fam.trans_of_tchk (e0) hq t0_1_3) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 2 = 8 := (by decide +kernel : (2 : Int) ^ (F 0).m 2 = 8)
    rw [hC] at hc1
    have hq : (F M).E ((0 + (F M).L 2) % (F M).per) = U6 := by
      rw [show (0 + (F M).L 2) % (F M).per = 6 from (by decide : (0 + (F 0).L 2) % (F 0).per = 6)]
      exact e6
    exact Fam.trans_affine (C := 7) (Fam.trans_of_tchk (e0) hq t0_2_0)
      (Fam.trans_of_tchk (e0) hq t0_2_7) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 3 = 16 := (by decide +kernel : (2 : Int) ^ (F 0).m 3 = 16)
    rw [hC] at hc1
    have hq : (F M).E ((0 + (F M).L 3) % (F M).per) = U8 := by
      rw [show (0 + (F M).L 3) % (F M).per = 8 from (by decide : (0 + (F 0).L 3) % (F 0).per = 8)]
      exact e8
    exact Fam.trans_affine (C := 15) (Fam.trans_of_tchk (e0) hq t0_3_0)
      (Fam.trans_of_tchk (e0) hq t0_3_15) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 4 = 32 := (by decide +kernel : (2 : Int) ^ (F 0).m 4 = 32)
    rw [hC] at hc1
    have hq : (F M).E ((0 + (F M).L 4) % (F M).per) = U10 := by
      rw [show (0 + (F M).L 4) % (F M).per = 10 from (by decide : (0 + (F 0).L 4) % (F 0).per = 10)]
      exact e10
    exact Fam.trans_affine (C := 31) (Fam.trans_of_tchk (e0) hq t0_4_0)
      (Fam.trans_of_tchk (e0) hq t0_4_31) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 5 = 64 := (by decide +kernel : (2 : Int) ^ (F 0).m 5 = 64)
    rw [hC] at hc1
    have hq : (F M).E ((0 + (F M).L 5) % (F M).per) = U12 := by
      rw [show (0 + (F M).L 5) % (F M).per = 12 from (by decide : (0 + (F 0).L 5) % (F 0).per = 12)]
      exact e12
    exact Fam.trans_affine (C := 63) (Fam.trans_of_tchk (e0) hq t0_5_0)
      (Fam.trans_of_tchk (e0) hq t0_5_63) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 6 = 128 := (by decide +kernel : (2 : Int) ^ (F 0).m 6 = 128)
    rw [hC] at hc1
    have hq : (F M).E ((0 + (F M).L 6) % (F M).per) = U0 := by
      rw [show (0 + (F M).L 6) % (F M).per = 0 from (by decide : (0 + (F 0).L 6) % (F 0).per = 0)]
      exact e0
    exact Fam.trans_affine (C := 127) (Fam.trans_of_tchk (e0) hq t0_6_0)
      (Fam.trans_of_tchk (e0) hq t0_6_127) hc0 (by omega)
  · exact Fam.trans_tail (tail M) hj (by show Incl (E 0) _ _ _ _ _ _ _; rw [e0]; exact ichk_sound bo0)
      (inner_all _ (Nat.mod_lt _ (by show 0 < 14; decide)) (by show (0 + (2 * j + 2)) % 14 % 2 = 0; omega)) hc0 hc1

theorem ph2 (M : Int) (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ (F M).m j) : (F M).TransOK 2 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ (F M).m 0 = 2 := (by decide +kernel : (2 : Int) ^ (F 0).m 0 = 2)
    rw [hC] at hc1
    have hq : (F M).E ((2 + (F M).L 0) % (F M).per) = U4 := by
      rw [show (2 + (F M).L 0) % (F M).per = 4 from (by decide : (2 + (F 0).L 0) % (F 0).per = 4)]
      exact e4
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e2) hq t2_0_0)
      (Fam.trans_of_tchk (e2) hq t2_0_1) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 1 = 4 := (by decide +kernel : (2 : Int) ^ (F 0).m 1 = 4)
    rw [hC] at hc1
    have hq : (F M).E ((2 + (F M).L 1) % (F M).per) = U6 := by
      rw [show (2 + (F M).L 1) % (F M).per = 6 from (by decide : (2 + (F 0).L 1) % (F 0).per = 6)]
      exact e6
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e2) hq t2_1_0)
      (Fam.trans_of_tchk (e2) hq t2_1_3) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 2 = 8 := (by decide +kernel : (2 : Int) ^ (F 0).m 2 = 8)
    rw [hC] at hc1
    have hq : (F M).E ((2 + (F M).L 2) % (F M).per) = U8 := by
      rw [show (2 + (F M).L 2) % (F M).per = 8 from (by decide : (2 + (F 0).L 2) % (F 0).per = 8)]
      exact e8
    exact Fam.trans_affine (C := 7) (Fam.trans_of_tchk (e2) hq t2_2_0)
      (Fam.trans_of_tchk (e2) hq t2_2_7) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 3 = 16 := (by decide +kernel : (2 : Int) ^ (F 0).m 3 = 16)
    rw [hC] at hc1
    have hq : (F M).E ((2 + (F M).L 3) % (F M).per) = U10 := by
      rw [show (2 + (F M).L 3) % (F M).per = 10 from (by decide : (2 + (F 0).L 3) % (F 0).per = 10)]
      exact e10
    exact Fam.trans_affine (C := 15) (Fam.trans_of_tchk (e2) hq t2_3_0)
      (Fam.trans_of_tchk (e2) hq t2_3_15) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 4 = 32 := (by decide +kernel : (2 : Int) ^ (F 0).m 4 = 32)
    rw [hC] at hc1
    have hq : (F M).E ((2 + (F M).L 4) % (F M).per) = U12 := by
      rw [show (2 + (F M).L 4) % (F M).per = 12 from (by decide : (2 + (F 0).L 4) % (F 0).per = 12)]
      exact e12
    exact Fam.trans_affine (C := 31) (Fam.trans_of_tchk (e2) hq t2_4_0)
      (Fam.trans_of_tchk (e2) hq t2_4_31) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 5 = 64 := (by decide +kernel : (2 : Int) ^ (F 0).m 5 = 64)
    rw [hC] at hc1
    have hq : (F M).E ((2 + (F M).L 5) % (F M).per) = U0 := by
      rw [show (2 + (F M).L 5) % (F M).per = 0 from (by decide : (2 + (F 0).L 5) % (F 0).per = 0)]
      exact e0
    exact Fam.trans_affine (C := 63) (Fam.trans_of_tchk (e2) hq t2_5_0)
      (Fam.trans_of_tchk (e2) hq t2_5_63) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 6 = 128 := (by decide +kernel : (2 : Int) ^ (F 0).m 6 = 128)
    rw [hC] at hc1
    have hq : (F M).E ((2 + (F M).L 6) % (F M).per) = U2 := by
      rw [show (2 + (F M).L 6) % (F M).per = 2 from (by decide : (2 + (F 0).L 6) % (F 0).per = 2)]
      exact e2
    exact Fam.trans_affine (C := 127) (Fam.trans_of_tchk (e2) hq t2_6_0)
      (Fam.trans_of_tchk (e2) hq t2_6_127) hc0 (by omega)
  · exact Fam.trans_tail (tail M) hj (by show Incl (E 2) _ _ _ _ _ _ _; rw [e2]; exact ichk_sound bo2)
      (inner_all _ (Nat.mod_lt _ (by show 0 < 14; decide)) (by show (2 + (2 * j + 2)) % 14 % 2 = 0; omega)) hc0 hc1

theorem ph4 (M : Int) (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ (F M).m j) : (F M).TransOK 4 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ (F M).m 0 = 2 := (by decide +kernel : (2 : Int) ^ (F 0).m 0 = 2)
    rw [hC] at hc1
    have hq : (F M).E ((4 + (F M).L 0) % (F M).per) = U6 := by
      rw [show (4 + (F M).L 0) % (F M).per = 6 from (by decide : (4 + (F 0).L 0) % (F 0).per = 6)]
      exact e6
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e4) hq t4_0_0)
      (Fam.trans_of_tchk (e4) hq t4_0_1) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 1 = 4 := (by decide +kernel : (2 : Int) ^ (F 0).m 1 = 4)
    rw [hC] at hc1
    have hq : (F M).E ((4 + (F M).L 1) % (F M).per) = U8 := by
      rw [show (4 + (F M).L 1) % (F M).per = 8 from (by decide : (4 + (F 0).L 1) % (F 0).per = 8)]
      exact e8
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e4) hq t4_1_0)
      (Fam.trans_of_tchk (e4) hq t4_1_3) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 2 = 8 := (by decide +kernel : (2 : Int) ^ (F 0).m 2 = 8)
    rw [hC] at hc1
    have hq : (F M).E ((4 + (F M).L 2) % (F M).per) = U10 := by
      rw [show (4 + (F M).L 2) % (F M).per = 10 from (by decide : (4 + (F 0).L 2) % (F 0).per = 10)]
      exact e10
    exact Fam.trans_affine (C := 7) (Fam.trans_of_tchk (e4) hq t4_2_0)
      (Fam.trans_of_tchk (e4) hq t4_2_7) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 3 = 16 := (by decide +kernel : (2 : Int) ^ (F 0).m 3 = 16)
    rw [hC] at hc1
    have hq : (F M).E ((4 + (F M).L 3) % (F M).per) = U12 := by
      rw [show (4 + (F M).L 3) % (F M).per = 12 from (by decide : (4 + (F 0).L 3) % (F 0).per = 12)]
      exact e12
    exact Fam.trans_affine (C := 15) (Fam.trans_of_tchk (e4) hq t4_3_0)
      (Fam.trans_of_tchk (e4) hq t4_3_15) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 4 = 32 := (by decide +kernel : (2 : Int) ^ (F 0).m 4 = 32)
    rw [hC] at hc1
    have hq : (F M).E ((4 + (F M).L 4) % (F M).per) = U0 := by
      rw [show (4 + (F M).L 4) % (F M).per = 0 from (by decide : (4 + (F 0).L 4) % (F 0).per = 0)]
      exact e0
    exact Fam.trans_affine (C := 31) (Fam.trans_of_tchk (e4) hq t4_4_0)
      (Fam.trans_of_tchk (e4) hq t4_4_31) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 5 = 64 := (by decide +kernel : (2 : Int) ^ (F 0).m 5 = 64)
    rw [hC] at hc1
    have hq : (F M).E ((4 + (F M).L 5) % (F M).per) = U2 := by
      rw [show (4 + (F M).L 5) % (F M).per = 2 from (by decide : (4 + (F 0).L 5) % (F 0).per = 2)]
      exact e2
    exact Fam.trans_affine (C := 63) (Fam.trans_of_tchk (e4) hq t4_5_0)
      (Fam.trans_of_tchk (e4) hq t4_5_63) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 6 = 128 := (by decide +kernel : (2 : Int) ^ (F 0).m 6 = 128)
    rw [hC] at hc1
    have hq : (F M).E ((4 + (F M).L 6) % (F M).per) = U4 := by
      rw [show (4 + (F M).L 6) % (F M).per = 4 from (by decide : (4 + (F 0).L 6) % (F 0).per = 4)]
      exact e4
    exact Fam.trans_affine (C := 127) (Fam.trans_of_tchk (e4) hq t4_6_0)
      (Fam.trans_of_tchk (e4) hq t4_6_127) hc0 (by omega)
  · exact Fam.trans_tail (tail M) hj (by show Incl (E 4) _ _ _ _ _ _ _; rw [e4]; exact ichk_sound bo4)
      (inner_all _ (Nat.mod_lt _ (by show 0 < 14; decide)) (by show (4 + (2 * j + 2)) % 14 % 2 = 0; omega)) hc0 hc1

theorem ph6 (M : Int) (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ (F M).m j) : (F M).TransOK 6 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ (F M).m 0 = 2 := (by decide +kernel : (2 : Int) ^ (F 0).m 0 = 2)
    rw [hC] at hc1
    have hq : (F M).E ((6 + (F M).L 0) % (F M).per) = U8 := by
      rw [show (6 + (F M).L 0) % (F M).per = 8 from (by decide : (6 + (F 0).L 0) % (F 0).per = 8)]
      exact e8
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e6) hq t6_0_0)
      (Fam.trans_of_tchk (e6) hq t6_0_1) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 1 = 4 := (by decide +kernel : (2 : Int) ^ (F 0).m 1 = 4)
    rw [hC] at hc1
    have hq : (F M).E ((6 + (F M).L 1) % (F M).per) = U10 := by
      rw [show (6 + (F M).L 1) % (F M).per = 10 from (by decide : (6 + (F 0).L 1) % (F 0).per = 10)]
      exact e10
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e6) hq t6_1_0)
      (Fam.trans_of_tchk (e6) hq t6_1_3) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 2 = 8 := (by decide +kernel : (2 : Int) ^ (F 0).m 2 = 8)
    rw [hC] at hc1
    have hq : (F M).E ((6 + (F M).L 2) % (F M).per) = U12 := by
      rw [show (6 + (F M).L 2) % (F M).per = 12 from (by decide : (6 + (F 0).L 2) % (F 0).per = 12)]
      exact e12
    exact Fam.trans_affine (C := 7) (Fam.trans_of_tchk (e6) hq t6_2_0)
      (Fam.trans_of_tchk (e6) hq t6_2_7) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 3 = 16 := (by decide +kernel : (2 : Int) ^ (F 0).m 3 = 16)
    rw [hC] at hc1
    have hq : (F M).E ((6 + (F M).L 3) % (F M).per) = U0 := by
      rw [show (6 + (F M).L 3) % (F M).per = 0 from (by decide : (6 + (F 0).L 3) % (F 0).per = 0)]
      exact e0
    exact Fam.trans_affine (C := 15) (Fam.trans_of_tchk (e6) hq t6_3_0)
      (Fam.trans_of_tchk (e6) hq t6_3_15) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 4 = 32 := (by decide +kernel : (2 : Int) ^ (F 0).m 4 = 32)
    rw [hC] at hc1
    have hq : (F M).E ((6 + (F M).L 4) % (F M).per) = U2 := by
      rw [show (6 + (F M).L 4) % (F M).per = 2 from (by decide : (6 + (F 0).L 4) % (F 0).per = 2)]
      exact e2
    exact Fam.trans_affine (C := 31) (Fam.trans_of_tchk (e6) hq t6_4_0)
      (Fam.trans_of_tchk (e6) hq t6_4_31) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 5 = 64 := (by decide +kernel : (2 : Int) ^ (F 0).m 5 = 64)
    rw [hC] at hc1
    have hq : (F M).E ((6 + (F M).L 5) % (F M).per) = U4 := by
      rw [show (6 + (F M).L 5) % (F M).per = 4 from (by decide : (6 + (F 0).L 5) % (F 0).per = 4)]
      exact e4
    exact Fam.trans_affine (C := 63) (Fam.trans_of_tchk (e6) hq t6_5_0)
      (Fam.trans_of_tchk (e6) hq t6_5_63) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 6 = 128 := (by decide +kernel : (2 : Int) ^ (F 0).m 6 = 128)
    rw [hC] at hc1
    have hq : (F M).E ((6 + (F M).L 6) % (F M).per) = U6 := by
      rw [show (6 + (F M).L 6) % (F M).per = 6 from (by decide : (6 + (F 0).L 6) % (F 0).per = 6)]
      exact e6
    exact Fam.trans_affine (C := 127) (Fam.trans_of_tchk (e6) hq t6_6_0)
      (Fam.trans_of_tchk (e6) hq t6_6_127) hc0 (by omega)
  · exact Fam.trans_tail (tail M) hj (by show Incl (E 6) _ _ _ _ _ _ _; rw [e6]; exact ichk_sound bo6)
      (inner_all _ (Nat.mod_lt _ (by show 0 < 14; decide)) (by show (6 + (2 * j + 2)) % 14 % 2 = 0; omega)) hc0 hc1

theorem ph8 (M : Int) (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ (F M).m j) : (F M).TransOK 8 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ (F M).m 0 = 2 := (by decide +kernel : (2 : Int) ^ (F 0).m 0 = 2)
    rw [hC] at hc1
    have hq : (F M).E ((8 + (F M).L 0) % (F M).per) = U10 := by
      rw [show (8 + (F M).L 0) % (F M).per = 10 from (by decide : (8 + (F 0).L 0) % (F 0).per = 10)]
      exact e10
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e8) hq t8_0_0)
      (Fam.trans_of_tchk (e8) hq t8_0_1) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 1 = 4 := (by decide +kernel : (2 : Int) ^ (F 0).m 1 = 4)
    rw [hC] at hc1
    have hq : (F M).E ((8 + (F M).L 1) % (F M).per) = U12 := by
      rw [show (8 + (F M).L 1) % (F M).per = 12 from (by decide : (8 + (F 0).L 1) % (F 0).per = 12)]
      exact e12
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e8) hq t8_1_0)
      (Fam.trans_of_tchk (e8) hq t8_1_3) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 2 = 8 := (by decide +kernel : (2 : Int) ^ (F 0).m 2 = 8)
    rw [hC] at hc1
    have hq : (F M).E ((8 + (F M).L 2) % (F M).per) = U0 := by
      rw [show (8 + (F M).L 2) % (F M).per = 0 from (by decide : (8 + (F 0).L 2) % (F 0).per = 0)]
      exact e0
    exact Fam.trans_affine (C := 7) (Fam.trans_of_tchk (e8) hq t8_2_0)
      (Fam.trans_of_tchk (e8) hq t8_2_7) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 3 = 16 := (by decide +kernel : (2 : Int) ^ (F 0).m 3 = 16)
    rw [hC] at hc1
    have hq : (F M).E ((8 + (F M).L 3) % (F M).per) = U2 := by
      rw [show (8 + (F M).L 3) % (F M).per = 2 from (by decide : (8 + (F 0).L 3) % (F 0).per = 2)]
      exact e2
    exact Fam.trans_affine (C := 15) (Fam.trans_of_tchk (e8) hq t8_3_0)
      (Fam.trans_of_tchk (e8) hq t8_3_15) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 4 = 32 := (by decide +kernel : (2 : Int) ^ (F 0).m 4 = 32)
    rw [hC] at hc1
    have hq : (F M).E ((8 + (F M).L 4) % (F M).per) = U4 := by
      rw [show (8 + (F M).L 4) % (F M).per = 4 from (by decide : (8 + (F 0).L 4) % (F 0).per = 4)]
      exact e4
    exact Fam.trans_affine (C := 31) (Fam.trans_of_tchk (e8) hq t8_4_0)
      (Fam.trans_of_tchk (e8) hq t8_4_31) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 5 = 64 := (by decide +kernel : (2 : Int) ^ (F 0).m 5 = 64)
    rw [hC] at hc1
    have hq : (F M).E ((8 + (F M).L 5) % (F M).per) = U6 := by
      rw [show (8 + (F M).L 5) % (F M).per = 6 from (by decide : (8 + (F 0).L 5) % (F 0).per = 6)]
      exact e6
    exact Fam.trans_affine (C := 63) (Fam.trans_of_tchk (e8) hq t8_5_0)
      (Fam.trans_of_tchk (e8) hq t8_5_63) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 6 = 128 := (by decide +kernel : (2 : Int) ^ (F 0).m 6 = 128)
    rw [hC] at hc1
    have hq : (F M).E ((8 + (F M).L 6) % (F M).per) = U8 := by
      rw [show (8 + (F M).L 6) % (F M).per = 8 from (by decide : (8 + (F 0).L 6) % (F 0).per = 8)]
      exact e8
    exact Fam.trans_affine (C := 127) (Fam.trans_of_tchk (e8) hq t8_6_0)
      (Fam.trans_of_tchk (e8) hq t8_6_127) hc0 (by omega)
  · exact Fam.trans_tail (tail M) hj (by show Incl (E 8) _ _ _ _ _ _ _; rw [e8]; exact ichk_sound bo8)
      (inner_all _ (Nat.mod_lt _ (by show 0 < 14; decide)) (by show (8 + (2 * j + 2)) % 14 % 2 = 0; omega)) hc0 hc1

theorem ph10 (M : Int) (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ (F M).m j) : (F M).TransOK 10 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ (F M).m 0 = 2 := (by decide +kernel : (2 : Int) ^ (F 0).m 0 = 2)
    rw [hC] at hc1
    have hq : (F M).E ((10 + (F M).L 0) % (F M).per) = U12 := by
      rw [show (10 + (F M).L 0) % (F M).per = 12 from (by decide : (10 + (F 0).L 0) % (F 0).per = 12)]
      exact e12
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e10) hq t10_0_0)
      (Fam.trans_of_tchk (e10) hq t10_0_1) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 1 = 4 := (by decide +kernel : (2 : Int) ^ (F 0).m 1 = 4)
    rw [hC] at hc1
    have hq : (F M).E ((10 + (F M).L 1) % (F M).per) = U0 := by
      rw [show (10 + (F M).L 1) % (F M).per = 0 from (by decide : (10 + (F 0).L 1) % (F 0).per = 0)]
      exact e0
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e10) hq t10_1_0)
      (Fam.trans_of_tchk (e10) hq t10_1_3) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 2 = 8 := (by decide +kernel : (2 : Int) ^ (F 0).m 2 = 8)
    rw [hC] at hc1
    have hq : (F M).E ((10 + (F M).L 2) % (F M).per) = U2 := by
      rw [show (10 + (F M).L 2) % (F M).per = 2 from (by decide : (10 + (F 0).L 2) % (F 0).per = 2)]
      exact e2
    exact Fam.trans_affine (C := 7) (Fam.trans_of_tchk (e10) hq t10_2_0)
      (Fam.trans_of_tchk (e10) hq t10_2_7) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 3 = 16 := (by decide +kernel : (2 : Int) ^ (F 0).m 3 = 16)
    rw [hC] at hc1
    have hq : (F M).E ((10 + (F M).L 3) % (F M).per) = U4 := by
      rw [show (10 + (F M).L 3) % (F M).per = 4 from (by decide : (10 + (F 0).L 3) % (F 0).per = 4)]
      exact e4
    exact Fam.trans_affine (C := 15) (Fam.trans_of_tchk (e10) hq t10_3_0)
      (Fam.trans_of_tchk (e10) hq t10_3_15) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 4 = 32 := (by decide +kernel : (2 : Int) ^ (F 0).m 4 = 32)
    rw [hC] at hc1
    have hq : (F M).E ((10 + (F M).L 4) % (F M).per) = U6 := by
      rw [show (10 + (F M).L 4) % (F M).per = 6 from (by decide : (10 + (F 0).L 4) % (F 0).per = 6)]
      exact e6
    exact Fam.trans_affine (C := 31) (Fam.trans_of_tchk (e10) hq t10_4_0)
      (Fam.trans_of_tchk (e10) hq t10_4_31) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 5 = 64 := (by decide +kernel : (2 : Int) ^ (F 0).m 5 = 64)
    rw [hC] at hc1
    have hq : (F M).E ((10 + (F M).L 5) % (F M).per) = U8 := by
      rw [show (10 + (F M).L 5) % (F M).per = 8 from (by decide : (10 + (F 0).L 5) % (F 0).per = 8)]
      exact e8
    exact Fam.trans_affine (C := 63) (Fam.trans_of_tchk (e10) hq t10_5_0)
      (Fam.trans_of_tchk (e10) hq t10_5_63) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 6 = 128 := (by decide +kernel : (2 : Int) ^ (F 0).m 6 = 128)
    rw [hC] at hc1
    have hq : (F M).E ((10 + (F M).L 6) % (F M).per) = U10 := by
      rw [show (10 + (F M).L 6) % (F M).per = 10 from (by decide : (10 + (F 0).L 6) % (F 0).per = 10)]
      exact e10
    exact Fam.trans_affine (C := 127) (Fam.trans_of_tchk (e10) hq t10_6_0)
      (Fam.trans_of_tchk (e10) hq t10_6_127) hc0 (by omega)
  · exact Fam.trans_tail (tail M) hj (by show Incl (E 10) _ _ _ _ _ _ _; rw [e10]; exact ichk_sound bo10)
      (inner_all _ (Nat.mod_lt _ (by show 0 < 14; decide)) (by show (10 + (2 * j + 2)) % 14 % 2 = 0; omega)) hc0 hc1

theorem ph12 (M : Int) (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ (F M).m j) : (F M).TransOK 12 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ (F M).m 0 = 2 := (by decide +kernel : (2 : Int) ^ (F 0).m 0 = 2)
    rw [hC] at hc1
    have hq : (F M).E ((12 + (F M).L 0) % (F M).per) = U0 := by
      rw [show (12 + (F M).L 0) % (F M).per = 0 from (by decide : (12 + (F 0).L 0) % (F 0).per = 0)]
      exact e0
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e12) hq t12_0_0)
      (Fam.trans_of_tchk (e12) hq t12_0_1) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 1 = 4 := (by decide +kernel : (2 : Int) ^ (F 0).m 1 = 4)
    rw [hC] at hc1
    have hq : (F M).E ((12 + (F M).L 1) % (F M).per) = U2 := by
      rw [show (12 + (F M).L 1) % (F M).per = 2 from (by decide : (12 + (F 0).L 1) % (F 0).per = 2)]
      exact e2
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e12) hq t12_1_0)
      (Fam.trans_of_tchk (e12) hq t12_1_3) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 2 = 8 := (by decide +kernel : (2 : Int) ^ (F 0).m 2 = 8)
    rw [hC] at hc1
    have hq : (F M).E ((12 + (F M).L 2) % (F M).per) = U4 := by
      rw [show (12 + (F M).L 2) % (F M).per = 4 from (by decide : (12 + (F 0).L 2) % (F 0).per = 4)]
      exact e4
    exact Fam.trans_affine (C := 7) (Fam.trans_of_tchk (e12) hq t12_2_0)
      (Fam.trans_of_tchk (e12) hq t12_2_7) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 3 = 16 := (by decide +kernel : (2 : Int) ^ (F 0).m 3 = 16)
    rw [hC] at hc1
    have hq : (F M).E ((12 + (F M).L 3) % (F M).per) = U6 := by
      rw [show (12 + (F M).L 3) % (F M).per = 6 from (by decide : (12 + (F 0).L 3) % (F 0).per = 6)]
      exact e6
    exact Fam.trans_affine (C := 15) (Fam.trans_of_tchk (e12) hq t12_3_0)
      (Fam.trans_of_tchk (e12) hq t12_3_15) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 4 = 32 := (by decide +kernel : (2 : Int) ^ (F 0).m 4 = 32)
    rw [hC] at hc1
    have hq : (F M).E ((12 + (F M).L 4) % (F M).per) = U8 := by
      rw [show (12 + (F M).L 4) % (F M).per = 8 from (by decide : (12 + (F 0).L 4) % (F 0).per = 8)]
      exact e8
    exact Fam.trans_affine (C := 31) (Fam.trans_of_tchk (e12) hq t12_4_0)
      (Fam.trans_of_tchk (e12) hq t12_4_31) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 5 = 64 := (by decide +kernel : (2 : Int) ^ (F 0).m 5 = 64)
    rw [hC] at hc1
    have hq : (F M).E ((12 + (F M).L 5) % (F M).per) = U10 := by
      rw [show (12 + (F M).L 5) % (F M).per = 10 from (by decide : (12 + (F 0).L 5) % (F 0).per = 10)]
      exact e10
    exact Fam.trans_affine (C := 63) (Fam.trans_of_tchk (e12) hq t12_5_0)
      (Fam.trans_of_tchk (e12) hq t12_5_63) hc0 (by omega)
  · have hC : (2 : Int) ^ (F M).m 6 = 128 := (by decide +kernel : (2 : Int) ^ (F 0).m 6 = 128)
    rw [hC] at hc1
    have hq : (F M).E ((12 + (F M).L 6) % (F M).per) = U12 := by
      rw [show (12 + (F M).L 6) % (F M).per = 12 from (by decide : (12 + (F 0).L 6) % (F 0).per = 12)]
      exact e12
    exact Fam.trans_affine (C := 127) (Fam.trans_of_tchk (e12) hq t12_6_0)
      (Fam.trans_of_tchk (e12) hq t12_6_127) hc0 (by omega)
  · exact Fam.trans_tail (tail M) hj (by show Incl (E 12) _ _ _ _ _ _ _; rw [e12]; exact ichk_sound bo12)
      (inner_all _ (Nat.mod_lt _ (by show 0 < 14; decide)) (by show (12 + (2 * j + 2)) % 14 % 2 = 0; omega)) hc0 hc1

theorem trans_odd (M : Int) (p j : Nat) (c : Int) (hp : p % 2 = 1) : (F M).TransOK p j c := by
  intro X Y s hs h
  exact absurd (marker_false hs (by rw [show (F M).E p = marker from eodd p hp] at h; exact h)) id

theorem trans_all (M : Int) (p j : Nat) (c : Int) (hp : p < 14) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ (F M).m j) :
    (F M).TransOK p j c := by
  rcases (by omega : p = 0 ∨ p = 2 ∨ p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 10 ∨ p = 12 ∨ p % 2 = 1) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ho
  · exact ph0 M j c hc0 hc1
  · exact ph2 M j c hc0 hc1
  · exact ph4 M j c hc0 hc1
  · exact ph6 M j c hc0 hc1
  · exact ph8 M j c hc0 hc1
  · exact ph10 M j c hc0 hc1
  · exact ph12 M j c hc0 hc1
  · exact trans_odd M p j c ho

theorem finP : finAll 724 2 14 115792089237316195423570985008687907853269984665640564039457584007908834671663 aN 1099511627776 YN 724 = true := by decide +kernel

theorem finN : finAll 724 2 14 115792089237316195423570985008687907852837564279074904382605163141518161494337 aN 1099511627776 YN 724 = true := by decide +kernel

theorem startP : startOK 1099511627776 115792089237316195423570985008687907853269984665640564039457584007908834671663 U0 = true := by decide +kernel

theorem startN : startOK 1099511627776 115792089237316195423570985008687907852837564279074904382605163141518161494337 U0 = true := by decide +kernel

end Converge.Full
