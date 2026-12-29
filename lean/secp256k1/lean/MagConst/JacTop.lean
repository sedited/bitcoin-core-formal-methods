import MagConst.JacLoop3
import Modinv.VarLimbs

namespace MagConst

open Divsteps Modinv

theorem pjs_congr (t1 t2 : PS) (hd : t1.s.d = t2.s.d) (hf : t1.s.f = t2.s.f) (hg : t1.s.g = t2.s.g) (hj : t1.j = t2.j) :
    (pjs t1).s.d = (pjs t2).s.d ∧ (pjs t1).s.f = (pjs t2).s.f ∧ (pjs t1).s.g = (pjs t2).s.g ∧ (pjs t1).j = (pjs t2).j := by
  rcases t1 with ⟨⟨d1, f1, g1, u1, v1, q1, r1⟩, j1⟩
  rcases t2 with ⟨⟨d2, f2, g2, u2, v2, q2, r2⟩, j2⟩
  simp only at hd hf hg hj
  subst hd hf hg hj
  unfold pjs pstep
  by_cases h : 0 < d1 ∧ g1 % 2 = 1
  · simp only [ite_eq_left h]; simp
  · simp only [ite_eq_right h]
    by_cases h2 : g1 % 2 = 1
    · simp only [ite_eq_left h2]; simp
    · simp only [ite_eq_right h2]; simp

theorem iter_congr (n : Nat) : ∀ (t1 t2 : PS), t1.s.d = t2.s.d → t1.s.f = t2.s.f → t1.s.g = t2.s.g → t1.j = t2.j →
    (iter pjs n t1).s.d = (iter pjs n t2).s.d ∧ (iter pjs n t1).s.f = (iter pjs n t2).s.f ∧
      (iter pjs n t1).s.g = (iter pjs n t2).s.g ∧ (iter pjs n t1).j = (iter pjs n t2).j := by
  induction n with
  | zero => intro t1 t2 hd hf hg hj; exact ⟨hd, hf, hg, hj⟩
  | succ n ih =>
    intro t1 t2 hd hf hg hj
    obtain ⟨a, b, c, d⟩ := ih t1 t2 hd hf hg hj
    exact pjs_congr _ _ a b c d

theorem jv_all (M X : Int) (hM : M % 2 = 1) (hX0 : 0 < X) (hXM : X < M) :
    ∀ n, JV (pstate (-1) M X false n) = jacobiSym X M.toNat := by
  intro n
  induction n with
  | zero => simp [JV, pstate, iter, vinit, sgn]
  | succ n ih =>
    have hI := pinv_all (-1) M X M false hM (by omega) le_rfl hX0 hXM n
    rw [pstate, iter]
    show JV (pjs (pstate (-1) M X false n)) = _
    rw [jv_step _ hI.fodd hI.fpos hI.gpos]
    exact ih

theorem shl62_toNat (b : UInt64) : (b <<< 62).toNat = (b.toNat % 4) * 2 ^ 62 := by
  rw [UInt64.toNat_shiftLeft]
  simp only [Nat.shiftLeft_eq, UInt64.toNat_ofNat]
  have := b.toNat_lt
  rw [show (62 : Nat) % 2 ^ 64 % 64 = 62 from rfl]
  omega

theorem f0_cong {len : Int} (hl : 1 ≤ len ∧ len ≤ 5) (x : S62) (h1 : len = 1 → x.v1 = 0)
    (h0 : N62 x.v0 ∨ x.v1 = 0) :
    (2 : Int) ^ 64 ∣ ((x.v0.toUInt64 ||| x.v1.toUInt64 <<< 62).toNat : Int) - valL len x := by
  have ha := toNat_toUInt64 x.v0
  have hb := toNat_toUInt64 x.v1
  have hor : ((x.v0.toUInt64 ||| x.v1.toUInt64 <<< 62).toNat : Int) ≡ x.v0.toInt + 2 ^ 62 * x.v1.toInt [ZMOD 2 ^ 64] := by
    rcases h0 with hn | hz
    · obtain ⟨c0, c1⟩ := hn
      have hlt : x.v0.toUInt64.toNat < 2 ^ 62 := by omega
      rw [UInt64.toNat_or, shl62_toNat, Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq]
      push_cast
      unfold Int.ModEq
      omega
    · rw [hz, show ((0 : Int64).toUInt64 <<< 62) = 0 from by decide, UInt64.or_zero]
      unfold Int.ModEq
      simp only [Int64.toInt_zero, mul_zero, add_zero]
      omega
  have hv : valL len x ≡ x.v0.toInt + 2 ^ 62 * x.v1.toInt [ZMOD 2 ^ 64] := by
    unfold Int.ModEq
    rcases len_cases hl with rfl | rfl | rfl | rfl | rfl
    · rw [h1 rfl]; simp [valL]
    · simp [valL]
    · simp only [valL]; norm_num; omega
    · simp only [valL]; norm_num; omega
    · simp only [valL]; norm_num; omega
  exact Int.ModEq.dvd (hv.trans hor.symm)

end MagConst
