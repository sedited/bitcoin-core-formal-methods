import Converge.Poly
import Modinv.VarAbs

namespace Converge

open Divsteps Modinv

structure Fam where
  r : Nat
  per : Nat
  E : Nat → List Edge
  a : Int
  b : Int
  M : Int

namespace Fam

variable (F : Fam)

def L (j : Nat) : Nat := 2 * j + F.r

def m (j : Nat) : Nat := j + F.r - 1

def InSet (k : Nat) (f g : Int) : Prop :=
  Holds (F.E (k % F.per)) (F.b ^ (k + 1) * f) (F.b ^ (k + 1) * g) (F.M * F.a ^ k)

def TransOK (p j : Nat) (c : Int) : Prop :=
  ∀ X Y s, 0 < s → Holds (F.E p) X Y s →
    Holds (F.E ((p + F.L j) % F.per)) (F.b ^ F.L j * (2 ^ (F.L j - j) * Y))
      (F.b ^ F.L j * ((1 + 2 * c) * Y - 2 ^ j * X)) (s * (2 ^ F.L j * F.a ^ F.L j))

def Case (k : Nat) (s : Sp) : Prop :=
  s.g = 0 ∨ (s.d = F.r ∧ F.InSet k s.f s.g) ∨
  (∃ i : Nat, 1 ≤ i ∧ i ≤ k ∧ s.d = F.r + 2 * i ∧ F.InSet (k - i) s.f (2 ^ i * s.g)) ∨
  (∃ j i : Nat, ∃ c : Int, j + 1 + i ≤ k ∧ i < F.m j ∧ s.d = 2 - F.r - 2 * j + 2 * i ∧ 0 ≤ c ∧ c < 2 ^ i ∧
    F.InSet (k - (j + 1 + i)) (s.f * (1 + 2 * c) - 2 ^ (i + 1) * s.g) (2 ^ j * s.f))

structure Hyp : Prop where
  r1 : 1 ≤ F.r
  r2 : F.r ≤ 2
  per : 0 < F.per
  a : 0 < F.a
  b : 0 < F.b
  M : 0 < F.M
  trans : ∀ p j c, p < F.per → 0 ≤ c → c < 2 ^ F.m j → F.TransOK p j c

variable {F}

theorem inset_congr {k k' : Nat} {f f' g g' : Int} (h : F.InSet k f g) (hk : k = k') (hf : f = f') (hg : g = g') :
    F.InSet k' f' g' := by
  subst hk hf hg; exact h

theorem cycle_done (H : F.Hyp) {k0 j : Nat} {c f0 g0 f g : Int} (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j)
    (hin : F.InSet k0 f0 g0) (hf : 2 ^ F.L j * f = 2 ^ (F.L j - j) * g0)
    (hg : 2 ^ F.L j * g = (1 + 2 * c) * g0 - 2 ^ j * f0) : F.InSet (k0 + F.L j) f g := by
  have hT := H.trans (k0 % F.per) j c (Nat.mod_lt _ H.per) hc0 hc1
  have hs : (0 : Int) < F.M * F.a ^ k0 := Int.mul_pos H.M (Int.pow_pos H.a)
  have h1 := hT _ _ _ hs hin
  unfold InSet
  rw [Nat.mod_add_mod] at h1
  intro t ht
  have h2 := h1 t ht
  have hP : (0 : Int) < 2 ^ F.L j := Int.pow_pos (by decide)
  have hpb : F.b ^ (k0 + F.L j + 1) = F.b ^ (k0 + 1) * F.b ^ F.L j := by
    rw [← pow_add]; congr 1; omega
  have hpa : F.a ^ (k0 + F.L j) = F.a ^ k0 * F.a ^ F.L j := pow_add _ _ _
  rw [hpb, hpa]
  apply Int.le_of_mul_le_mul_left _ hP
  have e1 : 2 ^ F.L j * (t.1 * (F.b ^ (k0 + 1) * F.b ^ F.L j * f) + t.2.1 * (F.b ^ (k0 + 1) * F.b ^ F.L j * g)) =
      t.1 * (F.b ^ F.L j * (2 ^ (F.L j - j) * (F.b ^ (k0 + 1) * g0))) +
      t.2.1 * (F.b ^ F.L j * ((1 + 2 * c) * (F.b ^ (k0 + 1) * g0) - 2 ^ j * (F.b ^ (k0 + 1) * f0))) := by
    linear_combination (t.1 * F.b ^ (k0 + 1) * F.b ^ F.L j) * hf + (t.2.1 * F.b ^ (k0 + 1) * F.b ^ F.L j) * hg
  have e2 : 2 ^ F.L j * (F.M * (F.a ^ k0 * F.a ^ F.L j) * t.2.2) =
      F.M * F.a ^ k0 * (2 ^ F.L j * F.a ^ F.L j) * t.2.2 := by ring
  rw [e1, e2]
  exact h2

theorem two_pow_succ (i : Nat) : (2 : Int) ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring

theorem step_case (H : F.Hyp) {k : Nat} {s : Sp} (hodd : s.f % 2 = 1) (h : F.Case k s) :
    F.Case (k + 1) (hddivstep s) := by
  have hr1 := H.r1
  have hr2 := H.r2
  rcases s with ⟨d, f, g, u, v, q, r⟩
  simp only at hodd
  rcases h with hg | ⟨hd, hin⟩ | ⟨i, hi1, hik, hd, hin⟩ | ⟨j, i, c, hk, hi, hd, hc0, hc1, hin⟩
  · simp only at hg
    subst hg
    left
    unfold hddivstep
    simp
  · simp only at hd hin
    unfold hddivstep
    split
    · rename_i hc
      simp only at hc
      by_cases hr : F.r = 1
      · right; left
        refine ⟨by simp only; omega, ?_⟩
        have hm : F.m 0 = 0 := by simp only [m]; omega
        have hL : F.L 0 = 1 := by simp only [L]; omega
        have := cycle_done H (j := 0) (c := 0) (le_refl _) (by rw [hm]; decide) hin
          (f := g) (g := (g - f) / 2) (by rw [hL]) (by rw [hL]; simp only [pow_one, pow_zero, Int.mul_zero, Int.add_zero, one_mul]; omega)
        rw [hL] at this
        exact this
      · right; right; right
        have hr' : F.r = 2 := by omega
        refine ⟨0, 0, 0, by omega, by simp [m]; omega, by simp only; omega, le_refl _, by decide, ?_⟩
        refine inset_congr hin (by omega) (by simp only; omega) (by simp)
    · rename_i hc
      split
      · rename_i hgo
        exfalso; simp only at hc hgo; omega
      · rename_i hge
        right; right; left
        simp only at hge
        refine ⟨1, le_refl _, by omega, by simp only; omega, ?_⟩
        refine inset_congr hin (by omega) rfl (by simp only; omega)
  · simp only at hd hin
    unfold hddivstep
    split
    · rename_i hc
      simp only at hc
      right; right; right
      refine ⟨i, 0, 0, by omega, by simp [m]; omega, by simp only; omega, le_refl _, by decide, ?_⟩
      refine inset_congr hin (by omega) (by simp only; omega) (by simp)
    · rename_i hc
      split
      · rename_i hgo
        exfalso; simp only at hc hgo; omega
      · rename_i hge
        right; right; left
        simp only at hge
        refine ⟨i + 1, by omega, by omega, by simp only; push_cast; omega, ?_⟩
        refine inset_congr hin (by omega) rfl ?_
        simp only
        rw [two_pow_succ]
        have : g = 2 * (g / 2) := by omega
        conv_lhs => rw [this]
        ring
  · simp only at hd hin
    have hm : F.m j = j + F.r - 1 := rfl
    have hdle : d ≤ 0 := by omega
    have hP : (0 : Int) < 2 ^ i := Int.pow_pos (by decide)
    have key : ∀ (bt : Int) (g' : Int), (bt = 0 ∨ bt = 1) → 2 * g' = g + bt * f →
        F.Case (k + 1) ⟨2 + d, f, g', 0, 0, 0, 0⟩ := by
      intro bt g' hbt hg'
      have hc'0 : 0 ≤ c + bt * 2 ^ i := by rcases hbt with rfl | rfl <;> omega
      have hc'1 : c + bt * 2 ^ i < 2 ^ (i + 1) := by rw [two_pow_succ]; rcases hbt with rfl | rfl <;> omega
      have hf0 : f * (1 + 2 * (c + bt * 2 ^ i)) - 2 ^ (i + 1 + 1) * g' = f * (1 + 2 * c) - 2 ^ (i + 1) * g := by
        rw [two_pow_succ (i + 1), two_pow_succ i]
        linear_combination (-(2 : Int) * 2 ^ i) * hg'
      by_cases hlast : i + 1 < F.m j
      · right; right; right
        refine ⟨j, i + 1, c + bt * 2 ^ i, by omega, hlast, by simp only; push_cast; omega, hc'0, hc'1, ?_⟩
        refine inset_congr hin (by omega) (by simp only; exact hf0.symm) rfl
      · right; left
        have hmi : F.m j = i + 1 := by omega
        have hLj : F.L j = j + (i + 1) + 1 := by simp only [L]; omega
        refine ⟨by simp only; omega, ?_⟩
        have := cycle_done H (k0 := k - (j + 1 + i)) (j := j) (c := c + bt * 2 ^ i) hc'0 (by rw [hmi]; exact hc'1) hin
          (f := f) (g := g') ?_ ?_
        · refine inset_congr this (by omega) rfl rfl
        · rw [← mul_assoc, ← pow_add]; congr 2; omega
        · rw [hLj, pow_add, pow_add, two_pow_succ i, pow_one]
          linear_combination ((2 : Int) * 2 ^ j * 2 ^ i) * hg'
    unfold hddivstep
    split
    · rename_i hc; exfalso; simp only at hc; omega
    · split
      · rename_i hc hgo
        simp only at hgo
        exact key 1 ((g + f) / 2) (Or.inr rfl) (by omega)
      · rename_i hc hge
        simp only at hge
        exact key 0 (g / 2) (Or.inl rfl) (by omega)

theorem case_iter (H : F.Hyp) (s0 : Sp) (h0 : s0.f % 2 = 1) (hc : F.Case 0 s0) :
    ∀ n, (iter hddivstep n s0).f % 2 = 1 ∧ F.Case n (iter hddivstep n s0) := by
  intro n
  induction n with
  | zero => exact ⟨h0, hc⟩
  | succ n ih => exact ⟨odd_step _ ih.1, step_case H ih.1 ih.2⟩

def tB (r s : Nat) : Nat := min s ((s + 2 - r) / 2)

structure EndHyp (B : Nat) (Yb : Nat → Int) : Prop where
  ybound : ∀ p, p < F.per → ∀ X Y s, 0 < s → Holds (F.E p) X Y s → Y ≤ s * Yb p ∧ -Y ≤ s * Yb p
  fin : ∀ k0, k0 ≤ B → F.M * F.a ^ k0 * Yb (k0 % F.per) < F.b ^ (k0 + 1) * 2 ^ tB F.r (B - k0)

theorem small_zero {P Q z : Int} (hP : 0 < P) (h1 : P * z ≤ Q) (h2 : -(P * z) ≤ Q) (h3 : Q < P) : z = 0 := by
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have : P * 1 ≤ P * (-z) := Int.mul_le_mul_of_nonneg_left (by omega) hP.le
    rw [Int.mul_neg] at this; omega
  · exact hz
  · have : P * 1 ≤ P * z := Int.mul_le_mul_of_nonneg_left (by omega) hP.le
    omega

theorem end_case (H : F.Hyp) {B : Nat} {Yb : Nat → Int} (hE : F.EndHyp B Yb) {s : Sp} (hodd : s.f % 2 = 1)
    (h : F.Case B s) : s.g = 0 := by
  have hpos : ∀ k : Nat, (0 : Int) < F.M * F.a ^ k := fun k => Int.mul_pos H.M (Int.pow_pos H.a)
  have hbp : ∀ k : Nat, (0 : Int) < F.b ^ k := fun k => Int.pow_pos H.b
  have h2p : ∀ k : Nat, (0 : Int) < 2 ^ k := fun k => Int.pow_pos (by decide)
  have mono : ∀ t u : Nat, t ≤ u → (2 : Int) ^ t ≤ 2 ^ u := fun t u htu => pow_le_pow_right₀ (by decide) htu
  rcases h with hg | ⟨_, hin⟩ | ⟨i, _, hik, _, hin⟩ | ⟨j, i, c, hk, hi, _, _, _, hin⟩
  · exact hg
  · obtain ⟨y1, y2⟩ := hE.ybound _ (Nat.mod_lt _ H.per) _ _ _ (hpos B) hin
    have hf := hE.fin B (le_refl _)
    simp only [tB, Nat.sub_self, Nat.zero_min, pow_zero, Int.mul_one] at hf
    exact small_zero (hbp (B + 1)) y1 y2 hf
  · obtain ⟨y1, y2⟩ := hE.ybound _ (Nat.mod_lt _ H.per) _ _ _ (hpos _) hin
    have hf := hE.fin (B - i) (by omega)
    have ht : tB F.r (B - (B - i)) ≤ i := by simp only [tB]; omega
    have hf' : F.M * F.a ^ (B - i) * Yb ((B - i) % F.per) < F.b ^ (B - i + 1) * 2 ^ i :=
      lt_of_lt_of_le hf (Int.mul_le_mul_of_nonneg_left (mono _ _ ht) (hbp _).le)
    refine small_zero (Int.mul_pos (hbp (B - i + 1)) (h2p i)) ?_ ?_ hf'
    · rw [← Int.mul_assoc] at y1; exact y1
    · rw [← Int.mul_assoc] at y2; exact y2
  · exfalso
    have hm : F.m j = j + F.r - 1 := rfl
    obtain ⟨y1, y2⟩ := hE.ybound _ (Nat.mod_lt _ H.per) _ _ _ (hpos _) hin
    have hf := hE.fin (B - (j + 1 + i)) (by omega)
    have ht : tB F.r (B - (B - (j + 1 + i))) ≤ j := by
      simp only [tB]; have := H.r1; omega
    have hf' : F.M * F.a ^ (B - (j + 1 + i)) * Yb ((B - (j + 1 + i)) % F.per) <
        F.b ^ (B - (j + 1 + i) + 1) * 2 ^ j :=
      lt_of_lt_of_le hf (Int.mul_le_mul_of_nonneg_left (mono _ _ ht) (hbp _).le)
    have hz := small_zero (Int.mul_pos (hbp _) (h2p j)) (by rw [← Int.mul_assoc] at y1; exact y1)
      (by rw [← Int.mul_assoc] at y2; exact y2) hf'
    rw [hz] at hodd
    exact absurd hodd (by decide)

theorem converge (H : F.Hyp) {B : Nat} {Yb : Nat → Int} (hE : F.EndHyp B Yb) (hMo : F.M % 2 = 1)
    (hstart : ∀ x, 0 ≤ x → x < F.M → F.InSet 0 F.M x) :
    ∀ x : Int, 0 ≤ x → x < F.M → ∀ s0 : Sp, s0.d = F.r → s0.f = F.M → s0.g = x →
      (iter hddivstep B s0).g = 0 := by
  intro x hx0 hx1 s0 hd hf hg
  have hc : F.Case 0 s0 := by
    right; left
    refine ⟨hd, ?_⟩
    rw [hf, hg]; exact hstart x hx0 hx1
  have := case_iter H s0 (by rw [hf]; exact hMo) hc B
  exact end_case H hE this.1 this.2

end Fam

end Converge
