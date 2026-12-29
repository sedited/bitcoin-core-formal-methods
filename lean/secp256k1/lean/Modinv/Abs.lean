import Divsteps.Proof

namespace Modinv

open Divsteps

def hinit (M x : Int) : Sp := ⟨1, M, x, 1, 0, 0, 1⟩

def hstate (M x : Int) (n : Nat) : Sp := iter hddivstep n (hinit M x)

theorem iter_add' {α : Type} (h : α → α) (m n : Nat) (a : α) : iter h (m + n) a = iter h n (iter h m a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, iter, ih]; rfl

theorem hd_congr (s s' : Sp) (hd : s.d = s'.d) (hf : s.f = s'.f) (hg : s.g = s'.g) :
    (hddivstep s).d = (hddivstep s').d ∧ (hddivstep s).f = (hddivstep s').f ∧ (hddivstep s).g = (hddivstep s').g := by
  rcases s with ⟨d, f, g, u, v, q, r⟩
  rcases s' with ⟨d', f', g', u', v', q', r'⟩
  simp only at hd hf hg
  subst hd hf hg
  unfold hddivstep
  split <;> (try split) <;> exact ⟨rfl, rfl, rfl⟩

theorem iter_congr (n : Nat) : ∀ s s' : Sp, s.d = s'.d → s.f = s'.f → s.g = s'.g →
    (iter hddivstep n s).d = (iter hddivstep n s').d ∧ (iter hddivstep n s).f = (iter hddivstep n s').f ∧
    (iter hddivstep n s).g = (iter hddivstep n s').g := by
  induction n with
  | zero => intro s s' hd hf hg; exact ⟨hd, hf, hg⟩
  | succ n ih =>
    intro s s' hd hf hg
    obtain ⟨a, b, c⟩ := ih s s' hd hf hg
    exact hd_congr _ _ a b c

theorem batch_state (M x : Int) (j : Nat) (zeta F G : Int) (hz : -2 * zeta - 1 = (hstate M x (59 * j)).d)
    (hF : F = (hstate M x (59 * j)).f) (hG : G = (hstate M x (59 * j)).g) :
    (spec zeta F G).d = (hstate M x (59 * (j + 1))).d ∧ (spec zeta F G).f = (hstate M x (59 * (j + 1))).f ∧
    (spec zeta F G).g = (hstate M x (59 * (j + 1))).g := by
  simp only [hstate, spec, Nat.mul_succ, iter_add']
  exact iter_congr 59 _ _ hz hF hG

theorem odd_step (s : Sp) (h : s.f % 2 = 1) : (hddivstep s).f % 2 = 1 := by
  unfold hddivstep
  split
  · rename_i hc; exact hc.2
  · split
    · exact h
    · exact h

theorem range_step (M : Int) (s : Sp) (ho : s.f % 2 = 1) (hf : -M < s.f ∧ s.f ≤ M) (hg : -M < s.g ∧ s.g < M) :
    (-M < (hddivstep s).f ∧ (hddivstep s).f ≤ M) ∧ (-M < (hddivstep s).g ∧ (hddivstep s).g < M) := by
  unfold hddivstep
  split
  · simp only; omega
  · split
    · simp only; omega
    · simp only; omega

theorem d_bound (s : Sp) (n : Nat) (h1 : -1 ≤ s.d) (h2 : s.d ≤ 1) :
    -(2 * (n : Int) + 1) ≤ (iter hddivstep n s).d ∧ (iter hddivstep n s).d ≤ 2 * n + 1 := by
  induction n with
  | zero => simp only [iter]; omega
  | succ n ih =>
    simp only [iter]
    rcases d_step (iter hddivstep n s) with h | h <;> omega

theorem dvd_half {c w : Int} (hc : c % 2 = 1) (hw : w % 2 = 0) : c ∣ w / 2 ↔ c ∣ w := by
  constructor
  · intro ⟨k, hk⟩
    exact ⟨2 * k, by rw [show w = 2 * (w / 2) by omega, hk, Int.mul_left_comm]⟩
  · intro ⟨k, hk⟩
    have hk2 : k % 2 = 0 := by
      have : (c * k) % 2 = 0 := by rw [← hk]; exact hw
      rw [Int.mul_emod, hc, Int.one_mul, Int.emod_emod_of_dvd _ (Int.dvd_refl 2)] at this
      exact this
    refine ⟨k / 2, ?_⟩
    rw [hk]
    have : k = 2 * (k / 2) := by omega
    rw [this, Int.mul_left_comm, Int.mul_ediv_cancel_left _ (by decide)]
    rw [← this]

theorem gcd_step (s : Sp) (hf : s.f % 2 = 1) (c : Int) (hc : c % 2 = 1) :
    (c ∣ (hddivstep s).f ∧ c ∣ (hddivstep s).g) ↔ (c ∣ s.f ∧ c ∣ s.g) := by
  unfold hddivstep
  split
  · rename_i h
    simp only
    rw [dvd_half hc (by omega)]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      have := Int.dvd_sub h1 h2
      rwa [show s.g - (s.g - s.f) = s.f by omega] at this
    · intro ⟨h1, h2⟩
      exact ⟨h2, Int.dvd_sub h2 h1⟩
  · split
    · rename_i h h'
      simp only
      rw [dvd_half hc (by omega)]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := Int.dvd_sub h2 h1
        rwa [show s.g + s.f - s.f = s.g by omega] at this
      · intro ⟨h1, h2⟩
        exact ⟨h1, Int.dvd_add h2 h1⟩
    · rename_i h h'
      simp only
      rw [dvd_half hc (by omega)]

structure HInv (M x : Int) (s : Sp) : Prop where
  fodd : s.f % 2 = 1
  fr : -M < s.f ∧ s.f ≤ M
  gr : -M < s.g ∧ s.g < M
  gcd : ∀ c : Int, c % 2 = 1 → ((c ∣ s.f ∧ c ∣ s.g) ↔ (c ∣ M ∧ c ∣ x))

theorem hinv_all (M x : Int) (hM : M % 2 = 1) (hx0 : 0 ≤ x) (hx1 : x < M) : ∀ n, HInv M x (hstate M x n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨hM, ?_, ?_, ?_⟩ <;> simp only [hstate, iter, hinit] <;> try omega
    intro c _; trivial
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [hstate, iter] at *
    obtain ⟨r1, r2⟩ := range_step M _ h1 h2 h3
    refine ⟨odd_step _ h1, r1, r2, ?_⟩
    intro c hc
    rw [gcd_step _ h1 c hc]
    exact h4 c hc

theorem hstate_zero (M : Int) : ∀ n, (hstate M 0 n).g = 0 ∧ (hstate M 0 n).f = M := by
  intro n
  induction n with
  | zero => simp [hstate, iter, hinit]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [hstate, iter] at *
    generalize iter hddivstep n (hinit M 0) = S at *
    unfold hddivstep
    rw [h1]
    simp [h2]

theorem final_f (M x : Int) (hM : M % 2 = 1) (hx0 : 0 ≤ x) (hx1 : x < M) (hg : (hstate M x 590).g = 0)
    (hgcd : Int.gcd x M = 1) : (hstate M x 590).f = 1 ∨ (hstate M x 590).f = -1 := by
  have hI := hinv_all M x hM hx0 hx1 590
  generalize hstate M x 590 = S at *
  obtain ⟨ho, -, -, hc⟩ := hI
  have := (hc _ ho).mp ⟨Int.dvd_refl _, by rw [hg]; exact Int.dvd_zero _⟩
  have h1 : S.f.natAbs ∣ Int.gcd x M := Int.dvd_gcd (Int.natAbs_dvd.mpr this.2) (Int.natAbs_dvd.mpr this.1)
  rw [hgcd, Nat.dvd_one] at h1
  omega

end Modinv
