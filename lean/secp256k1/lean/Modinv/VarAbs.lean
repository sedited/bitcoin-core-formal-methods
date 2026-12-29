import Modinv.Abs

namespace Modinv

open Divsteps

def vinit (eta F G : Int) : Sp := ⟨-2 * eta, F, G, 1, 0, 0, 1⟩

def vstate (eta F G : Int) (n : Nat) : Sp := iter hddivstep n (vinit eta F G)

def swapS (S : Sp) : Sp := ⟨-S.d, S.g, -S.f, S.q, S.r, -S.u, -S.v⟩

theorem lazy_iter : ∀ (z k : Nat) (S : Sp) (w : Int), 0 ≤ w → w < 2 ^ k → k ≤ z → S.f % 2 = 1 →
    (k = 0 ∨ S.d + 2 * k ≤ 2) → (2 : Int) ^ z ∣ S.g + w * S.f →
    iter hddivstep z S = ⟨S.d + 2 * z, S.f, (S.g + w * S.f) / 2 ^ z, 2 ^ z * S.u, 2 ^ z * S.v,
      S.q + w * S.u, S.r + w * S.v⟩ := by
  intro z
  induction z with
  | zero =>
    intro k S w hw0 hw hk _ _ _
    have : k = 0 := by omega
    subst this
    have : w = 0 := by simp at hw; omega
    subst this
    rcases S with ⟨d, f, g, u, v, q, r⟩
    simp [iter]
  | succ z ih =>
    intro k S w hw0 hw hk hf hkd hdv
    rw [iter_succ']
    have hP : (0 : Int) < 2 ^ z := Int.pow_pos (by decide)
    have hP2 : (2 : Int) ^ (z + 1) = 2 * 2 ^ z := by rw [Int.pow_succ]; omega
    rw [hP2] at hdv
    obtain ⟨c, hc⟩ := hdv
    rw [Int.mul_assoc] at hc
    rcases S with ⟨d, f, g, u, v, q, r⟩
    simp only at hf hkd hc ⊢
    by_cases hg : g % 2 = 1
    · have hwo : w % 2 = 1 := by
        have : (g + w * f) % 2 = 0 := by rw [hc]; exact Int.mul_emod_right _ _
        rcases (by omega : w % 2 = 0 ∨ w % 2 = 1) with h | h
        · have : (w * f) % 2 = 0 := by rw [Int.mul_emod, h]; simp
          omega
        · exact h
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at hw; omega
        · exact h
      have hd : d ≤ 0 := by omega
      have e1 : hddivstep ⟨d, f, g, u, v, q, r⟩ = ⟨2 + d, f, (g + f) / 2, 2 * u, 2 * v, q + u, r + v⟩ := by
        unfold hddivstep
        simp only [hg, and_true, show ¬ (0 < d) by omega, ite_false, ite_true]
      rw [e1]
      have hk2 : (2 : Int) ^ k = 2 * 2 ^ (k - 1) := by
        rw [← Int.pow_succ', show k - 1 + 1 = k by omega]
      have hw' : (w - 1) / 2 < 2 ^ (k - 1) := by omega
      have hgf : (g + f) / 2 + (w - 1) / 2 * f = 2 ^ z * c := by
        have e : w = 2 * ((w - 1) / 2) + 1 := by omega
        have e2 : g + f = 2 * ((g + f) / 2) := by omega
        generalize (w - 1) / 2 = w' at *
        generalize (g + f) / 2 = h at *
        subst e
        grind
      have := ih (k - 1) ⟨2 + d, f, (g + f) / 2, 2 * u, 2 * v, q + u, r + v⟩ ((w - 1) / 2) (by omega) hw' (by omega)
        hf (Or.inr (by simp only; omega)) ⟨c, hgf⟩
      rw [this]
      simp only [Sp.mk.injEq, true_and]
      have e : w = 2 * ((w - 1) / 2) + 1 := by omega
      generalize (w - 1) / 2 = w' at *
      subst e
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hgf, Int.mul_ediv_cancel_left _ (by omega), hc, hP2, ← Int.mul_assoc,
          Int.mul_ediv_cancel_left _ (by omega)]
      · rw [hP2]; grind
      · rw [hP2]; grind
      · grind
      · grind
    · have hwe : w % 2 = 0 := by
        have : (g + w * f) % 2 = 0 := by rw [hc]; exact Int.mul_emod_right _ _
        rcases (by omega : w % 2 = 0 ∨ w % 2 = 1) with h | h
        · exact h
        · have : (w * f) % 2 = 1 := by rw [Int.mul_emod, h, hf]; decide
          omega
      have e1 : hddivstep ⟨d, f, g, u, v, q, r⟩ = ⟨2 + d, f, g / 2, 2 * u, 2 * v, q, r⟩ := by
        unfold hddivstep
        simp only [hg, and_false, ite_false]
      rw [e1]
      have hgf : g / 2 + w / 2 * f = 2 ^ z * c := by
        have e : w = 2 * (w / 2) := by omega
        have e2 : g = 2 * (g / 2) := by omega
        generalize w / 2 = w' at *
        generalize g / 2 = h at *
        subst e e2
        grind
      have hk' : w / 2 < 2 ^ (k - 1) ∧ (k - 1 = 0 ∨ 2 + d + 2 * ((k - 1 : Nat) : Int) ≤ 2) := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at hw; refine ⟨by simp; omega, Or.inl rfl⟩
        · have hk2 : (2 : Int) ^ k = 2 * 2 ^ (k - 1) := by
            rw [← Int.pow_succ', show k - 1 + 1 = k by omega]
          refine ⟨by omega, Or.inr (by omega)⟩
      have := ih (k - 1) ⟨2 + d, f, g / 2, 2 * u, 2 * v, q, r⟩ (w / 2) (by omega) hk'.1 (by omega) hf
        hk'.2 ⟨c, hgf⟩
      rw [this]
      simp only [Sp.mk.injEq, true_and]
      have e : w = 2 * (w / 2) := by omega
      generalize w / 2 = w' at *
      subst e
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hgf, Int.mul_ediv_cancel_left _ (by omega), hc, hP2, ← Int.mul_assoc,
          Int.mul_ediv_cancel_left _ (by omega)]
      · rw [hP2]; grind
      · rw [hP2]; grind
      · grind
      · grind

theorem swap_step (S : Sp) (hd : 0 < S.d) (hf : S.f % 2 = 1) (hg : S.g % 2 = 1) :
    hddivstep (swapS S) = hddivstep S := by
  rcases S with ⟨d, f, g, u, v, q, r⟩
  simp only [swapS] at *
  unfold hddivstep
  have h : -f % 2 = 1 := by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (0 < -d ∧ -f % 2 = 1) by omega)), ite_eq_left_of_eq_true _ _ (eq_true h),
    ite_eq_left_of_eq_true _ _ (eq_true (show 0 < d ∧ g % 2 = 1 from ⟨hd, hg⟩))]
  simp only [Sp.mk.injEq, true_and]
  omega

theorem swap_iter (S : Sp) (hd : 0 < S.d) (hf : S.f % 2 = 1) (hg : S.g % 2 = 1) (z : Nat) (hz : 1 ≤ z) :
    iter hddivstep z (swapS S) = iter hddivstep z S := by
  obtain ⟨y, rfl⟩ : ∃ y, z = y + 1 := ⟨z - 1, by omega⟩
  rw [iter_succ', iter_succ', swap_step S hd hf hg]

theorem vd_bound (eta F G : Int) : ∀ n : Nat, (vstate eta F G n).d % 2 = 0 ∧
    -(2 * eta.natAbs + 2 * n : Int) ≤ (vstate eta F G n).d ∧ (vstate eta F G n).d ≤ 2 * eta.natAbs + 2 * n := by
  intro n
  induction n with
  | zero => simp only [vstate, iter, vinit]; omega
  | succ n ih =>
    simp only [vstate, iter] at *
    rcases d_step (iter hddivstep n (vinit eta F G)) with h | h <;> omega

theorem vsinv (eta F G : Int) (hF : F % 2 = 1) : ∀ n, SInv n F G (vstate eta F G n) := by
  intro n
  induction n with
  | zero =>
    simp only [vstate, iter, vinit]
    refine ⟨hF, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [AbsSum]
  | succ n ih => exact sinv_step ih

theorem vstate_zero (M : Int) : ∀ n, (vstate (-1) M 0 n).g = 0 ∧ (vstate (-1) M 0 n).f = M := by
  intro n
  induction n with
  | zero => simp [vstate, iter, vinit]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [vstate, iter] at *
    generalize iter hddivstep n (vinit (-1) M 0) = S at *
    unfold hddivstep
    rw [h1]
    simp [h2]

theorem g_stays (eta F G : Int) (n : Nat) (h : (vstate eta F G n).g = 0) : ∀ m, (vstate eta F G (n + m)).g = 0 := by
  intro m
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [← Nat.add_assoc]
    simp only [vstate, iter] at *
    generalize iter hddivstep (n + m) (vinit eta F G) = S at *
    unfold hddivstep
    rw [ih]
    simp

theorem hinv_allV (M x : Int) (hM : M % 2 = 1) (hx0 : 0 ≤ x) (hx1 : x < M) : ∀ n, HInv M x (vstate (-1) M x n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨hM, ?_, ?_, ?_⟩ <;> simp only [vstate, iter, vinit] <;> try omega
    intro c _; trivial
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [vstate, iter] at *
    obtain ⟨r1, r2⟩ := range_step M _ h1 h2 h3
    refine ⟨odd_step _ h1, r1, r2, ?_⟩
    intro c hc
    rw [gcd_step _ h1 c hc]
    exact h4 c hc

theorem final_fV (M x : Int) (n : Nat) (hM : M % 2 = 1) (hx0 : 0 ≤ x) (hx1 : x < M) (hg : (vstate (-1) M x n).g = 0)
    (hgcd : Int.gcd x M = 1) : (vstate (-1) M x n).f = 1 ∨ (vstate (-1) M x n).f = -1 := by
  have hI := hinv_allV M x hM hx0 hx1 n
  generalize vstate (-1) M x n = S at *
  obtain ⟨ho, -, -, hc⟩ := hI
  have := (hc _ ho).mp ⟨Int.dvd_refl _, by rw [hg]; exact Int.dvd_zero _⟩
  have h1 : S.f.natAbs ∣ Int.gcd x M := Int.dvd_gcd (Int.natAbs_dvd.mpr this.2) (Int.natAbs_dvd.mpr this.1)
  rw [hgcd, Nat.dvd_one] at h1
  omega

theorem batch_stateV (M x : Int) (j : Nat) (eta F G : Int) (hz : -2 * eta = (vstate (-1) M x (62 * j)).d)
    (hF : F = (vstate (-1) M x (62 * j)).f) (hG : G = (vstate (-1) M x (62 * j)).g) :
    (vstate eta F G 62).d = (vstate (-1) M x (62 * (j + 1))).d ∧
    (vstate eta F G 62).f = (vstate (-1) M x (62 * (j + 1))).f ∧
    (vstate eta F G 62).g = (vstate (-1) M x (62 * (j + 1))).g := by
  simp only [vstate, Nat.mul_succ, iter_add']
  exact iter_congr 62 _ _ hz hF hG

end Modinv
