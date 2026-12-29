import Field.Inv

namespace Field

open Prime

def fsP : List (Nat × Nat) :=
  [(2, 1), (3, 1), (7, 1), (13441, 1), (205115282021455665897114700593932402728804164701536103180137503955397371, 1)]

theorem fsP_prime : ∀ x ∈ fsP, IsPrime x.1 :=
  allP_cons prime_two (allP_cons c0 (allP_cons c2 (allP_cons c33 (allP_cons c46 allP_nil))))

theorem fsP_nodup : (fsP.map Prod.fst).Nodup := by decide

theorem fsP_prod : prodF fsP = P - 1 := by rw [P_eq]; rfl

theorem cert_P : checkB P 3 fsP = true := by rw [P_eq]; decide +kernel

theorem P_prime : IsPrime P := by rw [P_eq]; exact prime_p

theorem P_gt : 2 < P := by rw [P_eq]; decide

theorem gen_full : 3 ^ (P - 1) % P = 1 := by
  have hc := cert_P
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rw [← powMod_spec _ _ _ (by rw [P_eq]; decide)]
  exact hc.1.2

theorem gen_part : ∀ x ∈ fsP, Nat.gcd (3 ^ ((P - 1) / x.1) % P - 1) P = 1 := by
  have hc := cert_P
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  intro x hx
  rw [← powMod_spec _ _ _ (by have := Nat.div_le_self (P - 1) x.1; rw [P_eq] at this ⊢; omega)]
  exact hc.2 x hx

theorem gen_order_g (Q : Nat) (fs : List (Nat × Nat)) (hQ : 2 < Q) (hp : ∀ x ∈ fs, IsPrime x.1)
    (hnd : (fs.map Prod.fst).Nodup) (hprod : prodF fs = Q - 1) (hfull : 3 ^ (Q - 1) % Q = 1)
    (hpart : ∀ x ∈ fs, Nat.gcd (3 ^ ((Q - 1) / x.1) % Q - 1) Q = 1)
    (k : Nat) (h0 : 0 < k) (h1 : k < Q - 1) : 3 ^ k % Q ≠ 1 := by
  intro hk
  have hg := pow_gcd_one 3 Q (by omega) _ _ hk hfull
  have hgpos : 0 < Nat.gcd k (Q - 1) := Nat.gcd_pos_of_pos_left _ h0
  have hgle : Nat.gcd k (Q - 1) ≤ k := Nat.le_of_dvd h0 (Nat.gcd_dvd_left _ _)
  have hex : ∃ x ∈ fs, Nat.gcd k (Q - 1) ∣ (Q - 1) / x.1 := by
    apply Classical.byContradiction
    intro hne
    have hdiv : prodF fs ∣ Nat.gcd k (Q - 1) := by
      apply prodF_dvd _ fs hp hnd
      intro x hx
      apply qpow_dvd (hp x hx) (Nat.gcd_dvd_right _ _)
        (Nat.dvd_trans (mem_dvd_prodF fs x hx) (by rw [hprod]; exact Nat.dvd_refl _))
      intro hd
      exact hne ⟨x, hx, hd⟩
    rw [hprod] at hdiv
    have := Nat.le_of_dvd hgpos hdiv
    omega
  obtain ⟨x, hx, hd⟩ := hex
  have h1 := pow_dvd_one 3 Q _ _ (by omega) hg hd
  have h2 := hpart x hx
  rw [h1, Nat.sub_self, Nat.gcd_zero_left] at h2
  omega

theorem pow_nz_g (Q : Nat) (hQ : 2 < Q) (hfull : 3 ^ (Q - 1) % Q = 1) (i : Nat) : 3 ^ i % Q ≠ 0 := by
  intro h
  have e : 3 ^ (i * (Q - 1)) % Q = 1 := by
    rw [Nat.pow_mul', Nat.pow_mod, hfull, Nat.one_pow]; exact Nat.one_mod_eq_one.mpr (by omega)
  have e2 : 3 ^ (i * (Q - 1)) = 3 ^ i * 3 ^ (i * (Q - 1) - i) := by
    rw [← Nat.pow_add]; congr 1
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp
    · have : i ≤ i * (Q - 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  rw [e2, Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod] at e
  omega

theorem gen_inj_g (Q : Nat) (hQ : 2 < Q) (hfull : 3 ^ (Q - 1) % Q = 1)
    (hord : ∀ k, 0 < k → k < Q - 1 → 3 ^ k % Q ≠ 1)
    (i j : Nat) (hij : i < j) (hj : j < Q - 1) : 3 ^ i % Q ≠ 3 ^ j % Q := by
  intro hf
  have e1 : 3 ^ (Q - 1) = 3 ^ i * 3 ^ (Q - 1 - i) := by rw [← Nat.pow_add]; congr 1; omega
  have e2 : 3 ^ j = 3 ^ i * 3 ^ (j - i) := by rw [← Nat.pow_add]; congr 1; omega
  have : 3 ^ (j - i) % Q = 3 ^ (j - i) * (3 ^ i * 3 ^ (Q - 1 - i)) % Q := by
    rw [Nat.mul_mod (3 ^ (j - i)), ← e1, hfull, Nat.mul_one, Nat.mod_mod]
  have hji : 3 ^ (j - i) % Q = 1 := by
    rw [this, ← Nat.mul_assoc, Nat.mul_comm (3 ^ (j - i)), ← e2, Nat.mul_mod, ← hf, ← Nat.mul_mod, ← e1, hfull]
  exact hord (j - i) (by omega) (by omega) hji

theorem gen_surj_g (Q : Nat) (hQ : 2 < Q) (hfull : 3 ^ (Q - 1) % Q = 1)
    (hord : ∀ k, 0 < k → k < Q - 1 → 3 ^ k % Q ≠ 1)
    (a : Nat) (h0 : 0 < a) (h1 : a < Q) : ∃ k, k < Q - 1 ∧ 3 ^ k % Q = a := by
  apply Classical.byContradiction
  intro hne
  have hmiss : ∀ k, k < Q - 1 → 3 ^ k % Q ≠ a := fun k hk he => hne ⟨k, hk, he⟩
  let f : Nat → Nat := fun k => if 3 ^ k % Q < a then 3 ^ k % Q - 1 else 3 ^ k % Q - 2
  have hr : ∀ i < Q - 1, f i < Q - 2 := by
    intro i hi
    have := Nat.mod_lt (3 ^ i) (show Q > 0 by omega)
    have := pow_nz_g Q hQ hfull i
    have := hmiss i hi
    simp only [f]
    split <;> omega
  have hinj : ∀ i < Q - 1, ∀ j < Q - 1, f i = f j → i = j := by
    intro i hi j hj e
    have := pow_nz_g Q hQ hfull i
    have := pow_nz_g Q hQ hfull j
    have := hmiss i hi
    have := hmiss j hj
    have hij : 3 ^ i % Q = 3 ^ j % Q := by
      simp only [f] at e
      split at e <;> split at e <;> omega
    apply Classical.byContradiction
    intro hn
    rcases Nat.lt_or_gt_of_ne hn with h | h
    · exact gen_inj_g Q hQ hfull hord i j h hj hij
    · exact gen_inj_g Q hQ hfull hord j i h hi hij.symm
  have := pigeon (Q - 1) (Q - 2) f hr hinj
  omega

theorem fermat_g (Q : Nat) (hQ : 2 < Q) (hfull : 3 ^ (Q - 1) % Q = 1)
    (hord : ∀ k, 0 < k → k < Q - 1 → 3 ^ k % Q ≠ 1) (a : Nat) (ha : a % Q ≠ 0) : a ^ (Q - 1) % Q = 1 := by
  obtain ⟨k, -, hk⟩ := gen_surj_g Q hQ hfull hord (a % Q) (by omega) (Nat.mod_lt _ (by omega))
  rw [Nat.pow_mod, ← hk, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul, Nat.pow_mod, hfull, Nat.one_pow]
  exact Nat.one_mod_eq_one.mpr (by omega)

theorem fermat (a : Nat) (ha : a % P ≠ 0) : a ^ (P - 1) % P = 1 :=
  fermat_g P P_gt gen_full (gen_order_g P fsP P_gt fsP_prime fsP_nodup fsP_prod gen_full gen_part) a ha

theorem mod_succ_one (Q x : Nat) (hQ : 1 < Q) (h : (x + 1) % Q = 1) : x % Q = 0 := by
  rw [Nat.add_mod, Nat.one_mod_eq_one.mpr (by omega)] at h
  have hx := Nat.mod_lt x (show Q > 0 by omega)
  rcases Nat.lt_or_ge (x % Q + 1) Q with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h; omega
  · have : x % Q + 1 = Q := by omega
    rw [this, Nat.mod_self] at h
    omega

theorem sq_eq_one_g (Q : Nat) (hQ : 2 < Q) (hpr : IsPrime Q) (x : Nat) (hx : x < Q) (h : x * x % Q = 1) :
    x = 1 ∨ x = Q - 1 := by
  have hx0 : x ≠ 0 := by intro e; subst e; simp at h
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  have e : (y + 1) * (y + 1) = y * (y + 2) + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  have hd : Q ∣ y * (y + 2) := by
    rw [e] at h
    exact Nat.dvd_of_mod_eq_zero (mod_succ_one Q _ (by omega) h)
  rcases Nat.eq_zero_or_pos y with h0 | h0
  · left; omega
  by_cases hy : Q ∣ y
  · have := Nat.le_of_dvd h0 hy
    omega
  · have := Nat.Coprime.dvd_of_dvd_mul_left (coprime_of_prime hpr hy) hd
    have := Nat.le_of_dvd (by omega) this
    right; omega

theorem sq_eq_one_P (x : Nat) (hx : x < P) (h : x * x % P = 1) : x = 1 ∨ x = P - 1 :=
  sq_eq_one_g P P_gt P_prime x hx h

def IsSq (a : Nat) : Prop := ∃ y, y * y % P = a % P

def HE : Nat := (P - 1) / 2

theorem HE_two : HE * 2 = P - 1 := by rw [HE, P_eq]

def QE : Nat := (P + 1) / 4

theorem QE_two : QE * 2 = HE + 1 := by rw [QE, HE, P_eq]

theorem QE_even : QE = (QE / 2) * 2 := by rw [QE, P_eq]

theorem P_odd : P % 2 = 1 := by rw [P_eq]

theorem sqrt_math_g (Q H E2 : Nat) (hQ : 2 < Q) (hodd : Q % 2 = 1) (hH : H * 2 = Q - 1) (hE : E2 = H + 1) (hE2 : E2 % 2 = 0)
    (ferm : ∀ a, a % Q ≠ 0 → a ^ (Q - 1) % Q = 1)
    (sq1 : ∀ x, x < Q → x * x % Q = 1 → x = 1 ∨ x = Q - 1) (A : Nat) :
    ((A ^ E2 % Q = A % Q) ↔ ∃ y, y * y % Q = A % Q) ∧ (¬ (A ^ E2 % Q = A % Q) → (A ^ E2 + A) % Q = 0) ∧
      (A % Q ≠ 0 → (A ^ H % Q = 1 ∨ A ^ H % Q = Q - 1)) := by
  have e : A ^ E2 = A * A ^ H := by rw [hE, Nat.pow_succ, Nat.mul_comm]
  have hA := Nat.mod_lt A (show Q > 0 by omega)
  have epm : A % Q ≠ 0 → (A ^ H % Q = 1 ∨ A ^ H % Q = Q - 1) := by
    intro hz
    apply sq1 _ (Nat.mod_lt _ (by omega))
    rw [← Nat.mul_mod, ← Nat.pow_add, show H + H = Q - 1 by omega]
    exact ferm A hz
  have esq : A % Q ≠ 0 → (∃ y, y * y % Q = A % Q) → A ^ H % Q = 1 := by
    intro hz ⟨y, hy⟩
    have hy0 : y % Q ≠ 0 := by
      intro h0
      rw [Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod] at hy
      exact hz hy.symm
    rw [Nat.pow_mod, ← hy, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm, hH]
    exact ferm y hy0
  refine ⟨?_, ?_, epm⟩
  · by_cases hz : A % Q = 0
    · have h0 : A ^ E2 % Q = 0 := by rw [e, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
      exact ⟨fun _ => ⟨0, by simp [hz]⟩, fun _ => by rw [h0, hz]⟩
    · constructor
      · intro h
        refine ⟨A ^ (E2 / 2), ?_⟩
        rw [← Nat.pow_add, show E2 / 2 + E2 / 2 = E2 by omega]
        exact h
      · intro hs
        rw [e, Nat.mul_mod, esq hz hs, Nat.mul_one, Nat.mod_mod]
  · intro hne
    by_cases hz : A % Q = 0
    · exact absurd (by rw [e, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]) hne
    rcases epm hz with h1 | h1
    · exact absurd (by rw [e, Nat.mul_mod, h1, Nat.mul_one, Nat.mod_mod]) hne
    · rw [Nat.add_mod, e, Nat.mul_mod, h1]
      have : A % Q * (Q - 1) % Q = (Q - A % Q) % Q := by
        have : A % Q * (Q - 1) = (A % Q - 1) * Q + (Q - A % Q) := by
          rw [Nat.mul_sub, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
          have : A % Q ≤ A % Q * Q := Nat.le_mul_of_pos_right _ (by omega)
          have : 0 < A % Q := by omega
          have : Q ≤ A % Q * Q := Nat.le_mul_of_pos_left _ (by omega)
          omega
        rw [this, Nat.mul_add_mod_self_right]
      rw [this, Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt hA), Nat.mod_self]

end Field
