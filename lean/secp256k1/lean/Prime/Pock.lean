namespace Prime

def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

def powModAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m, acc => acc % m
  | fuel + 1, a, e, m, acc =>
    if e = 0 then acc % m else powModAux fuel (a * a % m) (e / 2) m (if e % 2 = 1 then acc * a % m else acc)

def powMod (a e m : Nat) : Nat := powModAux 300 a e m 1

def prodF : List (Nat × Nat) → Nat
  | [] => 1
  | (q, e) :: t => q ^ e * prodF t

theorem powModAux_spec (m : Nat) : ∀ fuel a e acc, e < 2 ^ fuel → powModAux fuel a e m acc = acc * a ^ e % m := by
  intro fuel
  induction fuel with
  | zero => intro a e acc he; simp at he; subst he; simp [powModAux]
  | succ k ih =>
    intro a e acc he
    unfold powModAux
    by_cases h0 : e = 0
    · simp [h0]
    · rw [ite_eq_right h0, ih _ _ _ (by rw [Nat.pow_succ] at he; omega)]
      have hk : e = 2 * (e / 2) + e % 2 := by omega
      have hp : (a * a % m) ^ (e / 2) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, Nat.pow_mul, Nat.pow_two]
      rw [Nat.mul_mod, hp]
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · rw [ite_eq_right (by omega), ← Nat.mul_mod]
        conv => rhs; rw [hk, h, Nat.add_zero]
      · rw [ite_eq_left h, Nat.mod_mod, ← Nat.mul_mod]
        conv => rhs; rw [hk, h, Nat.pow_succ]
        rw [Nat.mul_assoc, Nat.mul_comm a]

theorem powMod_spec (a e m : Nat) (he : e < 2 ^ 300) : powMod a e m = a ^ e % m := by
  rw [powMod, powModAux_spec m 300 a e 1 he, Nat.one_mul]

theorem pigeon : ∀ m m' (f : Nat → Nat), (∀ i < m, f i < m') → (∀ i < m, ∀ j < m, f i = f j → i = j) → m ≤ m' := by
  intro m
  induction m with
  | zero => intros; omega
  | succ k ih =>
    intro m' f hr hi
    have hk := hr k (by omega)
    obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
    have := ih m'' (fun i => if f i = m'' then f k else f i) ?_ ?_
    · omega
    · intro i hik
      by_cases h : f i = m''
      · rw [ite_eq_left h]
        have : f k ≠ m'' := fun e => absurd (hi i (by omega) k (by omega) (h.trans e.symm)) (by omega)
        omega
      · rw [ite_eq_right h]; have := hr i (by omega); omega
    · intro i hik j hjk e
      by_cases h1 : f i = m'' <;> by_cases h2 : f j = m'' <;> simp only [h1, h2, ite_true, ite_false] at e
      · exact hi i (by omega) j (by omega) (h1.trans h2.symm)
      · exact absurd (hi k (by omega) j (by omega) e) (by omega)
      · exact absurd (hi i (by omega) k (by omega) e) (by omega)
      · exact hi i (by omega) j (by omega) e

theorem pigeon_ex (m m' : Nat) (f : Nat → Nat) (hr : ∀ i < m, f i < m') (hlt : m' < m) :
    ∃ i j, i < j ∧ j < m ∧ f i = f j := by
  apply Classical.byContradiction
  intro hne
  have := pigeon m m' f hr (by
    intro i hi j hj e
    apply Classical.byContradiction
    intro hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hne ⟨i, j, h, hj, e⟩
    · exact hne ⟨j, i, h, hi, e.symm⟩)
  omega

theorem pow_gcd_one (a d : Nat) (hd : 1 < d) : ∀ x y, a ^ x % d = 1 → a ^ y % d = 1 → a ^ Nat.gcd x y % d = 1 := by
  intro x y
  induction x, y using Nat.gcd.induction with
  | H0 n => intro _ h; rw [Nat.gcd_zero_left]; exact h
  | H1 m n _ ih =>
    intro hm hn
    rw [Nat.gcd_rec]
    apply ih _ hm
    have e : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
    rw [e, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod, hm, Nat.one_pow] at hn
    rw [Nat.one_mod_eq_one.mpr (by omega), Nat.one_mul, Nat.mod_mod] at hn
    exact hn

theorem pow_dvd_one (a d g E : Nat) (hd : 1 < d) (hg : a ^ g % d = 1) (h : g ∣ E) : a ^ E % d = 1 := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.pow_mul, Nat.pow_mod, hg, Nat.one_pow]
  exact Nat.one_mod_eq_one.mpr (by omega)

theorem coprime_of_prime {q m : Nat} (hq : IsPrime q) (h : ¬ q ∣ m) : Nat.Coprime q m := by
  rcases hq.2 _ (Nat.gcd_dvd_left q m) with e | e
  · exact e
  · exact absurd (e ▸ Nat.gcd_dvd_right q m) h

theorem mem_dvd_prodF : ∀ fs : List (Nat × Nat), ∀ x ∈ fs, x.1 ^ x.2 ∣ prodF fs := by
  intro fs
  induction fs with
  | nil => intro x hx; simp at hx
  | cons y t ih =>
    intro x hx
    obtain ⟨q, e⟩ := y
    simp only [prodF]
    rcases List.mem_cons.mp hx with h | h
    · subst h; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih x h) (Nat.dvd_mul_left _ _)

theorem coprime_prodF (q e : Nat) (hq : IsPrime q) : ∀ fs : List (Nat × Nat), (∀ x ∈ fs, IsPrime x.1) →
    q ∉ fs.map Prod.fst → Nat.Coprime (q ^ e) (prodF fs) := by
  intro fs
  induction fs with
  | nil => intros; simp [prodF]
  | cons y t ih =>
    intro hp hn
    obtain ⟨q', e'⟩ := y
    simp only [prodF]
    have hq' := hp _ (List.mem_cons_self ..)
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow
      apply coprime_of_prime hq
      intro hd
      rcases hq'.2 q hd with h | h
      · have := hq.1; omega
      · exact hn.1 h
    · exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hn.2

theorem prodF_dvd (g : Nat) : ∀ fs : List (Nat × Nat), (∀ x ∈ fs, IsPrime x.1) → (fs.map Prod.fst).Nodup →
    (∀ x ∈ fs, x.1 ^ x.2 ∣ g) → prodF fs ∣ g := by
  intro fs
  induction fs with
  | nil => intros; simp [prodF]
  | cons y t ih =>
    intro hp hnd hd
    obtain ⟨q, e⟩ := y
    simp only [prodF]
    simp only [List.map_cons, List.nodup_cons] at hnd
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · exact coprime_prodF q e (hp _ (List.mem_cons_self ..)) t (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hnd.1
    · exact hd _ (List.mem_cons_self ..)
    · exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hnd.2 (fun x hx => hd x (List.mem_cons_of_mem _ hx))

theorem qpow_dvd {N g q e : Nat} (hq : IsPrime q) (hg : g ∣ N) (hqe : q ^ e ∣ N) (hn : ¬ g ∣ N / q) : q ^ e ∣ g := by
  obtain ⟨m, rfl⟩ := hg
  have hm : ¬ q ∣ m := by
    rintro ⟨c, rfl⟩
    apply hn
    rw [Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by have := hq.1; omega)]
    exact Nat.dvd_mul_right _ _
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left e (coprime_of_prime hq hm)) hqe

theorem pock (n a : Nat) (fs : List (Nat × Nat)) (h2 : 2 ≤ n) (hp : ∀ x ∈ fs, IsPrime x.1)
    (hnd : (fs.map Prod.fst).Nodup) (hF : prodF fs ∣ n - 1) (hsq : n ≤ prodF fs * prodF fs)
    (ha : a ^ (n - 1) % n = 1) (hq : ∀ x ∈ fs, Nat.gcd (a ^ ((n - 1) / x.1) % n - 1) n = 1) : IsPrime n := by
  have key : ∀ d, 2 ≤ d → d ∣ n → prodF fs + 1 ≤ d := by
    intro d hd hdn
    have had : a ^ (n - 1) % d = 1 := by
      rw [← Nat.mod_mod_of_dvd _ hdn, ha]; exact Nat.one_mod_eq_one.mpr (by omega)
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
    have hnz : ∀ i, i ≤ n - 1 → a ^ i % d ≠ 0 := by
      intro i hi h0
      have e : a ^ (n - 1) = a ^ i * a ^ (n - 1 - i) := by rw [← Nat.pow_add]; congr 1; omega
      rw [e, Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod] at had
      omega
    obtain ⟨i, j, hij, hjd, hf⟩ := pigeon_ex d (d - 1) (fun i => a ^ i % d - 1)
      (fun i hi => by have := Nat.mod_lt (a ^ i) (show d > 0 by omega); have := hnz i (by omega); omega) (by omega)
    have hf' : a ^ i % d = a ^ j % d := by have := hnz i (by omega); have := hnz j (by omega); omega
    have hji : a ^ (j - i) % d = 1 := by
      have e1 : a ^ (n - 1) = a ^ i * a ^ (n - 1 - i) := by rw [← Nat.pow_add]; congr 1; omega
      have e2 : a ^ j = a ^ i * a ^ (j - i) := by rw [← Nat.pow_add]; congr 1; omega
      have : a ^ (j - i) % d = a ^ (j - i) * (a ^ i * a ^ (n - 1 - i)) % d := by
        rw [Nat.mul_mod (a ^ (j - i)), ← e1, had, Nat.mul_one, Nat.mod_mod]
      rw [this, ← Nat.mul_assoc, Nat.mul_comm (a ^ (j - i)), ← e2, Nat.mul_mod, ← hf', ← Nat.mul_mod, ← e1, had]
    have hg := pow_gcd_one a d (by omega) _ _ hji had
    have hgpos : 0 < Nat.gcd (j - i) (n - 1) := Nat.gcd_pos_of_pos_left _ (by omega)
    have hgle : Nat.gcd (j - i) (n - 1) ≤ j - i := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    have hdiv : prodF fs ∣ Nat.gcd (j - i) (n - 1) := by
      apply prodF_dvd _ fs hp hnd
      intro x hx
      apply qpow_dvd (hp x hx) (Nat.gcd_dvd_right _ _) (Nat.dvd_trans (mem_dvd_prodF fs x hx) hF)
      intro hgd
      have h1 := pow_dvd_one a d _ _ (by omega) hg hgd
      have h3 := hq x hx
      have hx1 : (a ^ ((n - 1) / x.1) % n) % d = 1 := by rw [Nat.mod_mod_of_dvd _ hdn]; exact h1
      have hpos : 1 ≤ a ^ ((n - 1) / x.1) % n := by
        rcases Nat.eq_zero_or_pos (a ^ ((n - 1) / x.1) % n) with h | h
        · rw [h] at hx1; simp at hx1
        · exact h
      have hdx : d ∣ a ^ ((n - 1) / x.1) % n - 1 := by
        apply Nat.dvd_of_mod_eq_zero
        have := Nat.div_add_mod (a ^ ((n - 1) / x.1) % n) d
        rw [hx1] at this
        rw [← this, Nat.add_sub_cancel, Nat.mul_mod_right]
      have := Nat.dvd_gcd hdx hdn
      rw [h3] at this
      have := Nat.le_of_dvd (by decide) this
      omega
    have := Nat.le_of_dvd hgpos hdiv
    omega
  refine ⟨h2, fun d hd => ?_⟩
  have hn0 : 0 < n := by omega
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0; have := Nat.eq_zero_of_zero_dvd hd; omega
  rcases (by omega : d = 1 ∨ 2 ≤ d) with h1 | h1
  · exact Or.inl h1
  obtain ⟨c, hc⟩ := hd
  rcases Nat.eq_zero_or_pos c with hc0 | hc0
  · subst hc0; omega
  rcases (by omega : c = 1 ∨ 2 ≤ c) with hc1 | hc1
  · subst hc1; right; omega
  have k1 := key d h1 ⟨c, hc⟩
  have k2 := key c hc1 ⟨d, by rw [Nat.mul_comm]; exact hc⟩
  have := Nat.mul_le_mul k1 k2
  rw [← hc] at this
  have : prodF fs * prodF fs < (prodF fs + 1) * (prodF fs + 1) := Nat.mul_self_lt_mul_self (by omega)
  omega

def checkB (n a : Nat) (fs : List (Nat × Nat)) : Bool :=
  decide (2 ≤ n) && decide ((fs.map Prod.fst).Nodup) && decide (n < 2 ^ 300) && (n - 1) % prodF fs == 0 &&
    decide (n ≤ prodF fs * prodF fs) && powMod a (n - 1) n == 1 &&
    fs.all (fun x => Nat.gcd (powMod a ((n - 1) / x.1) n - 1) n == 1)

theorem pock_check (n a : Nat) (fs : List (Nat × Nat)) (hp : ∀ x ∈ fs, IsPrime x.1) (hc : checkB n a fs = true) :
    IsPrime n := by
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨h2, hnd⟩, hlt⟩, hF⟩, hsq⟩, ha⟩, hq⟩ := hc
  refine pock n a fs h2 hp hnd (Nat.dvd_of_mod_eq_zero hF) hsq ?_ ?_
  · rw [← powMod_spec _ _ _ (by omega)]; exact ha
  · intro x hx
    rw [← powMod_spec _ _ _ (by have := Nat.div_le_self (n - 1) x.1; omega)]
    exact hq x hx

theorem allP_nil : ∀ x ∈ ([] : List (Nat × Nat)), IsPrime x.1 := by intro x hx; simp at hx

theorem allP_cons {q e : Nat} {l : List (Nat × Nat)} (h : IsPrime q) (t : ∀ x ∈ l, IsPrime x.1) :
    ∀ x ∈ (q, e) :: l, IsPrime x.1 := by
  intro x hx
  rcases List.mem_cons.mp hx with h' | h'
  · subst h'; exact h
  · exact t x h'

theorem prime_two : IsPrime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide) hd
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with h | h | h
  · subst h; simp at hd
  · exact Or.inl h
  · exact Or.inr h

end Prime
