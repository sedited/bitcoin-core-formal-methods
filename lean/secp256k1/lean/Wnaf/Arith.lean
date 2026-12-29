namespace Wnaf

theorem mod_split (v b n : Nat) : v % 2 ^ (b + n) = v % 2 ^ b + 2 ^ b * (v / 2 ^ b % 2 ^ n) := by
  rw [Nat.pow_add, Nat.mod_mul]

theorem bit_lt (v b : Nat) : v / 2 ^ b % 2 < 2 := Nat.mod_lt _ (by decide)

theorem skip_inv (v b : Nat) (S c : Int) (hc : ((v / 2 ^ b % 2 : Nat) : Int) = c)
    (hI : S + c * 2 ^ b = ((v % 2 ^ b : Nat) : Int)) :
    S + c * 2 ^ (b + 1) = ((v % 2 ^ (b + 1) : Nat) : Int) := by
  have h := mod_split v b 1
  rw [Nat.pow_one] at h
  rw [h, Int.natCast_add, Int.natCast_mul, ← hI, ← hc, Int.natCast_pow, Int.pow_succ]
  simp only [Int.cast_ofNat_Int]
  grind

theorem window_bits_lt (v b n : Nat) : v / 2 ^ b % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)

theorem window_low_bit (v b n : Nat) (hn : 0 < n) : v / 2 ^ b % 2 ^ n % 2 = v / 2 ^ b % 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.pow_succ, Nat.mod_mul_left_mod]

theorem pow_even (k : Nat) (hk : 0 < k) : 2 ^ k % 2 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.pow_succ, Nat.mul_mod_left]

theorem pow_pred (w : Nat) (hw : 1 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  rw [← Nat.pow_succ']; congr 1; omega

theorem word_odd (bits c : Nat) (hc : c ≤ 1) (hb : bits % 2 ≠ c) : (bits + c) % 2 = 1 := by
  omega

theorem word_le (bits c n : Nat) (hn : 0 < n) (hc : c ≤ 1) (hb : bits % 2 ≠ c) (hbits : bits < 2 ^ n) :
    bits + c ≤ 2 ^ n - 1 := by
  have := pow_even n hn
  omega

theorem carry_iff (word w : Nat) (hw : 2 ≤ w) (hhi : word ≤ 2 ^ w - 1) :
    (word / 2 ^ (w - 1) % 2 = 1 ↔ 2 ^ (w - 1) ≤ word) := by
  have hp := pow_pred w (by omega)
  have hpos := Nat.two_pow_pos (w - 1)
  have hq : word / 2 ^ (w - 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul hpos]; omega
  have hge : 2 ^ (w - 1) ≤ word ↔ 1 ≤ word / 2 ^ (w - 1) := by
    rw [Nat.le_div_iff_mul_le hpos]; omega
  rw [hge]; generalize word / 2 ^ (w - 1) = q at hq ⊢; omega

theorem digit_facts (word w : Nat) (hw : 2 ≤ w) (hodd : word % 2 = 1) (hhi : word ≤ 2 ^ w - 1) :
    let cout : Nat := if 2 ^ (w - 1) ≤ word then 1 else 0
    let d : Int := (word : Int) - (cout : Int) * 2 ^ w
    d % 2 = 1 ∧ -((2 : Int) ^ (w - 1) - 1) ≤ d ∧ d ≤ (2 : Int) ^ (w - 1) - 1 := by
  intro cout d
  have hp := pow_pred w (by omega)
  have hpI : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by exact_mod_cast hp
  have hev := pow_even (w - 1) (by omega)
  have hevI : (2 : Int) ^ (w - 1) % 2 = 0 := by exact_mod_cast hev
  have hcast : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by push_cast; rfl
  by_cases h : 2 ^ (w - 1) ≤ word
  · have hne : word ≠ 2 ^ (w - 1) := by intro e; rw [e] at hodd; omega
    simp only [cout, d, h, ite_true]
    refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> omega
  · simp only [cout, d, h, ite_false]
    refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> omega

theorem digit_inv (v b n w : Nat) (S c : Int) (cout : Nat) (hn : n ≤ w)
    (hcout : n < w → cout = 0)
    (hI : S + c * 2 ^ b = ((v % 2 ^ b : Nat) : Int)) :
    S + (((v / 2 ^ b % 2 ^ n : Nat) : Int) + c - (cout : Int) * 2 ^ w) * 2 ^ b + (cout : Int) * 2 ^ (b + n)
      = ((v % 2 ^ (b + n) : Nat) : Int) := by
  rw [mod_split, Int.natCast_add, Int.natCast_mul, ← hI, Int.natCast_pow]
  simp only [Int.cast_ofNat_Int]
  rcases Nat.lt_or_ge n w with h | h
  · rw [hcout h]; push_cast; grind
  · have : n = w := by omega
    subst this
    rw [Int.pow_add]; grind

theorem end_carry_digit (v len b n w c : Nat) (hc : c ≤ 1) (hw : 2 ≤ w) (hn1 : 1 ≤ n) (hn : n ≤ w)
    (hv : v < 2 ^ (len - 1)) (hend : b + n = len) (hb : v / 2 ^ b % 2 ≠ c) :
    v / 2 ^ b % 2 ^ n + c < 2 ^ (w - 1) := by
  have htop : v / 2 ^ b < 2 ^ (n - 1) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    have : n - 1 + b = len - 1 := by omega
    rw [this]; exact hv
  have hle : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have hbits : v / 2 ^ b % 2 ^ n = v / 2 ^ b := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le htop hle)
  rw [hbits]
  have hpow : 2 ^ (n - 1) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases Nat.lt_or_ge (n - 1) 1 with h1 | h1
  · have hz : n - 1 = 0 := by omega
    rw [hz, Nat.pow_zero] at htop
    have hp1 : 1 < 2 ^ (w - 1) := Nat.one_lt_two_pow (by omega)
    omega
  · have hev := pow_even (n - 1) (by omega)
    have hodd : v / 2 ^ b % 2 = (v / 2 ^ b) % 2 := rfl
    omega

theorem end_carry_skip (v len c : Nat) (hv : v < 2 ^ (len - 1))
    (hc : v / 2 ^ (len - 1) % 2 = c) : c = 0 := by
  rw [Nat.div_eq_of_lt hv] at hc
  omega

theorem u32_ofInt (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) : (UInt32.ofInt x).toNat = x.toNat := by
  simp [UInt32.ofInt]; omega

end Wnaf
