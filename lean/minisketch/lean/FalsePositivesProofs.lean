import FalsePositives

namespace Minisketch

theorem countBits_zero : countBits 0 = 0 := rfl

theorem countBits_one : countBits 1 = 1 := rfl

theorem countBitsLoop_le : ∀ k x, countBitsLoop k x ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, x => by
    unfold countBitsLoop
    split
    · omega
    · have := countBitsLoop_le k (x >>> 1)
      omega

theorem countBits_le_32 (x : Nat) : countBits x ≤ 32 :=
  countBitsLoop_le 32 (x % (1 <<< 32))

theorem countBitsLoop_eq_zero_iff : ∀ k x, 1 ≤ k → (countBitsLoop k x = 0 ↔ x = 0)
  | 0, _, hk => by omega
  | k + 1, x, _ => by
    unfold countBitsLoop
    by_cases hx : x = 0
    · simp [hx]
    · have hne : (x == 0) = false := by simp [hx]
      simp [hne, hx]

theorem countBits_eq_zero_iff (x : Nat) :
    countBits x = 0 ↔ x % (1 <<< 32) = 0 :=
  countBitsLoop_eq_zero_iff 32 (x % (1 <<< 32)) (by omega)

theorem countBits_eq_zero_iff_lt (x : Nat) (hx : x < 2 ^ 32) :
    countBits x = 0 ↔ x = 0 := by
  have hmod : x % (1 <<< 32) = x := Nat.mod_eq_of_lt (by simpa [Nat.shiftLeft_eq] using hx)
  rw [countBits_eq_zero_iff, hmod]

theorem countBitsLoop_bounds : ∀ k x, 0 < x → x < 2 ^ k →
    1 ≤ countBitsLoop k x ∧ 2 ^ (countBitsLoop k x - 1) ≤ x ∧ x < 2 ^ (countBitsLoop k x)
  | 0, x, hpos, hlt => by simp at hlt; omega
  | k + 1, x, hpos, hlt => by
    unfold countBitsLoop
    have hne : (x == 0) = false := by simp; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hshr : x >>> 1 = x / 2 := Nat.shiftRight_eq_div_pow x 1
    rw [hshr]
    by_cases hd : x / 2 = 0
    · have hx1 : x = 1 := by omega
      have hc0 : countBitsLoop k 0 = 0 := by
        cases k with
        | zero => rfl
        | succ m => simp [countBitsLoop]
      rw [hd, hc0]
      omega
    · have hdpos : 0 < x / 2 := by omega
      have hdlt : x / 2 < 2 ^ k := by
        have hp : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
        omega
      obtain ⟨h1, hlo, hhi⟩ := countBitsLoop_bounds k (x / 2) hdpos hdlt
      refine ⟨by omega, ?_, ?_⟩
      · have hsub : 1 + countBitsLoop k (x / 2) - 1 = (countBitsLoop k (x / 2) - 1) + 1 := by omega
        rw [hsub, Nat.pow_succ]
        omega
      · have hadd : 1 + countBitsLoop k (x / 2) = countBitsLoop k (x / 2) + 1 := by omega
        rw [hadd, Nat.pow_succ]
        omega

theorem countBits_bounds_mod (x : Nat) (hpos : 0 < x % 2 ^ 32) :
    1 ≤ countBits x ∧ 2 ^ (countBits x - 1) ≤ x % 2 ^ 32 ∧ x % 2 ^ 32 < 2 ^ (countBits x) := by
  unfold countBits
  have hsh : (1 <<< 32 : Nat) = 2 ^ 32 := by decide
  rw [hsh]
  exact countBitsLoop_bounds 32 (x % 2 ^ 32) hpos (Nat.mod_lt x (by decide))

theorem countBits_bounds (x : Nat) (hpos : 0 < x) (hlt : x < 2 ^ 32) :
    1 ≤ countBits x ∧ 2 ^ (countBits x - 1) ≤ x ∧ x < 2 ^ (countBits x) := by
  have hmod : x % 2 ^ 32 = x := Nat.mod_eq_of_lt hlt
  simpa [hmod] using countBits_bounds_mod x (by omega)

theorem countBits_unique (x n : Nat) (hpos : 0 < x) (hlt : x < 2 ^ 32) (hn : 1 ≤ n)
    (hlo : 2 ^ (n - 1) ≤ x) (hhi : x < 2 ^ n) :
    countBits x = n := by
  obtain ⟨h1, hclo, hchi⟩ := countBits_bounds x hpos hlt
  rcases Nat.lt_trichotomy (countBits x) n with hlt' | heq | hgt'
  · have hle : countBits x ≤ n - 1 := by omega
    have hpow : 2 ^ countBits x ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) hle
    omega
  · exact heq
  · have hle : n ≤ countBits x - 1 := by omega
    have hpow : 2 ^ n ≤ 2 ^ (countBits x - 1) := Nat.pow_le_pow_right (by omega) hle
    omega

theorem countBitsLoop_mono : ∀ k x y, x ≤ y → countBitsLoop k x ≤ countBitsLoop k y
  | 0, _, _, _ => Nat.le_refl 0
  | k + 1, x, y, hxy => by
    unfold countBitsLoop
    by_cases hx : x = 0
    · simp [hx]
    · have hy : y ≠ 0 := by omega
      have hnx : (x == 0) = false := by simp [hx]
      have hny : (y == 0) = false := by simp [hy]
      simp only [hnx, hny, Bool.false_eq_true, ↓reduceIte]
      have hshr : x >>> 1 ≤ y >>> 1 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        exact Nat.div_le_div_right hxy
      have ih := countBitsLoop_mono k (x >>> 1) (y >>> 1) hshr
      omega

theorem countBits_mono (x y : Nat) (hxy : x ≤ y) (hy : y < 2 ^ 32) :
    countBits x ≤ countBits y := by
  unfold countBits
  have hsh : (1 <<< 32 : Nat) = 2 ^ 32 := by decide
  rw [hsh, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hy]
  exact countBitsLoop_mono 32 x y hxy

theorem countBits_two_pow (k : Nat) (hk : k < 32) :
    countBits (2 ^ k) = k + 1 := by
  apply countBits_unique (2 ^ k) (k + 1) (Nat.two_pow_pos k)
    (Nat.pow_lt_pow_right (by omega) hk) (by omega)
  · simp
  · exact Nat.pow_lt_pow_right (by omega) (by omega)

theorem log2Factorial_zero : log2Factorial 0 = 0 := rfl

theorem log2Factorial_one : log2Factorial 1 = 0 := rfl

private theorem fin32_getD_le_const (arr : Array Nat) (c : Nat)
    (h : ∀ a : Fin 32, arr.getD a.val 0 ≤ c) (i : Nat) (hi : i < 32) : arr.getD i 0 ≤ c :=
  h ⟨i, hi⟩

private theorem fin32_getD_mono (arr : Array Nat)
    (h : ∀ (a b : Fin 32), a.val ≤ b.val → arr.getD a.val 0 ≤ arr.getD b.val 0)
    (i j : Nat) (hi : i < 32) (hj : j < 32) (hle : i ≤ j) : arr.getD i 0 ≤ arr.getD j 0 :=
  h ⟨i, hi⟩ ⟨j, hj⟩ hle

private theorem land_31_of_range (v : Nat) (hlo : 32 ≤ v) (hhi : v < 64) :
    v &&& 31 = v - 32 := by
  have h31 : (31 : Nat) = 2 ^ 5 - 1 := by decide
  rw [h31, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem log2Fact_idx_formula (x : Nat) (hpos : 0 < x) (hlt : x < 2 ^ 32) :
    let b := countBits x
    let shifted := (x <<< (32 - b)) % (1 <<< 32)
    shifted = x * 2 ^ (32 - b) ∧
    32 ≤ shifted >>> 26 ∧
    shifted >>> 26 < 64 ∧
    ((shifted >>> 26) &&& 31) = (x * 2 ^ (32 - b)) / 2 ^ 26 - 32 ∧
    ((shifted >>> 26) &&& 31) < 32 := by
  obtain ⟨hb1, hlo, hhi⟩ := countBits_bounds x hpos hlt
  have hb32 : countBits x ≤ 32 := countBits_le_32 x
  have hsh32 : (1 <<< 32 : Nat) = 2 ^ 32 := by decide
  have hmul_hi : x * 2 ^ (32 - countBits x) < 2 ^ 32 := by
    have h1 : x * 2 ^ (32 - countBits x) < 2 ^ countBits x * 2 ^ (32 - countBits x) :=
      Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
    rw [← Nat.pow_add, show countBits x + (32 - countBits x) = 32 by omega] at h1
    exact h1
  have hmul_lo : 2 ^ 31 ≤ x * 2 ^ (32 - countBits x) := by
    have h1 : 2 ^ (countBits x - 1) * 2 ^ (32 - countBits x) ≤ x * 2 ^ (32 - countBits x) :=
      Nat.mul_le_mul_right _ hlo
    rw [← Nat.pow_add, show countBits x - 1 + (32 - countBits x) = 31 by omega] at h1
    exact h1
  have hshift : (x <<< (32 - countBits x)) % (1 <<< 32) = x * 2 ^ (32 - countBits x) := by
    rw [Nat.shiftLeft_eq, hsh32, Nat.mod_eq_of_lt hmul_hi]
  have hshr : ((x <<< (32 - countBits x)) % (1 <<< 32)) >>> 26 = (x * 2 ^ (32 - countBits x)) / 2 ^ 26 := by
    rw [hshift, Nat.shiftRight_eq_div_pow]
  have hdiv_lo : 32 ≤ (x * 2 ^ (32 - countBits x)) / 2 ^ 26 := by
    have hp : (2 ^ 31 : Nat) = 32 * 2 ^ 26 := by decide
    have hle : 32 * 2 ^ 26 ≤ x * 2 ^ (32 - countBits x) := by omega
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hle
  have hdiv_hi : (x * 2 ^ (32 - countBits x)) / 2 ^ 26 < 64 := by
    have hp : (2 ^ 32 : Nat) = 64 * 2 ^ 26 := by decide
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
  have hand : (((x <<< (32 - countBits x)) % (1 <<< 32)) >>> 26) &&& 31 =
      (x * 2 ^ (32 - countBits x)) / 2 ^ 26 - 32 := by
    rw [hshr]
    exact land_31_of_range _ hdiv_lo hdiv_hi
  refine ⟨hshift, by rw [hshr]; exact hdiv_lo, by rw [hshr]; exact hdiv_hi, hand, by omega⟩

private theorem log2Fact_arith_mono (x1 x2 l1 l2 : Nat)
    (hx : x1 ≤ x2) (hl1 : 168 ≤ l1) (hl : l1 ≤ l2) :
    (418079 * (2 * x1 + 1) * l1 + 117504694 - 127870026 * x1) / 88632748 ≤
    (418079 * (2 * x2 + 1) * l2 + 117504694 - 127870026 * x2) / 88632748 := by
  apply Nat.div_le_div_right
  have h1 : 418079 * (2 * x1 + 1) * l1 ≤ 418079 * (2 * x1 + 1) * l2 :=
    Nat.mul_le_mul_left _ hl
  have hd : 127870026 * (x2 - x1) ≤ 418079 * (2 * (x2 - x1)) * l2 := by
    have hmul : 127870026 ≤ 418079 * 2 * l2 := by omega
    have h2 := Nat.mul_le_mul_right (x2 - x1) hmul
    have heq : 418079 * 2 * l2 * (x2 - x1) = 418079 * (2 * (x2 - x1)) * l2 := by
      rw [Nat.mul_assoc 418079 2 l2, Nat.mul_assoc 418079 (2 * l2),
        Nat.mul_comm (2 * l2), ← Nat.mul_assoc (x2 - x1), Nat.mul_comm (x2 - x1) 2,
        ← Nat.mul_assoc 418079 (2 * (x2 - x1))]
    rw [heq] at h2
    simpa [Nat.mul_comm] using h2
  have hge1 : 127870026 * x1 ≤ 418079 * (2 * x1 + 1) * l1 := by
    have hmul : 127870026 ≤ 418079 * 2 * l1 := by omega
    have h2 := Nat.mul_le_mul_right x1 hmul
    have h3 : 418079 * 2 * l1 * x1 = 418079 * (2 * x1) * l1 := by
      rw [Nat.mul_assoc 418079 2 l1, Nat.mul_assoc 418079 (2 * l1),
        Nat.mul_comm (2 * l1), ← Nat.mul_assoc x1, Nat.mul_comm x1 2,
        ← Nat.mul_assoc 418079 (2 * x1)]
    have h4 : 418079 * (2 * x1) * l1 ≤ 418079 * (2 * x1 + 1) * l1 :=
      Nat.mul_le_mul_right l1 (Nat.mul_le_mul_left 418079 (by omega))
    omega
  have hsplit : 418079 * (2 * x2 + 1) * l2 =
      418079 * (2 * x1 + 1) * l2 + 418079 * (2 * (x2 - x1)) * l2 := by
    rw [← Nat.add_mul, ← Nat.mul_add]
    congr 2
    omega
  have hxsplit : 127870026 * x2 = 127870026 * x1 + 127870026 * (x2 - x1) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

private theorem log2Factorial_mono_ge3 (n1 n2 : Nat) (h3 : 3 ≤ n1) (hle : n1 ≤ n2) (hhi : n2 < 2 ^ 32) :
    log2Factorial n1 ≤ log2Factorial n2 := by
  have hn1lt : n1 < 2 ^ 32 := by omega
  unfold log2Factorial
  have hsh : (1 <<< 32 : Nat) = 2 ^ 32 := by decide
  have hm1 : n1 % (1 <<< 32) = n1 := Nat.mod_eq_of_lt (by rw [hsh]; exact hn1lt)
  have hm2 : n2 % (1 <<< 32) = n2 := Nat.mod_eq_of_lt (by rw [hsh]; exact hhi)
  obtain ⟨hb1_1, _, _⟩ := countBits_bounds n1 (by omega) hn1lt
  obtain ⟨hb2_1, _, _⟩ := countBits_bounds n2 (by omega) hhi
  have hne1 : (countBits n1 == 0) = false := by simp; omega
  have hne2 : (countBits n2 == 0) = false := by simp; omega
  have hn1_not : ¬(n1 < 3) := by omega
  have hn2_not : ¬(n2 < 3) := by omega
  simp only [hm1, hm2, hne1, hne2, hn1_not, hn2_not, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  have hb_le : countBits n1 ≤ countBits n2 := countBits_mono n1 n2 hle hhi
  have hb1_ge2 : 2 ≤ countBits n1 := by
    have h := countBits_mono 3 n1 h3 hn1lt
    have hb3 : countBits 3 = 2 := by decide
    omega
  obtain ⟨_, _, _, hidx1_eq, hidx1_lt⟩ := log2Fact_idx_formula n1 (by omega) hn1lt
  obtain ⟨_, _, _, hidx2_eq, hidx2_lt⟩ := log2Fact_idx_formula n2 (by omega) hhi
  apply log2Fact_arith_mono n1 n2 _ _ hle
  · by_cases hb1eq : countBits n1 = 2
    · have hn1_3 : n1 = 3 := by
        obtain ⟨_, _, hhi1⟩ := countBits_bounds n1 (by omega) hn1lt
        rw [hb1eq] at hhi1
        omega
      subst hn1_3
      decide
    · have hb1_ge3 : 3 ≤ countBits n1 := by omega
      omega
  · by_cases hbeq : countBits n1 = countBits n2
    · rw [hbeq]
      have hidx_le : (((n1 <<< (32 - countBits n2)) % (1 <<< 32)) >>> 26) &&& 31 ≤
          (((n2 <<< (32 - countBits n2)) % (1 <<< 32)) >>> 26) &&& 31 := by
        rw [← hbeq, hidx1_eq, hbeq, hidx2_eq]
        have hmul : n1 * 2 ^ (32 - countBits n2) ≤ n2 * 2 ^ (32 - countBits n2) :=
          Nat.mul_le_mul_right _ hle
        have hdiv := Nat.div_le_div_right (c := 2 ^ 26) hmul
        omega
      have hi1_lt : (((n1 <<< (32 - countBits n2)) % (1 <<< 32)) >>> 26) &&& 31 < 32 := by
        rw [← hbeq]; exact hidx1_lt
      apply Nat.add_le_add_left
      refine fin32_getD_mono _ ?_ _ _ hi1_lt hidx2_lt hidx_le
      decide
    · have hblt : countBits n1 + 1 ≤ countBits n2 := by omega
      have hstep : ∀ a b, a ≤ 103 → 106 * (countBits n1 - 1) + a ≤ 106 * (countBits n2 - 1) + b := by
        intro a b ha; omega
      apply hstep
      refine fin32_getD_le_const _ 103 ?_ _ hidx1_lt
      decide

theorem log2Factorial_mono (n1 n2 : Nat) (hle : n1 ≤ n2) (hhi : n2 < 2 ^ 32) :
    log2Factorial n1 ≤ log2Factorial n2 := by
  by_cases hn1 : n1 < 3
  · by_cases hn2 : n2 < 3
    · have h1 : n1 = 0 ∨ n1 = 1 ∨ n1 = 2 := by omega
      have h2 : n2 = 0 ∨ n2 = 1 ∨ n2 = 2 := by omega
      rcases h1 with rfl | rfl | rfl <;>
        rcases h2 with rfl | rfl | rfl <;>
        first | omega | decide
    · have h13 : log2Factorial n1 ≤ log2Factorial 3 := by
        have h1 : n1 = 0 ∨ n1 = 1 ∨ n1 = 2 := by omega
        rcases h1 with rfl | rfl | rfl <;> decide
      exact Nat.le_trans h13 (log2Factorial_mono_ge3 3 n2 (Nat.le_refl 3) (by omega) hhi)
  · exact log2Factorial_mono_ge3 n1 n2 (by omega) hle hhi

theorem log2Factorial_pos (n : Nat) (hge : 2 ≤ n) (hlt : n < 2 ^ 32) :
    1 ≤ log2Factorial n := by
  have h2 : log2Factorial 2 = 1 := rfl
  have hm := log2Factorial_mono 2 n hge hlt
  omega

private theorem log2Fact_upper_arith (n b tbl : Nat)
    (h3 : 3 ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n) (htbl : tbl ≤ 106) :
    (418079 * (2 * n + 1) * (106 * (b - 1) + tbl) + 117504694 - 127870026 * n) / 88632748 ≤ n * b := by
  have hl2 : 106 * (b - 1) + tbl ≤ 106 * b := by omega
  have hmul : 418079 * (2 * n + 1) * (106 * (b - 1) + tbl) ≤
      418079 * (2 * n + 1) * (106 * b) := Nat.mul_le_mul_left _ hl2
  have hexp : 418079 * (2 * n + 1) * (106 * b) =
      88632748 * (n * b) + 44316374 * b := by
    calc 418079 * (2 * n + 1) * (106 * b)
        = (418079 * 106) * ((2 * n + 1) * b) := by
            rw [Nat.mul_assoc 418079 (2 * n + 1), Nat.mul_comm (2 * n + 1) (106 * b),
              Nat.mul_assoc 106 b (2 * n + 1), ← Nat.mul_assoc 418079 106,
              Nat.mul_comm b (2 * n + 1)]
      _ = 44316374 * (2 * n * b + b) := by rw [Nat.add_mul, Nat.one_mul]
      _ = 44316374 * (2 * n * b) + 44316374 * b := Nat.mul_add _ _ _
      _ = 88632748 * (n * b) + 44316374 * b := by
            rw [Nat.mul_assoc 2 n b, ← Nat.mul_assoc 44316374 2]
  have hnum : 418079 * (2 * n + 1) * (106 * (b - 1) + tbl) + 117504694 - 127870026 * n ≤
      88632748 * (n * b) := by
    omega
  have hdiv := Nat.div_le_div_right (c := 88632748) hnum
  rw [Nat.mul_div_right _ (by decide)] at hdiv
  exact hdiv

theorem log2Factorial_upper_bound (n : Nat) (hlt : n < 2 ^ 32) :
    log2Factorial n ≤ n * countBits n := by
  by_cases hn : n < 3
  · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · have h3le : 3 ≤ n := by omega
    obtain ⟨hb1, hblo, _⟩ := countBits_bounds n (by omega) hlt
    have hb2 : 2 ≤ countBits n := by
      have h := countBits_mono 3 n h3le hlt
      have hb3 : countBits 3 = 2 := by decide
      omega
    have hb_le_n : countBits n ≤ n := by
      have aux : ∀ k, 1 ≤ k → k + 1 ≤ 2 ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => decide
          | succ p =>
            have hp := ih (by omega)
            rw [Nat.pow_succ]
            omega
      have h := aux (countBits n - 1) (by omega)
      omega
    unfold log2Factorial
    have hsh : (1 <<< 32 : Nat) = 2 ^ 32 := by decide
    have hm : n % (1 <<< 32) = n := Nat.mod_eq_of_lt (by rw [hsh]; exact hlt)
    have hne : (countBits n == 0) = false := by simp; omega
    have hnot3 : ¬(n < 3) := by omega
    simp only [hm, hne, hnot3, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    obtain ⟨_, _, _, _, hidx_lt⟩ := log2Fact_idx_formula n (by omega) hlt
    apply log2Fact_upper_arith n (countBits n) _ h3le hb1 hb_le_n
    refine fin32_getD_le_const _ 106 ?_ _ hidx_lt
    decide

private theorem log2Fact_lower_arith (n b tbl : Nat) :
    n * (b - 1) ≤
      (418079 * (2 * n + 1) * (106 * (b - 1) + tbl) + 117504694 - 127870026 * n) / 88632748 + 2 * n := by
  have hmul : 88632748 * (n * (b - 1)) ≤
      418079 * (2 * n + 1) * (106 * (b - 1) + tbl) := by
    have h1 : 88632748 * (n * (b - 1)) = 418079 * (2 * n) * (106 * (b - 1)) := by
      calc 88632748 * (n * (b - 1))
          = (418079 * 2 * 106) * (n * (b - 1)) := rfl
        _ = 418079 * ((2 * 106) * (n * (b - 1))) := by rw [Nat.mul_assoc 418079 2 106, Nat.mul_assoc]
        _ = 418079 * ((2 * n) * (106 * (b - 1))) := by
              congr 1
              rw [Nat.mul_assoc 2 106, Nat.mul_comm 106 (n * (b - 1)),
                Nat.mul_assoc n (b - 1) 106, Nat.mul_comm (b - 1) 106,
                ← Nat.mul_assoc 2 n]
        _ = 418079 * (2 * n) * (106 * (b - 1)) := (Nat.mul_assoc _ _ _).symm
    rw [h1]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 418079 (by omega)) (Nat.le_add_right _ _)
  have hsub : 88632748 * (n * (b - 1)) ≤
      (418079 * (2 * n + 1) * (106 * (b - 1) + tbl) + 117504694 - 127870026 * n) +
      88632748 * (2 * n) := by
    omega
  have hdiv := Nat.div_le_div_right (c := 88632748) hsub
  rw [Nat.mul_div_right _ (by decide), Nat.add_mul_div_left _ _ (by decide)] at hdiv
  exact hdiv

theorem log2Factorial_lower_bound (n : Nat) (hlt : n < 2 ^ 32) :
    n * (countBits n - 1) ≤ log2Factorial n + 2 * n := by
  by_cases hn : n < 3
  · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · obtain ⟨hb1, _, _⟩ := countBits_bounds n (by omega) hlt
    unfold log2Factorial
    have hsh : (1 <<< 32 : Nat) = 2 ^ 32 := by decide
    have hm : n % (1 <<< 32) = n := Nat.mod_eq_of_lt (by rw [hsh]; exact hlt)
    have hne : (countBits n == 0) = false := by simp; omega
    have hnot3 : ¬(n < 3) := by omega
    simp only [hm, hne, hnot3, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact log2Fact_lower_arith n (countBits n) _

theorem baseFPBits_zero_cap (bits : Nat) : baseFPBits bits 0 = 0 := by
  simp [baseFPBits]

theorem baseFPBits_ge_log2Factorial (bits cap : Nat)
    (h : 32 ≤ bits ∨ cap < 1 <<< bits) :
    log2Factorial cap ≤ baseFPBits bits cap := by
  by_cases h0 : cap = 0
  · subst h0; simp [baseFPBits, log2Factorial_zero]
  · unfold baseFPBits
    have hne : (cap == 0) = false := by simp [h0]
    have hcond : (decide (bits < 32) && decide (cap ≥ 1 <<< bits)) = false := by
      rcases h with h32 | hlt
      · simp [show ¬(bits < 32) by omega]
      · simp [show ¬(cap ≥ 1 <<< bits) by omega]
    simp only [hne, hcond, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    match bits with
    | 2 => exact Nat.le_add_right _ _
    | 3 => exact Nat.le_add_right _ _
    | 4 => exact Nat.le_add_right _ _
    | 5 => exact Nat.le_add_right _ _
    | 6 => exact Nat.le_add_right _ _
    | 7 => exact Nat.le_add_right _ _
    | 8 => exact Nat.le_add_right _ _
    | 9 => exact Nat.le_add_right _ _
    | 10 => exact Nat.le_add_right _ _
    | 11 => exact Nat.le_add_right _ _
    | 12 => exact Nat.le_add_right _ _
    | 13 => exact Nat.le_add_right _ _
    | 14 => exact Nat.le_add_right _ _
    | 0 => exact Nat.le_refl _
    | 1 => exact Nat.le_refl _
    | n + 15 => exact Nat.le_refl _

theorem baseFPBits_large_bits (bits cap : Nat)
    (hb : 15 ≤ bits) (h : 32 ≤ bits ∨ cap < 1 <<< bits) :
    baseFPBits bits cap = log2Factorial cap := by
  by_cases h0 : cap = 0
  · subst h0; simp [baseFPBits, log2Factorial_zero]
  · unfold baseFPBits
    have hne : (cap == 0) = false := by simp [h0]
    have hcond : (decide (bits < 32) && decide (cap ≥ 1 <<< bits)) = false := by
      rcases h with h32 | hlt
      · simp [show ¬(bits < 32) by omega]
      · simp [show ¬(cap ≥ 1 <<< bits) by omega]
    simp only [hne, hcond, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    obtain ⟨k, rfl⟩ : ∃ k, bits = k + 15 := ⟨bits - 15, by omega⟩
    rfl

theorem baseFPBits_overflow (bits cap : Nat) (hb : bits < 32) (hge : (1 <<< bits) ≤ cap) :
    baseFPBits bits cap = bits * (cap - (1 <<< bits) + 1) + baseFPBits bits ((1 <<< bits) - 1) := by
  have hpow_pos : 0 < (1 <<< bits : Nat) := by
    rw [Nat.shiftLeft_eq]
    have := Nat.two_pow_pos bits
    omega
  by_cases hb0 : bits = 0
  · subst hb0
    unfold baseFPBits
    have h1 : (1 <<< 0 : Nat) = 1 := rfl
    have hne : (cap == 0) = false := by simp; omega
    have hge1 : (1 : Nat) ≤ cap := by simpa [h1] using hge
    simp [h1, hne, hge1, log2Factorial_zero]
  · have hpow_ge2 : 2 ≤ (1 <<< bits : Nat) := by
      rw [Nat.shiftLeft_eq]
      have : 2 ^ 1 ≤ 2 ^ bits := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    unfold baseFPBits
    have hne1 : (cap == 0) = false := by simp; omega
    have hne2 : (((1 <<< bits) - 1) == 0) = false := by simp; omega
    have hcond1 : (decide (bits < 32) && decide (cap ≥ 1 <<< bits)) = true := by
      simp [hb, hge]
    have hcond2 : (decide (bits < 32) && decide ((1 <<< bits) - 1 ≥ 1 <<< bits)) = false := by
      simp [show ¬((1 <<< bits) - 1 ≥ 1 <<< bits) by omega]
    simp only [hne1, hne2, hcond1, hcond2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    match bits with
    | 2 => exact Nat.add_assoc _ _ _
    | 3 => exact Nat.add_assoc _ _ _
    | 4 => exact Nat.add_assoc _ _ _
    | 5 => exact Nat.add_assoc _ _ _
    | 6 => exact Nat.add_assoc _ _ _
    | 7 => exact Nat.add_assoc _ _ _
    | 8 => exact Nat.add_assoc _ _ _
    | 9 => exact Nat.add_assoc _ _ _
    | 10 => exact Nat.add_assoc _ _ _
    | 11 => exact Nat.add_assoc _ _ _
    | 12 => exact Nat.add_assoc _ _ _
    | 13 => exact Nat.add_assoc _ _ _
    | 14 => exact Nat.add_assoc _ _ _
    | 0 => rfl
    | 1 => rfl
    | n + 15 => rfl

theorem baseFPBits_overflow_succ (bits cap : Nat) (hb : bits < 32) (hge : (1 <<< bits) ≤ cap) :
    baseFPBits bits (cap + 1) = baseFPBits bits cap + bits := by
  rw [baseFPBits_overflow bits (cap + 1) hb (by omega),
    baseFPBits_overflow bits cap hb hge]
  have hsub : cap + 1 - (1 <<< bits) + 1 = (cap - (1 <<< bits) + 1) + 1 := by omega
  rw [hsub, Nat.mul_add, Nat.mul_one]
  omega

theorem baseFPBits_overflow_ge (bits cap : Nat) (hb : bits < 32) (hge : (1 <<< bits) ≤ cap) :
    bits * (cap - (1 <<< bits) + 1) + log2Factorial ((1 <<< bits) - 1) ≤ baseFPBits bits cap := by
  rw [baseFPBits_overflow bits cap hb hge]
  apply Nat.add_le_add_left
  apply baseFPBits_ge_log2Factorial
  right
  rw [Nat.shiftLeft_eq]
  have := Nat.two_pow_pos bits
  omega

private theorem baseFPBits_small_step :
    ∀ (b : Fin 15) (c : Fin 58), baseFPBits b.val c.val ≤ baseFPBits b.val (c.val + 1) := by
  decide

private theorem baseFPBits_step_mono (bits cap : Nat)
    (hlim : 32 ≤ bits → cap + 1 < 2 ^ 32) :
    baseFPBits bits cap ≤ baseFPBits bits (cap + 1) := by
  by_cases hcap0 : cap = 0
  · subst hcap0; rw [baseFPBits_zero_cap]; exact Nat.zero_le _
  · by_cases hbig : bits < 32 ∧ (1 <<< bits) ≤ cap
    · rw [baseFPBits_overflow_succ bits cap hbig.1 hbig.2]
      exact Nat.le_add_right _ _
    · by_cases hbound : bits < 32 ∧ cap + 1 = (1 <<< bits)
      · rw [baseFPBits_overflow bits (cap + 1) hbound.1 (by omega)]
        have heq : (1 <<< bits) - 1 = cap := by omega
        rw [heq]
        exact Nat.le_add_left _ _
      · have hlt1 : 32 ≤ bits ∨ cap < (1 <<< bits) := by omega
        have hlt2 : 32 ≤ bits ∨ cap + 1 < (1 <<< bits) := by omega
        have hcap_lt32 : cap + 1 < 2 ^ 32 := by
          by_cases h32 : 32 ≤ bits
          · exact hlim h32
          · rcases hlt2 with h32' | hlt
            · exact absurd h32' h32
            · rw [Nat.shiftLeft_eq] at hlt
              have hp : 2 ^ bits < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
              omega
        by_cases hge15 : 15 ≤ bits
        · rw [baseFPBits_large_bits bits cap hge15 hlt1,
            baseFPBits_large_bits bits (cap + 1) hge15 hlt2]
          exact log2Factorial_mono cap (cap + 1) (by omega) hcap_lt32
        · by_cases hc58 : cap < 58
          · exact baseFPBits_small_step ⟨bits, by omega⟩ ⟨cap, hc58⟩
          · have hlog : log2Factorial cap ≤ log2Factorial (cap + 1) :=
              log2Factorial_mono cap (cap + 1) (by omega) hcap_lt32
            unfold baseFPBits
            have hne1 : (cap == 0) = false := by simp [hcap0]
            have hne2 : ((cap + 1) == 0) = false := by simp
            have hcond1 : (decide (bits < 32) && decide (cap ≥ 1 <<< bits)) = false := by
              rcases hlt1 with h32 | hlt
              · simp [show ¬(bits < 32) by omega]
              · simp [show ¬(cap ≥ 1 <<< bits) by omega]
            have hcond2 : (decide (bits < 32) && decide (cap + 1 ≥ 1 <<< bits)) = false := by
              rcases hlt2 with h32 | hlt
              · simp [show ¬(bits < 32) by omega]
              · simp [show ¬(cap + 1 ≥ 1 <<< bits) by omega]
            simp only [hne1, hne2, hcond1, hcond2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            have hb_cases : bits = 0 ∨ bits = 1 ∨ bits = 2 ∨ bits = 3 ∨ bits = 4 ∨ bits = 5 ∨
                bits = 6 ∨ bits = 7 ∨ bits = 8 ∨ bits = 9 ∨ bits = 10 ∨ bits = 11 ∨
                bits = 12 ∨ bits = 13 ∨ bits = 14 := by omega
            rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hlog
            · exact hlog
            · exfalso; rcases hlt1 with h32 | hlt <;> omega
            · exfalso; rcases hlt1 with h32 | hlt <;> omega
            · exfalso; rcases hlt1 with h32 | hlt <;> omega
            · exfalso; rcases hlt1 with h32 | hlt <;> omega
            · simp only [show ¬(cap ≤ 4) by omega, show ¬(cap + 1 ≤ 4) by omega,
                show cap > 54 by omega, show cap + 1 > 54 by omega, ↓reduceIte]; omega
            · simp only [show ¬(cap ≤ 4) by omega, show ¬(cap + 1 ≤ 4) by omega,
                show cap > 57 by omega, show cap + 1 > 57 by omega, ↓reduceIte]; omega
            · simp only [show ¬(cap ≤ 9) by omega, show ¬(cap + 1 ≤ 9) by omega,
                show cap > 56 by omega, show cap + 1 > 56 by omega, ↓reduceIte]; omega
            · simp only [show ¬(cap ≤ 11) by omega, show ¬(cap + 1 ≤ 11) by omega,
                show cap > 54 by omega, show cap + 1 > 54 by omega, ↓reduceIte]; omega
            · simp only [show ¬(cap ≤ 21) by omega, show ¬(cap + 1 ≤ 21) by omega,
                show cap > 50 by omega, show cap + 1 > 50 by omega, ↓reduceIte]; omega
            · simp only [show ¬(cap ≤ 21) by omega, show ¬(cap + 1 ≤ 21) by omega,
                show cap > 45 by omega, show cap + 1 > 45 by omega, ↓reduceIte]; omega
            · simp only [show ¬(cap ≤ 21) by omega, show ¬(cap + 1 ≤ 21) by omega,
                show cap > 57 by omega, show cap + 1 > 57 by omega, ↓reduceIte]; omega
            · simp only [show ¬(cap ≤ 27) by omega, show ¬(cap + 1 ≤ 27) by omega,
                show cap > 55 by omega, show cap + 1 > 55 by omega, ↓reduceIte]; omega
            · simp only [show ¬(cap ≤ 47) by omega, show ¬(cap + 1 ≤ 47) by omega,
                show cap > 48 by omega, show cap + 1 > 48 by omega, ↓reduceIte]; omega

theorem baseFPBits_mono (bits cap1 cap2 : Nat) (hle : cap1 ≤ cap2)
    (hlim : 32 ≤ bits → cap2 < 2 ^ 32) :
    baseFPBits bits cap1 ≤ baseFPBits bits cap2 := by
  obtain ⟨d, rfl⟩ : ∃ d, cap2 = cap1 + d := ⟨cap2 - cap1, by omega⟩
  induction d with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h1 := ih (by omega) (fun h32 => by have := hlim h32; omega)
    have h2 := baseFPBits_step_mono bits (cap1 + k) (fun h32 => by have := hlim h32; omega)
    exact Nat.le_trans h1 h2

theorem computeCapacity_zero_bits (maxElements fpbits : Nat) :
    computeCapacity 0 maxElements fpbits = 0 := by
  simp [computeCapacity]

theorem computeCapacity_ge_maxElements (bits maxElements fpbits : Nat) (hb : 0 < bits) :
    maxElements ≤ computeCapacity bits maxElements fpbits := by
  unfold computeCapacity
  have hne : (bits == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · exact Nat.le_add_right _ _

theorem computeCapacity_zero_fpbits (bits maxElements : Nat) (hb : 0 < bits) :
    computeCapacity bits maxElements 0 = maxElements := by
  unfold computeCapacity
  have hne : (bits == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · simp

theorem computeCapacity_mono_fpbits (bits maxElements fp1 fp2 : Nat) (hfp : fp1 ≤ fp2) :
    computeCapacity bits maxElements fp1 ≤ computeCapacity bits maxElements fp2 := by
  unfold computeCapacity
  by_cases h0 : bits = 0
  · simp [h0]
  · have hne : (bits == 0) = false := by simp [h0]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    split
    · exact Nat.le_refl _
    · split
      · split
        · exact Nat.le_refl _
        · exact Nat.le_add_right _ _
      · split
        · omega
        · have hdiv : (fp1 - baseFPBits bits maxElements + bits - 1) / bits ≤
              (fp2 - baseFPBits bits maxElements + bits - 1) / bits :=
            Nat.div_le_div_right (by omega)
          omega

theorem computeMaxElements_zero_bits (capacity fpbits : Nat) :
    computeMaxElements 0 capacity fpbits = 0 := by
  simp [computeMaxElements]

private theorem computeMaxElementsLoop_le (bits capacity fpbits : Nat) (maxElements : Nat) :
    computeMaxElementsLoop bits capacity fpbits maxElements ≤ maxElements := by
  unfold computeMaxElementsLoop
  dsimp only
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.zero_le _
    · have hle := computeMaxElementsLoop_le bits capacity fpbits
        (maxElements - (computeCapacity bits maxElements fpbits - capacity))
      omega
termination_by maxElements
decreasing_by omega

theorem computeMaxElements_le_capacity (bits capacity fpbits : Nat) :
    computeMaxElements bits capacity fpbits ≤ capacity := by
  unfold computeMaxElements
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.le_refl _
    · exact computeMaxElementsLoop_le bits capacity fpbits capacity

theorem computeMaxElements_zero_fpbits (bits capacity : Nat) (hb : 0 < bits) :
    computeMaxElements bits capacity 0 = capacity := by
  unfold computeMaxElements
  have hne : (bits == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · unfold computeMaxElementsLoop
    simp [computeCapacity_zero_fpbits bits capacity hb]

private theorem computeMaxElementsLoop_sound (bits capacity fpbits : Nat) (maxElements m : Nat)
    (heq : computeMaxElementsLoop bits capacity fpbits maxElements = m) (hm : 0 < m) :
    computeCapacity bits m fpbits ≤ capacity := by
  unfold computeMaxElementsLoop at heq
  dsimp only at heq
  split at heq
  · subst heq; assumption
  · split at heq
    · omega
    · exact computeMaxElementsLoop_sound bits capacity fpbits
        (maxElements - (computeCapacity bits maxElements fpbits - capacity)) m heq hm
termination_by maxElements
decreasing_by omega

theorem computeMaxElements_sound (bits capacity fpbits m : Nat)
    (hb : 0 < bits) (heq : computeMaxElements bits capacity fpbits = m) (hm : 0 < m) :
    computeCapacity bits m fpbits ≤ capacity := by
  unfold computeMaxElements at heq
  have hne : (bits == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at heq
  split at heq
  · rename_i hgt
    subst heq
    unfold computeCapacity
    simp [hne, hgt]
  · exact computeMaxElementsLoop_sound bits capacity fpbits capacity m heq hm

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem natFact_pos : ∀ n, 0 < natFact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (natFact_pos n)

private def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

private def falling : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => (n + 1) * falling n k

private theorem falling_eq_zero_of_lt : ∀ n k, n < k → falling n k = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [falling, falling_eq_zero_of_lt n k (by omega), Nat.mul_zero]

private theorem falling_succ_right : ∀ n k, falling n (k + 1) = (n - k) * falling n k
  | 0, k => by simp [falling]
  | n + 1, 0 => by simp [falling]
  | n + 1, k + 1 => by
    simp only [falling]
    rw [falling_succ_right n k]
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub, ← Nat.mul_assoc, Nat.mul_comm (n + 1) (n - k), Nat.mul_assoc]

private theorem falling_le_pow : ∀ n k, falling n k ≤ n ^ k
  | _, 0 => by simp [falling]
  | n, k + 1 => by
    rw [falling_succ_right, Nat.pow_succ, Nat.mul_comm (n ^ k) n]
    exact Nat.mul_le_mul (Nat.sub_le n k) (falling_le_pow n k)

private theorem choose_mul_fact : ∀ n k, choose n k * natFact k = falling n k
  | n, 0 => by simp [choose, natFact, falling]
  | 0, k + 1 => by simp [choose, falling]
  | n + 1, k + 1 => by
    simp only [choose, natFact, falling]
    rw [Nat.add_mul]
    have h1 : choose n k * ((k + 1) * natFact k) = (k + 1) * falling n k := by
      rw [← Nat.mul_assoc, Nat.mul_comm (choose n k) (k + 1), Nat.mul_assoc, choose_mul_fact n k]
    have h2 : choose n (k + 1) * ((k + 1) * natFact k) = falling n (k + 1) :=
      choose_mul_fact n (k + 1)
    rw [h1, h2, falling_succ_right]
    by_cases hkn : k ≤ n
    · rw [← Nat.add_mul, show k + 1 + (n - k) = n + 1 by omega]
    · have hlt : n < k := by omega
      rw [falling_eq_zero_of_lt n k hlt, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]

private def binomSum (n a b : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => binomSum n a b m + choose n m * a ^ (n - m) * b ^ m

private theorem choose_eq_zero_of_lt : ∀ n k, n < k → choose n k = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [choose, choose_eq_zero_of_lt n k (by omega), choose_eq_zero_of_lt n (k + 1) (by omega)]

private theorem binomSum_step_aux (n a b : Nat) :
    ∀ m, m ≤ n →
      binomSum (n + 1) a b (m + 1) =
        a * binomSum n a b (m + 1) + b * binomSum n a b m
  | 0, _ => by
    simp only [binomSum, choose, Nat.sub_zero, Nat.pow_zero, Nat.mul_one, Nat.one_mul,
      Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.pow_succ]
    ac_rfl
  | m + 1, hm => by
    have hlhs : binomSum (n + 1) a b (m + 2) =
        binomSum (n + 1) a b (m + 1) + choose (n + 1) (m + 1) * a ^ (n + 1 - (m + 1)) * b ^ (m + 1) := rfl
    have hr1 : binomSum n a b (m + 2) =
        binomSum n a b (m + 1) + choose n (m + 1) * a ^ (n - (m + 1)) * b ^ (m + 1) := rfl
    have hr2 : binomSum n a b (m + 1) =
        binomSum n a b m + choose n m * a ^ (n - m) * b ^ m := rfl
    rw [hlhs, binomSum_step_aux n a b m (by omega), hr1, hr2]
    have hch : choose (n + 1) (m + 1) = choose n m + choose n (m + 1) := rfl
    rw [hch, Nat.add_mul, Nat.add_mul]
    have hsub1 : n + 1 - (m + 1) = n - m := by omega
    have hsub2 : n + 1 - (m + 1) = (n - (m + 1)) + 1 := by omega
    have ht1 : choose n m * a ^ (n + 1 - (m + 1)) * b ^ (m + 1) =
        b * (choose n m * a ^ (n - m) * b ^ m) := by
      rw [hsub1, Nat.pow_succ]; ac_rfl
    have ht2 : choose n (m + 1) * a ^ (n + 1 - (m + 1)) * b ^ (m + 1) =
        a * (choose n (m + 1) * a ^ (n - (m + 1)) * b ^ (m + 1)) := by
      rw [hsub2, Nat.pow_succ]; ac_rfl
    rw [ht1, ht2, Nat.mul_add a, Nat.mul_add a, Nat.mul_add b]
    have hmul_a : a * (binomSum n a b m + choose n m * a ^ (n - m) * b ^ m) =
        a * binomSum n a b m + a * (choose n m * a ^ (n - m) * b ^ m) := Nat.mul_add a _ _
    omega

private theorem binom_expand (a b : Nat) : ∀ n, binomSum n a b (n + 1) = (a + b) ^ n
  | 0 => by simp [binomSum, choose]
  | n + 1 => by
    have hlast : binomSum (n + 1) a b (n + 2) =
        binomSum (n + 1) a b (n + 1) + choose (n + 1) (n + 1) * a ^ 0 * b ^ (n + 1) := by
      simp only [binomSum, Nat.sub_self]
    have hcn : choose n n = 1 := by
      clear hlast
      induction n with
      | zero => rfl
      | succ k ih => simp [choose, ih, choose_eq_zero_of_lt k (k + 1) (by omega)]
    have hcn1 : choose (n + 1) (n + 1) = 1 := by
      simp [choose, hcn, choose_eq_zero_of_lt n (n + 1) (by omega)]
    have hlast_b : b * binomSum n a b (n + 1) =
        b * binomSum n a b n + b ^ (n + 1) := by
      have hb : binomSum n a b (n + 1) = binomSum n a b n + choose n n * a ^ 0 * b ^ n := by
        simp only [binomSum, Nat.sub_self]
      rw [hb, hcn, Nat.mul_add, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.pow_succ]
      ac_rfl
    rw [hlast, binomSum_step_aux n a b n (Nat.le_refl n), hcn1, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    rw [Nat.pow_succ (a + b) n, Nat.mul_add, ← binom_expand a b n,
      Nat.mul_comm (binomSum n a b (n + 1)) a, Nat.mul_comm (binomSum n a b (n + 1)) b, hlast_b]
    omega

private theorem binomSum_one_term_bound (n k : Nat) :
    choose n k * n ^ (n - k) * natFact k ≤ n ^ n := by
  by_cases hkn : k ≤ n
  · have h1 : choose n k * n ^ (n - k) * natFact k = (choose n k * natFact k) * n ^ (n - k) := by
      ac_rfl
    rw [h1, choose_mul_fact]
    have h2 : falling n k * n ^ (n - k) ≤ n ^ k * n ^ (n - k) :=
      Nat.mul_le_mul_right _ (falling_le_pow n k)
    rw [← Nat.pow_add, show k + (n - k) = n by omega] at h2
    exact h2
  · rw [choose_eq_zero_of_lt n k (by omega), Nat.zero_mul, Nat.zero_mul]
    exact Nat.zero_le _

private theorem natFact_ge_five_pow : ∀ r, 120 * 5 ^ r ≤ natFact (r + 5)
  | 0 => by decide
  | r + 1 => by
    have ih := natFact_ge_five_pow r
    have hstep : natFact (r + 1 + 5) = (r + 6) * natFact (r + 5) := rfl
    rw [hstep, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (120 * 5 ^ r) 5]
    exact Nat.mul_le_mul (by omega) ih

private def binomTail (n : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => binomTail n r + choose n (r + 5) * n ^ (n - (r + 5))

private theorem binomTail_bound (n : Nat) :
    ∀ r, 5 ^ r * (96 * binomTail n r) ≤ (5 ^ r - 1) * n ^ n
  | 0 => by simp [binomTail]
  | r + 1 => by
    simp only [binomTail, Nat.mul_add]
    have ih := binomTail_bound n r
    have hterm_le : 5 ^ (r + 1) * (96 * (choose n (r + 5) * n ^ (n - (r + 5)))) ≤ 4 * n ^ n := by
      have hf := natFact_ge_five_pow r
      have hb := binomSum_one_term_bound n (r + 5)
      have hmul : choose n (r + 5) * n ^ (n - (r + 5)) * (120 * 5 ^ r) ≤ n ^ n :=
        Nat.le_trans (Nat.mul_le_mul_left _ hf) hb
      have hmul4 := Nat.mul_le_mul_left 4 hmul
      have hlhs : 4 * (choose n (r + 5) * n ^ (n - (r + 5)) * (120 * 5 ^ r)) =
          5 ^ (r + 1) * (96 * (choose n (r + 5) * n ^ (n - (r + 5)))) := by
        rw [Nat.pow_succ]
        have h480 : 4 * 120 = 5 * 96 := rfl
        calc 4 * (choose n (r + 5) * n ^ (n - (r + 5)) * (120 * 5 ^ r))
            = (4 * 120) * (5 ^ r * (choose n (r + 5) * n ^ (n - (r + 5)))) := by ac_rfl
          _ = (5 * 96) * (5 ^ r * (choose n (r + 5) * n ^ (n - (r + 5)))) := by rw [h480]
          _ = (5 ^ r * 5) * (96 * (choose n (r + 5) * n ^ (n - (r + 5)))) := by ac_rfl
      rw [← hlhs]
      exact hmul4
    have hp : 1 ≤ 5 ^ r := Nat.one_le_pow r 5 (by decide)
    have hstep : 5 ^ (r + 1) * (96 * binomTail n r) ≤ 5 * ((5 ^ r - 1) * n ^ n) := by
      rw [Nat.pow_succ, Nat.mul_comm (5 ^ r) 5, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 5 ih
    have hcomb : 5 * ((5 ^ r - 1) * n ^ n) + 4 * n ^ n = (5 ^ (r + 1) - 1) * n ^ n := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.pow_succ]
      congr 1
      omega
    omega

private theorem binomSum_split5 (n : Nat) :
    ∀ r, binomSum n n 1 (r + 5) = binomSum n n 1 5 + binomTail n r
  | 0 => by simp [binomTail]
  | r + 1 => by
    have hlhs : binomSum n n 1 (r + 1 + 5) =
        binomSum n n 1 (r + 5) + choose n (r + 5) * n ^ (n - (r + 5)) * 1 ^ (r + 5) := rfl
    have hrhs : binomTail n (r + 1) =
        binomTail n r + choose n (r + 5) * n ^ (n - (r + 5)) := rfl
    rw [hlhs, hrhs, Nat.one_pow, Nat.mul_one, binomSum_split5 n r, Nat.add_assoc]

private theorem pow_succ_le_87_div_32 (n : Nat) :
    32 * (n + 1) ^ n ≤ 87 * n ^ n := by
  have hexp : binomSum n n 1 (n + 1) = (n + 1) ^ n := binom_expand n 1 n
  rw [← hexp]
  have hfirst5 : ∀ m, m ≤ 5 → 96 * binomSum n n 1 m ≤ 260 * n ^ n := by
    have h0 : 96 * (choose n 0 * n ^ (n - 0) * 1 ^ 0) ≤ 96 * n ^ n := by
      simp [choose]
    have h1 : 96 * (choose n 1 * n ^ (n - 1) * 1 ^ 1) ≤ 96 * n ^ n := by
      simpa [natFact] using Nat.mul_le_mul_left 96 (binomSum_one_term_bound n 1)
    have h2 : 96 * (choose n 2 * n ^ (n - 2) * 1 ^ 2) ≤ 48 * n ^ n := by
      have hb := binomSum_one_term_bound n 2
      have hf : natFact 2 = 2 := rfl
      rw [hf] at hb
      have hmul := Nat.mul_le_mul_left 48 hb
      have heq : 48 * (choose n 2 * n ^ (n - 2) * 2) = 96 * (choose n 2 * n ^ (n - 2) * 1 ^ 2) := by
        simp only [Nat.one_pow, Nat.mul_one]
        calc 48 * (choose n 2 * n ^ (n - 2) * 2)
            = (48 * 2) * (choose n 2 * n ^ (n - 2)) := by ac_rfl
          _ = 96 * (choose n 2 * n ^ (n - 2)) := rfl
      omega
    have h3 : 96 * (choose n 3 * n ^ (n - 3) * 1 ^ 3) ≤ 16 * n ^ n := by
      have hb := binomSum_one_term_bound n 3
      have hf : natFact 3 = 6 := rfl
      rw [hf] at hb
      have hmul := Nat.mul_le_mul_left 16 hb
      have heq : 16 * (choose n 3 * n ^ (n - 3) * 6) = 96 * (choose n 3 * n ^ (n - 3) * 1 ^ 3) := by
        simp only [Nat.one_pow, Nat.mul_one]
        calc 16 * (choose n 3 * n ^ (n - 3) * 6)
            = (16 * 6) * (choose n 3 * n ^ (n - 3)) := by ac_rfl
          _ = 96 * (choose n 3 * n ^ (n - 3)) := rfl
      omega
    have h4 : 96 * (choose n 4 * n ^ (n - 4) * 1 ^ 4) ≤ 4 * n ^ n := by
      have hb := binomSum_one_term_bound n 4
      have hf : natFact 4 = 24 := rfl
      rw [hf] at hb
      have hmul := Nat.mul_le_mul_left 4 hb
      have heq : 4 * (choose n 4 * n ^ (n - 4) * 24) = 96 * (choose n 4 * n ^ (n - 4) * 1 ^ 4) := by
        simp only [Nat.one_pow, Nat.mul_one]
        calc 4 * (choose n 4 * n ^ (n - 4) * 24)
            = (4 * 24) * (choose n 4 * n ^ (n - 4)) := by ac_rfl
          _ = 96 * (choose n 4 * n ^ (n - 4)) := rfl
      omega
    intro m hm
    have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [binomSum]
    · simp only [binomSum, Nat.zero_add]; omega
    · simp only [binomSum, Nat.zero_add, Nat.mul_add]; omega
    · simp only [binomSum, Nat.zero_add, Nat.mul_add]; omega
    · simp only [binomSum, Nat.zero_add, Nat.mul_add]; omega
    · simp only [binomSum, Nat.zero_add, Nat.mul_add]; omega
  by_cases hn5 : n + 1 ≤ 5
  · have h := hfirst5 (n + 1) hn5
    omega
  · obtain ⟨r, hr⟩ : ∃ r, n + 1 = r + 5 := ⟨n + 1 - 5, by omega⟩
    rw [hr, binomSum_split5 n r]
    have h5 := hfirst5 5 (Nat.le_refl 5)
    have ht := binomTail_bound n r
    have htail_le : 96 * binomTail n r ≤ n ^ n := by
      have h5pos : 0 < 5 ^ r := Nat.pow_pos (by decide)
      have hle : 5 ^ r * (96 * binomTail n r) ≤ 5 ^ r * n ^ n :=
        Nat.le_trans ht (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))
      exact Nat.le_of_mul_le_mul_left hle h5pos
    omega

theorem natFact_pow_lower : ∀ n, 32 ^ n * n ^ n ≤ 87 ^ n * natFact n
  | 0 => by simp [natFact]
  | n + 1 => by
    by_cases hn0 : n = 0
    · subst hn0; decide
    · have ih := natFact_pow_lower n
      have hstep := pow_succ_le_87_div_32 n
      have h1 : 32 ^ (n + 1) * (n + 1) ^ (n + 1) =
          (32 ^ n * (n + 1)) * (32 * (n + 1) ^ n) := by
        rw [Nat.pow_succ 32 n, Nat.pow_succ (n + 1) n]; ac_rfl
      rw [h1]
      have h2 : (32 ^ n * (n + 1)) * (32 * (n + 1) ^ n) ≤ (32 ^ n * (n + 1)) * (87 * n ^ n) :=
        Nat.mul_le_mul_left _ hstep
      have h3 : (32 ^ n * (n + 1)) * (87 * n ^ n) = (87 * (n + 1)) * (32 ^ n * n ^ n) := by ac_rfl
      have h4 : (87 * (n + 1)) * (32 ^ n * n ^ n) ≤ (87 * (n + 1)) * (87 ^ n * natFact n) :=
        Nat.mul_le_mul_left _ ih
      have h5 : (87 * (n + 1)) * (87 ^ n * natFact n) = 87 ^ (n + 1) * natFact (n + 1) := by
        simp only [natFact]
        rw [Nat.pow_succ 87 n]; ac_rfl
      omega

private theorem binomSum_mono (n a b : Nat) : ∀ m1 m2, m1 ≤ m2 → binomSum n a b m1 ≤ binomSum n a b m2 := by
  intro m1 m2 hle
  obtain ⟨d, rfl⟩ : ∃ d, m2 = m1 + d := ⟨m2 - m1, by omega⟩
  induction d with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [binomSum]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

private theorem pow_succ_ge_5_div_2 (n : Nat) (hn : 6 ≤ n) :
    5 * n ^ n ≤ 2 * (n + 1) ^ n := by
  have hexp : binomSum n n 1 (n + 1) = (n + 1) ^ n := binom_expand n 1 n
  have hge4 : binomSum n n 1 4 ≤ (n + 1) ^ n := by
    rw [← hexp]
    exact binomSum_mono n n 1 4 (n + 1) (by omega)
  have ht0 : choose n 0 * n ^ (n - 0) * 1 ^ 0 = n ^ n := by simp [choose]
  have ht1 : choose n 1 * n ^ (n - 1) * 1 ^ 1 = n ^ n := by
    have hc1 : choose n 1 = n := by
      have h := choose_mul_fact n 1
      simp [natFact, falling_succ_right, falling] at h
      exact h
    rw [hc1, Nat.one_pow, Nat.mul_one]
    have hpow : n ^ n = n ^ (n - 1) * n := by
      conv => lhs; arg 2; rw [show n = (n - 1) + 1 by omega]
      exact Nat.pow_succ n (n - 1)
    rw [hpow, Nat.mul_comm]
  have ht2 : 2 * n * (choose n 2 * n ^ (n - 2) * 1 ^ 2) = (n - 1) * n ^ n := by
    have hc2 : choose n 2 * 2 = n * (n - 1) := by
      have h := choose_mul_fact n 2
      have hf2 : natFact 2 = 2 := rfl
      rw [hf2, falling_succ_right, falling_succ_right] at h
      simp only [falling, Nat.sub_zero, Nat.mul_one] at h
      rw [Nat.mul_comm (n - 1) n] at h
      exact h
    simp only [Nat.one_pow, Nat.mul_one]
    have hpow : n ^ n = n ^ (n - 2) * n * n := by
      conv => lhs; arg 2; rw [show n = (n - 2) + 1 + 1 by omega]
      rw [Nat.pow_succ, Nat.pow_succ]
    calc 2 * n * (choose n 2 * n ^ (n - 2))
        = (choose n 2 * 2) * (n * n ^ (n - 2)) := by ac_rfl
      _ = (n * (n - 1)) * (n * n ^ (n - 2)) := by rw [hc2]
      _ = (n - 1) * (n ^ (n - 2) * n * n) := by ac_rfl
      _ = (n - 1) * n ^ n := by rw [← hpow]
  have ht3 : 6 * n * n * (choose n 3 * n ^ (n - 3) * 1 ^ 3) = (n - 1) * (n - 2) * n ^ n := by
    have hc3 : choose n 3 * 6 = n * (n - 1) * (n - 2) := by
      have h := choose_mul_fact n 3
      have hf3 : natFact 3 = 6 := rfl
      rw [hf3, falling_succ_right, falling_succ_right, falling_succ_right] at h
      simp only [falling, Nat.sub_zero, Nat.mul_one] at h
      rw [h]; ac_rfl
    simp only [Nat.one_pow, Nat.mul_one]
    have hpow : n ^ n = n ^ (n - 3) * n * n * n := by
      conv => lhs; arg 2; rw [show n = (n - 3) + 1 + 1 + 1 by omega]
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    calc 6 * n * n * (choose n 3 * n ^ (n - 3))
        = (choose n 3 * 6) * (n * n * n ^ (n - 3)) := by ac_rfl
      _ = (n * (n - 1) * (n - 2)) * (n * n * n ^ (n - 3)) := by rw [hc3]
      _ = (n - 1) * (n - 2) * (n ^ (n - 3) * n * n * n) := by ac_rfl
      _ = (n - 1) * (n - 2) * n ^ n := by rw [← hpow]
  have hsum4 : 12 * n * n * binomSum n n 1 4 =
      (24 * (n * n) + 6 * (n * (n - 1)) + 2 * ((n - 1) * (n - 2))) * n ^ n := by
    simp only [binomSum, Nat.zero_add, ht0, ht1]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have ha : 12 * n * n * n ^ n + 12 * n * n * n ^ n = 24 * (n * n) * n ^ n := by
      have h12 : 12 * n * n = 12 * (n * n) := Nat.mul_assoc 12 n n
      rw [h12, ← Nat.add_mul, ← Nat.add_mul]
    have hb : 12 * n * n * (choose n 2 * n ^ (n - 2) * 1 ^ 2) = 6 * (n * (n - 1)) * n ^ n := by
      have h12 : 12 * n * n = (6 * n) * (2 * n) := by
        calc 12 * n * n = (6 * 2) * (n * n) := by rw [Nat.mul_assoc]
          _ = (6 * n) * (2 * n) := by ac_rfl
      rw [h12, Nat.mul_assoc (6 * n), ht2]; ac_rfl
    have hc : 12 * n * n * (choose n 3 * n ^ (n - 3) * 1 ^ 3) = 2 * ((n - 1) * (n - 2)) * n ^ n := by
      have h12 : 12 * n * n = 2 * (6 * n * n) := by
        calc 12 * n * n = (2 * 6) * (n * n) := by rw [Nat.mul_assoc]
          _ = 2 * (6 * n * n) := by ac_rfl
      rw [h12, Nat.mul_assoc 2, ht3]; ac_rfl
    rw [ha, hb, hc, ← Nat.add_mul, ← Nat.add_mul]
  have hcoef : 30 * (n * n) ≤ 24 * (n * n) + 6 * (n * (n - 1)) + 2 * ((n - 1) * (n - 2)) := by
    have hnn1 : n * (n - 1) + n = n * n := by
      rw [← Nat.mul_add_one, show n - 1 + 1 = n by omega]
    have hquad : 2 * ((n - 1) * (n - 2)) ≥ 6 * n := by
      have h1 : 4 ≤ n - 2 := by omega
      have h2 : 4 * (n - 1) ≤ (n - 1) * (n - 2) := by
        rw [Nat.mul_comm 4 (n - 1)]
        exact Nat.mul_le_mul_left (n - 1) h1
      omega
    omega
  have hmul : 30 * (n * n) * n ^ n ≤ 12 * n * n * (n + 1) ^ n := by
    calc 30 * (n * n) * n ^ n
        ≤ (24 * (n * n) + 6 * (n * (n - 1)) + 2 * ((n - 1) * (n - 2))) * n ^ n :=
          Nat.mul_le_mul_right _ hcoef
      _ = 12 * n * n * binomSum n n 1 4 := hsum4.symm
      _ ≤ 12 * n * n * (n + 1) ^ n := Nat.mul_le_mul_left _ hge4
  have hpos : 0 < 6 * (n * n) := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
  have hfac1 : 30 * (n * n) * n ^ n = (6 * (n * n)) * (5 * n ^ n) := by
    calc 30 * (n * n) * n ^ n = (6 * 5) * (n * n) * n ^ n := rfl
      _ = (6 * (n * n)) * (5 * n ^ n) := by ac_rfl
  have hfac2 : 12 * n * n * (n + 1) ^ n = (6 * (n * n)) * (2 * (n + 1) ^ n) := by
    calc 12 * n * n * (n + 1) ^ n = (6 * 2) * (n * n) * (n + 1) ^ n := by rw [Nat.mul_assoc 12]
      _ = (6 * (n * n)) * (2 * (n + 1) ^ n) := by ac_rfl
  rw [hfac1, hfac2] at hmul
  exact Nat.le_of_mul_le_mul_left hmul hpos

theorem natFact_pow_upper : ∀ n, 1 ≤ n → 5 ^ n * natFact n ≤ 4 * 2 ^ n * n ^ n
  | 0, h => by omega
  | n + 1, _ => by
    by_cases hn6 : n < 6
    · have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have ih := natFact_pow_upper n (by omega)
      have hstep := pow_succ_ge_5_div_2 n (by omega)
      have h1 : 5 ^ (n + 1) * natFact (n + 1) = (5 * (n + 1)) * (5 ^ n * natFact n) := by
        simp only [natFact]
        rw [Nat.pow_succ 5 n]; ac_rfl
      have h2 : (5 * (n + 1)) * (5 ^ n * natFact n) ≤ (5 * (n + 1)) * (4 * 2 ^ n * n ^ n) :=
        Nat.mul_le_mul_left _ ih
      have h3 : (5 * (n + 1)) * (4 * 2 ^ n * n ^ n) = (4 * 2 ^ n * (n + 1)) * (5 * n ^ n) := by ac_rfl
      have h4 : (4 * 2 ^ n * (n + 1)) * (5 * n ^ n) ≤ (4 * 2 ^ n * (n + 1)) * (2 * (n + 1) ^ n) :=
        Nat.mul_le_mul_left _ hstep
      have h5 : (4 * 2 ^ n * (n + 1)) * (2 * (n + 1) ^ n) = 4 * 2 ^ (n + 1) * (n + 1) ^ (n + 1) := by
        rw [Nat.pow_succ 2 n, Nat.pow_succ (n + 1) n]; ac_rfl
      omega

private theorem l2_106_pow_bounds (n tbl : Nat) (hpos : 0 < n) (hlt : n < 2 ^ 32)
    (htbl_lo : 2 ^ tbl * 32 ^ 106 ≤ (32 + (((n <<< (32 - countBits n)) % (1 <<< 32)) >>> 26 &&& 31)) ^ 106)
    (htbl_hi : (33 + (((n <<< (32 - countBits n)) % (1 <<< 32)) >>> 26 &&& 31)) ^ 106 < 2 ^ (tbl + 6) * 32 ^ 106) :
    let l2 := 106 * (countBits n - 1) + tbl
    2 ^ l2 ≤ n ^ 106 ∧ n ^ 106 < 2 ^ (l2 + 6) := by
  obtain ⟨hb1, _, _⟩ := countBits_bounds n hpos hlt
  have hb32 : countBits n ≤ 32 := countBits_le_32 n
  obtain ⟨hsh, hshr_lo, _, hidx_eq, _⟩ := log2Fact_idx_formula n hpos hlt
  let idx := ((n <<< (32 - countBits n)) % (1 <<< 32)) >>> 26 &&& 31
  have hq : 32 + idx = (n * 2 ^ (32 - countBits n)) / 2 ^ 26 := by
    have : idx = (n * 2 ^ (32 - countBits n)) / 2 ^ 26 - 32 := hidx_eq
    have h32le : 32 ≤ (n * 2 ^ (32 - countBits n)) / 2 ^ 26 := by
      rw [hsh, Nat.shiftRight_eq_div_pow] at hshr_lo
      exact hshr_lo
    omega
  have hdiv_lo : (32 + idx) * 2 ^ 26 ≤ n * 2 ^ (32 - countBits n) := by
    rw [hq, Nat.mul_comm]
    exact Nat.mul_div_le _ _
  have hdiv_hi : n * 2 ^ (32 - countBits n) < (33 + idx) * 2 ^ 26 := by
    have hmod := Nat.div_add_mod (n * 2 ^ (32 - countBits n)) (2 ^ 26)
    have hltm := Nat.mod_lt (n * 2 ^ (32 - countBits n)) (Nat.two_pow_pos 26)
    rw [show 33 + idx = (32 + idx) + 1 by omega, hq, Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2 ^ 26)]
    omega
  have hpow31 : 2 ^ (32 - countBits n) * 2 ^ (countBits n - 1) = 32 * 2 ^ 26 := by
    rw [← Nat.pow_add, show 32 - countBits n + (countBits n - 1) = 31 by omega]
  have hmul_lo : (32 + idx) * 2 ^ (countBits n - 1) ≤ 32 * n := by
    have h1 := Nat.mul_le_mul_right (2 ^ (countBits n - 1)) hdiv_lo
    rw [Nat.mul_assoc n, hpow31] at h1
    have ha : (32 + idx) * 2 ^ 26 * 2 ^ (countBits n - 1) =
        ((32 + idx) * 2 ^ (countBits n - 1)) * 2 ^ 26 := by ac_rfl
    have hb : n * (32 * 2 ^ 26) = (32 * n) * 2 ^ 26 := by ac_rfl
    rw [ha, hb] at h1
    exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos 26)
  have hmul_hi : 32 * n < (33 + idx) * 2 ^ (countBits n - 1) := by
    have h1 := Nat.mul_lt_mul_of_pos_right hdiv_hi (Nat.two_pow_pos (countBits n - 1))
    rw [Nat.mul_assoc n, hpow31] at h1
    have ha : n * (32 * 2 ^ 26) = (32 * n) * 2 ^ 26 := by ac_rfl
    have hb : (33 + idx) * 2 ^ 26 * 2 ^ (countBits n - 1) =
        ((33 + idx) * 2 ^ (countBits n - 1)) * 2 ^ 26 := by ac_rfl
    rw [ha, hb] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  have h32pos : 0 < 32 ^ 106 := Nat.pow_pos (by omega)
  constructor
  · have h1 : 2 ^ (106 * (countBits n - 1) + tbl) * 32 ^ 106 ≤ n ^ 106 * 32 ^ 106 := by
      calc 2 ^ (106 * (countBits n - 1) + tbl) * 32 ^ 106
          = (2 ^ (countBits n - 1)) ^ 106 * (2 ^ tbl * 32 ^ 106) := by
              rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm (countBits n - 1) 106, Nat.mul_assoc]
        _ ≤ (2 ^ (countBits n - 1)) ^ 106 * (32 + idx) ^ 106 :=
              Nat.mul_le_mul_left _ htbl_lo
        _ = ((32 + idx) * 2 ^ (countBits n - 1)) ^ 106 := by
              rw [Nat.mul_pow, Nat.mul_comm]
        _ ≤ (32 * n) ^ 106 := Nat.pow_le_pow_left hmul_lo 106
        _ = n ^ 106 * 32 ^ 106 := by rw [Nat.mul_pow, Nat.mul_comm]
    exact Nat.le_of_mul_le_mul_right h1 h32pos
  · have h1 : n ^ 106 * 32 ^ 106 < 2 ^ (106 * (countBits n - 1) + tbl + 6) * 32 ^ 106 := by
      calc n ^ 106 * 32 ^ 106
          = (32 * n) ^ 106 := by rw [Nat.mul_pow, Nat.mul_comm]
        _ < ((33 + idx) * 2 ^ (countBits n - 1)) ^ 106 := Nat.pow_lt_pow_left hmul_hi (by omega)
        _ = (2 ^ (countBits n - 1)) ^ 106 * (33 + idx) ^ 106 := by rw [Nat.mul_pow, Nat.mul_comm]
        _ < (2 ^ (countBits n - 1)) ^ 106 * (2 ^ (tbl + 6) * 32 ^ 106) :=
              Nat.mul_lt_mul_of_pos_left htbl_hi (Nat.pow_pos (Nat.two_pow_pos _))
        _ = 2 ^ (106 * (countBits n - 1) + tbl + 6) * 32 ^ 106 := by
              rw [← Nat.mul_assoc, ← Nat.pow_mul, Nat.mul_comm (countBits n - 1) 106,
                ← Nat.pow_add, Nat.add_assoc]
    exact Nat.lt_of_mul_lt_mul_right h1

private theorem pow87_le_pow32_pow2 : 87 ^ 212 ≤ 32 ^ 212 * (2 ^ 153) ^ 2 := by
  decide

private theorem pow2_le_pow5 : (2 ^ 246) ^ 2 ≤ 5 ^ 212 := by
  decide

private theorem pow2_168_lt_pow3_106 : 2 ^ 168 < 3 ^ 106 := by
  decide

private theorem log2Fact_upper_pow_core (n : Nat) (h3 : 3 ≤ n) (hlt : n < 2 ^ 32)
    (arr : Array Nat)
    (harr : ∀ i : Fin 32,
      2 ^ (arr.getD i.val 0) * 32 ^ 106 ≤ (32 + i.val) ^ 106 ∧
      (32 + i.val) ^ 106 < 2 ^ (arr.getD i.val 0 + 1) * 32 ^ 106 ∧
      (33 + i.val) ^ 106 < 2 ^ (arr.getD i.val 0 + 6) * 32 ^ 106) :
    let b := countBits n
    let idx := ((n <<< (32 - b)) % (1 <<< 32)) >>> 26 &&& 31
    let l2 := 106 * (b - 1) + arr.getD idx 0
    let q := (418079 * (2 * n + 1) * l2 + 117504694 - 127870026 * n) / 88632748
    2 ^ (212 * q) ≤ 2 ^ (282 + n) * n ^ 106 * (natFact n) ^ 212 := by
  have hpos : 0 < n := by omega
  obtain ⟨_, _, _, _, hidx_lt⟩ := log2Fact_idx_formula n hpos hlt
  let idx := ((n <<< (32 - countBits n)) % (1 <<< 32)) >>> 26 &&& 31
  have htbl := harr ⟨idx, hidx_lt⟩
  obtain ⟨hl2_lo, hl2_hi⟩ := l2_106_pow_bounds n (arr.getD idx 0) hpos hlt htbl.1 htbl.2.2
  let l2 := 106 * (countBits n - 1) + arr.getD idx 0
  let q := (418079 * (2 * n + 1) * l2 + 117504694 - 127870026 * n) / 88632748
  change 2 ^ (212 * q) ≤ 2 ^ (282 + n) * n ^ 106 * (natFact n) ^ 212
  have hl2_ge : 163 ≤ l2 := by
    have h3n : 2 ^ 168 < 2 ^ (l2 + 6) :=
      Nat.lt_trans pow2_168_lt_pow3_106 (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left h3 106) hl2_hi)
    rcases Nat.lt_or_ge 168 (l2 + 6) with h | h
    · omega
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
  have hsub_ge : 127870026 * n ≤ 418079 * (2 * n + 1) * l2 := by
    have h1 : 127870026 * n ≤ 418079 * (2 * n) * 163 := by omega
    have h2 : 418079 * (2 * n) * 163 ≤ 418079 * (2 * n + 1) * l2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 418079 (by omega)) hl2_ge
    exact Nat.le_trans h1 h2
  have hq_le : 212 * q + 305 * n ≤ (2 * n + 1) * l2 + 282 := by
    have hmul := Nat.mul_div_le (418079 * (2 * n + 1) * l2 + 117504694 - 127870026 * n) 88632748
    have h88 : 88632748 * q = 418079 * (212 * q) := by
      rw [← Nat.mul_assoc]
    have h418 : 418079 * (2 * n + 1) * l2 = 418079 * ((2 * n + 1) * l2) := Nat.mul_assoc _ _ _
    have h305 : 418079 * (305 * n) ≤ 127870026 * n := by omega
    have h282 : 117504694 ≤ 418079 * 282 := by decide
    have htot : 418079 * (212 * q + 305 * n) ≤ 418079 * ((2 * n + 1) * l2 + 282) := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    exact Nat.le_of_mul_le_mul_left htot (by decide)
  have hp1 : 2 ^ (212 * q + 305 * n) ≤ 2 ^ ((2 * n + 1) * l2 + 282) :=
    Nat.pow_le_pow_right (by decide) hq_le
  have hp2 : 2 ^ ((2 * n + 1) * l2) ≤ (n ^ n) ^ 212 * n ^ 106 := by
    calc 2 ^ ((2 * n + 1) * l2)
        = (2 ^ l2) ^ (2 * n + 1) := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ ≤ (n ^ 106) ^ (2 * n + 1) := Nat.pow_le_pow_left hl2_lo _
      _ = (n ^ 106) ^ (2 * n) * n ^ 106 := Nat.pow_succ _ _
      _ = (n ^ n) ^ 212 * n ^ 106 := by
            congr 1
            rw [← Nat.pow_mul, ← Nat.pow_mul]
            congr 1
            omega
  have hfac_low : 32 ^ (212 * n) * (n ^ n) ^ 212 ≤ 87 ^ (212 * n) * (natFact n) ^ 212 := by
    have h := Nat.pow_le_pow_left (natFact_pow_lower n) 212
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul 32, ← Nat.pow_mul 87, Nat.mul_comm n 212] at h
    exact h
  have h87 : 87 ^ (212 * n) ≤ 32 ^ (212 * n) * 2 ^ (306 * n) := by
    have h1 : 87 ^ 212 ≤ 32 ^ 212 * 2 ^ (153 * 2) := by
      have hp := pow87_le_pow32_pow2
      rw [← Nat.pow_mul] at hp
      exact hp
    have h2 := Nat.pow_le_pow_left h1 n
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h2
    exact h2
  have hnn : (n ^ n) ^ 212 ≤ 2 ^ (306 * n) * (natFact n) ^ 212 := by
    have hcomb : 32 ^ (212 * n) * (n ^ n) ^ 212 ≤
        32 ^ (212 * n) * (2 ^ (306 * n) * (natFact n) ^ 212) := by
      calc 32 ^ (212 * n) * (n ^ n) ^ 212
          ≤ 87 ^ (212 * n) * (natFact n) ^ 212 := hfac_low
        _ ≤ (32 ^ (212 * n) * 2 ^ (306 * n)) * (natFact n) ^ 212 :=
              Nat.mul_le_mul_right _ h87
        _ = 32 ^ (212 * n) * (2 ^ (306 * n) * (natFact n) ^ 212) := Nat.mul_assoc _ _ _
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by omega))
  have hbig : 2 ^ (305 * n) * 2 ^ (212 * q) ≤
      2 ^ (305 * n) * (2 ^ (282 + n) * n ^ 106 * (natFact n) ^ 212) := by
    calc 2 ^ (305 * n) * 2 ^ (212 * q)
        = 2 ^ (212 * q + 305 * n) := by rw [← Nat.pow_add, Nat.add_comm]
      _ ≤ 2 ^ ((2 * n + 1) * l2 + 282) := hp1
      _ = 2 ^ 282 * 2 ^ ((2 * n + 1) * l2) := by rw [Nat.pow_add, Nat.mul_comm]
      _ ≤ 2 ^ 282 * ((n ^ n) ^ 212 * n ^ 106) := Nat.mul_le_mul_left _ hp2
      _ ≤ 2 ^ 282 * ((2 ^ (306 * n) * (natFact n) ^ 212) * n ^ 106) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hnn)
      _ = (2 ^ 282 * 2 ^ (306 * n)) * n ^ 106 * (natFact n) ^ 212 := by ac_rfl
      _ = 2 ^ (305 * n) * (2 ^ (282 + n) * n ^ 106 * (natFact n) ^ 212) := by
            rw [← Nat.pow_add, show 282 + 306 * n = 305 * n + (282 + n) by omega,
              Nat.pow_add, Nat.mul_assoc (2 ^ (305 * n)), Nat.mul_assoc (2 ^ (305 * n))]
  exact Nat.le_of_mul_le_mul_left hbig (Nat.two_pow_pos _)

theorem log2Factorial_upper_vs_factorial_pow (n : Nat) (hpos : 0 < n) (hlt : n < 2 ^ 32) :
    2 ^ (212 * log2Factorial n) ≤ 2 ^ (282 + n) * n ^ 106 * (natFact n) ^ 212 := by
  by_cases hn3 : n < 3
  · have hc : n = 1 ∨ n = 2 := by omega
    rcases hc with rfl | rfl
    · have hf1 : natFact 1 = 1 := rfl
      rw [log2Factorial_one, hf1, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.mul_one]
      exact Nat.one_le_two_pow
    · have h2 : log2Factorial 2 = 1 := rfl
      have hf2 : natFact 2 = 2 := rfl
      rw [h2, hf2]
      have hle : 2 ^ 212 ≤ 2 ^ 212 * (2 ^ 72 * 2 ^ 106 * 2 ^ 212) :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _))
      have heq : 2 ^ (282 + 2) * 2 ^ 106 * 2 ^ 212 = 2 ^ 212 * (2 ^ 72 * 2 ^ 106 * 2 ^ 212) := by
        have h284 : 282 + 2 = 212 + 72 := rfl
        rw [h284, Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc]
      rw [heq]
      exact hle
  · obtain ⟨hb1, _, _⟩ := countBits_bounds n hpos hlt
    unfold log2Factorial
    have hsh : (1 <<< 32 : Nat) = 2 ^ 32 := by decide
    have hm : n % (1 <<< 32) = n := Nat.mod_eq_of_lt (by rw [hsh]; exact hlt)
    have hne : (countBits n == 0) = false := by simp; omega
    have hnot3 : ¬(n < 3) := by omega
    simp only [hm, hne, hnot3, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    refine log2Fact_upper_pow_core n (by omega) hlt _ ?_
    decide

theorem log2Factorial_upper_vs_factorial (n : Nat) (hlt : n < 2 ^ 32) :
    log2Factorial n ≤ (natFact n).log2 + n / 212 + countBits n / 2 + 3 := by
  by_cases hn0 : n = 0
  · subst hn0; simp [log2Factorial_zero, natFact]
  · have hpos : 0 < n := by omega
    obtain ⟨_, _, hhi⟩ := countBits_bounds n hpos hlt
    have hpow := log2Factorial_upper_vs_factorial_pow n hpos hlt
    have hf_lt : natFact n < 2 ^ ((natFact n).log2 + 1) := Nat.lt_log2_self
    have hstrict : 2 ^ (212 * log2Factorial n) <
        2 ^ (282 + n + 106 * countBits n + 212 * ((natFact n).log2 + 1)) := by
      have h1 : n ^ 106 < 2 ^ (106 * countBits n) := by
        rw [Nat.mul_comm 106, Nat.pow_mul]
        exact Nat.pow_lt_pow_left hhi (by omega)
      have h2 : (natFact n) ^ 212 < 2 ^ (212 * ((natFact n).log2 + 1)) := by
        rw [Nat.mul_comm 212, Nat.pow_mul]
        exact Nat.pow_lt_pow_left hf_lt (by omega)
      calc 2 ^ (212 * log2Factorial n)
          ≤ 2 ^ (282 + n) * n ^ 106 * (natFact n) ^ 212 := hpow
        _ < 2 ^ (282 + n) * 2 ^ (106 * countBits n) * 2 ^ (212 * ((natFact n).log2 + 1)) := by
              have ha : 2 ^ (282 + n) * n ^ 106 < 2 ^ (282 + n) * 2 ^ (106 * countBits n) :=
                Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos _)
              have hb : 2 ^ (282 + n) * n ^ 106 * (natFact n) ^ 212 <
                  2 ^ (282 + n) * 2 ^ (106 * countBits n) * (natFact n) ^ 212 :=
                Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (natFact_pos n))
              have hc : 2 ^ (282 + n) * 2 ^ (106 * countBits n) * (natFact n) ^ 212 <
                  2 ^ (282 + n) * 2 ^ (106 * countBits n) * 2 ^ (212 * ((natFact n).log2 + 1)) :=
                Nat.mul_lt_mul_of_pos_left h2 (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
              exact Nat.lt_trans hb hc
        _ = 2 ^ (282 + n + 106 * countBits n + 212 * ((natFact n).log2 + 1)) := by
              rw [← Nat.pow_add, ← Nat.pow_add]
    have hexp : 212 * log2Factorial n < 282 + n + 106 * countBits n + 212 * ((natFact n).log2 + 1) := by
      rcases Nat.lt_or_ge (212 * log2Factorial n)
          (282 + n + 106 * countBits n + 212 * ((natFact n).log2 + 1)) with h | h
      · exact h
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
        omega
    omega

private theorem log2Fact_lower_pow_core (n : Nat) (h3 : 3 ≤ n) (hlt : n < 2 ^ 32)
    (arr : Array Nat)
    (harr : ∀ i : Fin 32,
      2 ^ (arr.getD i.val 0) * 32 ^ 106 ≤ (32 + i.val) ^ 106 ∧
      (32 + i.val) ^ 106 < 2 ^ (arr.getD i.val 0 + 1) * 32 ^ 106 ∧
      (33 + i.val) ^ 106 < 2 ^ (arr.getD i.val 0 + 6) * 32 ^ 106) :
    let b := countBits n
    let idx := ((n <<< (32 - b)) % (1 <<< 32)) >>> 26 &&& 31
    let l2 := 106 * (b - 1) + arr.getD idx 0
    let q := (418079 * (2 * n + 1) * l2 + 117504694 - 127870026 * n) / 88632748
    (natFact n) ^ 212 ≤ 2 ^ (212 * q + 38 * n + 424) := by
  have hpos : 0 < n := by omega
  obtain ⟨_, _, _, _, hidx_lt⟩ := log2Fact_idx_formula n hpos hlt
  let idx := ((n <<< (32 - countBits n)) % (1 <<< 32)) >>> 26 &&& 31
  have htbl := harr ⟨idx, hidx_lt⟩
  obtain ⟨_, hl2_hi⟩ := l2_106_pow_bounds n (arr.getD idx 0) hpos hlt htbl.1 htbl.2.2
  let l2 := 106 * (countBits n - 1) + arr.getD idx 0
  let q := (418079 * (2 * n + 1) * l2 + 117504694 - 127870026 * n) / 88632748
  change (natFact n) ^ 212 ≤ 2 ^ (212 * q + 38 * n + 424)
  have hl2_ge : 163 ≤ l2 := by
    have h3n : 2 ^ 168 < 2 ^ (l2 + 6) :=
      Nat.lt_trans pow2_168_lt_pow3_106 (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left h3 106) hl2_hi)
    rcases Nat.lt_or_ge 168 (l2 + 6) with h | h
    · omega
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
  have hsub_ge : 127870026 * n ≤ 418079 * (2 * n + 1) * l2 := by
    have h1 : 127870026 * n ≤ 418079 * (2 * n) * 163 := by omega
    have h2 : 418079 * (2 * n) * 163 ≤ 418079 * (2 * n + 1) * l2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 418079 (by omega)) hl2_ge
    exact Nat.le_trans h1 h2
  have hq_ge : 2 * n * l2 ≤ 212 * q + 306 * n := by
    have hdiv := Nat.div_add_mod (418079 * (2 * n + 1) * l2 + 117504694 - 127870026 * n) 88632748
    have hmod := Nat.mod_lt (418079 * (2 * n + 1) * l2 + 117504694 - 127870026 * n) (by decide : 0 < 88632748)
    have h88 : 88632748 * q = 418079 * (212 * q) := by
      rw [← Nat.mul_assoc]
    have h418 : 418079 * (2 * n * l2) ≤ 418079 * (2 * n + 1) * l2 := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right l2 (Nat.mul_le_mul_left 418079 (by omega))
    have h306 : 127870026 * n ≤ 418079 * (306 * n) := by omega
    have h117 : 88632748 ≤ 117504694 := by decide
    have hstep1 : 418079 * (2 * n * l2) + 88632748 ≤
        (418079 * (2 * n + 1) * l2 + 117504694 - 127870026 * n) + 127870026 * n := by
      have hsub_add : 418079 * (2 * n + 1) * l2 + 117504694 - 127870026 * n + 127870026 * n =
          418079 * (2 * n + 1) * l2 + 117504694 := Nat.sub_add_cancel (Nat.le_trans hsub_ge (Nat.le_add_right _ _))
      rw [hsub_add]
      exact Nat.add_le_add h418 h117
    have hstep2 : (418079 * (2 * n + 1) * l2 + 117504694 - 127870026 * n) + 127870026 * n ≤
        88632748 * q + 88632748 + 418079 * (306 * n) := by
      have hdm : 418079 * (2 * n + 1) * l2 + 117504694 - 127870026 * n ≤ 88632748 * q + 88632748 := by
        change _ ≤ 88632748 * ((418079 * (2 * n + 1) * l2 + 117504694 - 127870026 * n) / 88632748) + 88632748
        omega
      exact Nat.add_le_add hdm h306
    have htot : 418079 * (2 * n * l2) ≤ 418079 * (212 * q + 306 * n) := by
      rw [Nat.mul_add 418079, ← h88]
      have hcomb := Nat.le_trans hstep1 hstep2
      have hre : 88632748 * q + 88632748 + 418079 * (306 * n) =
          (88632748 * q + 418079 * (306 * n)) + 88632748 := by ac_rfl
      rw [hre] at hcomb
      exact Nat.le_of_add_le_add_right hcomb
    exact Nat.le_of_mul_le_mul_left htot (by decide)
  have hfac_hi : 5 ^ (212 * n) * (natFact n) ^ 212 ≤ 2 ^ (2 * 212) * 2 ^ (212 * n) * (n ^ n) ^ 212 := by
    have h := Nat.pow_le_pow_left (natFact_pow_upper n hpos) 212
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul 5, ← Nat.pow_mul 2,
      Nat.mul_comm n 212] at h
    have h4 : 4 ^ 212 = 2 ^ (2 * 212) := by
      rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
    rw [h4] at h
    exact h
  have h5 : 2 ^ (492 * n) ≤ 5 ^ (212 * n) := by
    have h1 : 2 ^ (246 * 2) ≤ 5 ^ 212 := by
      have hp := pow2_le_pow5
      rw [← Nat.pow_mul] at hp
      exact hp
    have h2 := Nat.pow_le_pow_left h1 n
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h2
    exact h2
  have hnn : (n ^ n) ^ 212 ≤ 2 ^ (2 * n * l2 + 12 * n) := by
    calc (n ^ n) ^ 212
        = (n ^ 106) ^ (2 * n) := by
            rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; omega
      _ ≤ (2 ^ (l2 + 6)) ^ (2 * n) := Nat.pow_le_pow_left (Nat.le_of_lt hl2_hi) _
      _ = 2 ^ (2 * n * l2 + 12 * n) := by
            rw [← Nat.pow_mul]; congr 1; rw [Nat.add_mul, Nat.mul_comm l2 (2 * n)]; omega
  have hbig : 2 ^ (492 * n) * (natFact n) ^ 212 ≤
      2 ^ (492 * n) * 2 ^ (212 * q + 38 * n + 424) := by
    calc 2 ^ (492 * n) * (natFact n) ^ 212
        ≤ 5 ^ (212 * n) * (natFact n) ^ 212 := Nat.mul_le_mul_right _ h5
      _ ≤ 2 ^ (2 * 212) * 2 ^ (212 * n) * (n ^ n) ^ 212 := hfac_hi
      _ ≤ 2 ^ (2 * 212) * 2 ^ (212 * n) * 2 ^ (2 * n * l2 + 12 * n) :=
            Nat.mul_le_mul_left _ hnn
      _ = 2 ^ (2 * 212 + 212 * n + (2 * n * l2 + 12 * n)) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ (492 * n + (212 * q + 38 * n + 424)) :=
            Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 ^ (492 * n) * 2 ^ (212 * q + 38 * n + 424) := Nat.pow_add _ _ _
  exact Nat.le_of_mul_le_mul_left hbig (Nat.two_pow_pos _)

theorem log2Factorial_lower_vs_factorial_pow (n : Nat) (hlt : n < 2 ^ 32) :
    (natFact n) ^ 212 ≤ 2 ^ (212 * log2Factorial n + 38 * n + 424) := by
  by_cases hn3 : n < 3
  · have hc : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hc with rfl | rfl | rfl
    · have hf0 : natFact 0 = 1 := rfl
      rw [log2Factorial_zero, hf0, Nat.one_pow]
      exact Nat.one_le_two_pow
    · have hf1 : natFact 1 = 1 := rfl
      rw [log2Factorial_one, hf1, Nat.one_pow]
      exact Nat.one_le_two_pow
    · have h2 : log2Factorial 2 = 1 := rfl
      have hf2 : natFact 2 = 2 := rfl
      rw [h2, hf2]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  · have hpos : 0 < n := by omega
    obtain ⟨hb1, _, _⟩ := countBits_bounds n hpos hlt
    unfold log2Factorial
    have hsh : (1 <<< 32 : Nat) = 2 ^ 32 := by decide
    have hm : n % (1 <<< 32) = n := Nat.mod_eq_of_lt (by rw [hsh]; exact hlt)
    have hne : (countBits n == 0) = false := by simp; omega
    have hnot3 : ¬(n < 3) := by omega
    simp only [hm, hne, hnot3, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    refine log2Fact_lower_pow_core n (by omega) hlt _ ?_
    decide

theorem log2Factorial_lower_vs_factorial (n : Nat) (hlt : n < 2 ^ 32) :
    (natFact n).log2 ≤ log2Factorial n + n / 5 + 2 := by
  have hpow := log2Factorial_lower_vs_factorial_pow n hlt
  have hlog : 2 ^ (natFact n).log2 ≤ natFact n :=
    Nat.log2_self_le (Nat.ne_of_gt (natFact_pos n))
  have h2 : 2 ^ (212 * (natFact n).log2) ≤ 2 ^ (212 * log2Factorial n + 38 * n + 424) := by
    calc 2 ^ (212 * (natFact n).log2)
        = (2 ^ (natFact n).log2) ^ 212 := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ ≤ (natFact n) ^ 212 := Nat.pow_le_pow_left hlog 212
      _ ≤ 2 ^ (212 * log2Factorial n + 38 * n + 424) := hpow
  have hexp : 212 * (natFact n).log2 ≤ 212 * log2Factorial n + 38 * n + 424 := by
    rcases Nat.lt_or_ge (212 * log2Factorial n + 38 * n + 424) (212 * (natFact n).log2) with h | h
    · have := Nat.pow_lt_pow_right (by decide : 1 < 2) h
      omega
    · exact h
  omega

theorem log2Factorial_le_log2_factorial_small :
    ∀ n : Fin 65, log2Factorial n.val ≤ (natFact n.val).log2 := by
  decide

theorem computeCapacity_achieves_fpbits (bits maxElements fpbits : Nat)
    (hb : 0 < bits) (hle : maxElements ≤ 0xffffffff) :
    fpbits ≤ baseFPBits bits maxElements + bits * (computeCapacity bits maxElements fpbits - maxElements) := by
  unfold computeCapacity
  have hne : (bits == 0) = false := by simp; omega
  have hnotgt : ¬(maxElements > 0xffffffff) := by omega
  simp only [hne, hnotgt, Bool.false_eq_true, ↓reduceIte]
  by_cases hbase : baseFPBits bits maxElements ≥ fpbits
  · simp only [hbase, ↓reduceIte]; omega
  · simp only [hbase, ↓reduceIte]
    rw [Nat.add_sub_cancel_left]
    have hdm := Nat.div_add_mod (fpbits - baseFPBits bits maxElements + bits - 1) bits
    have hml := Nat.mod_lt (fpbits - baseFPBits bits maxElements + bits - 1) hb
    omega

theorem computeCapacity_minimal (bits maxElements fpbits : Nat)
    (hb : 0 < bits) (hle : maxElements ≤ 0xffffffff)
    (hgt : maxElements < computeCapacity bits maxElements fpbits) :
    baseFPBits bits maxElements + bits * (computeCapacity bits maxElements fpbits - 1 - maxElements) < fpbits := by
  unfold computeCapacity at hgt ⊢
  have hne : (bits == 0) = false := by simp; omega
  have hnotgt : ¬(maxElements > 0xffffffff) := by omega
  simp only [hne, hnotgt, Bool.false_eq_true, ↓reduceIte] at hgt ⊢
  by_cases hbase : baseFPBits bits maxElements ≥ fpbits
  · simp only [hbase, ↓reduceIte] at hgt; omega
  · simp only [hbase, ↓reduceIte] at hgt ⊢
    have hq_pos : 0 < (fpbits - baseFPBits bits maxElements + bits - 1) / bits :=
      Nat.div_pos (by omega) hb
    have hsub : maxElements + (fpbits - baseFPBits bits maxElements + bits - 1) / bits - 1 - maxElements =
        (fpbits - baseFPBits bits maxElements + bits - 1) / bits - 1 := by omega
    rw [hsub]
    have hdm := Nat.mul_div_le (fpbits - baseFPBits bits maxElements + bits - 1) bits
    have hmul : bits * ((fpbits - baseFPBits bits maxElements + bits - 1) / bits - 1) + bits =
        bits * ((fpbits - baseFPBits bits maxElements + bits - 1) / bits) := by
      rw [← Nat.mul_add_one, show (fpbits - baseFPBits bits maxElements + bits - 1) / bits - 1 + 1 =
        (fpbits - baseFPBits bits maxElements + bits - 1) / bits by omega]
    omega

theorem computeCapacity_step_le (bits maxElements fpbits : Nat)
    (hb : 0 < bits) (hle : maxElements + 1 ≤ 0xffffffff) :
    computeCapacity bits (maxElements + 1) fpbits ≤ computeCapacity bits maxElements fpbits + 1 := by
  have hbm : baseFPBits bits maxElements ≤ baseFPBits bits (maxElements + 1) :=
    baseFPBits_mono bits maxElements (maxElements + 1) (by omega) (fun _ => by omega)
  unfold computeCapacity
  have hne : (bits == 0) = false := by simp; omega
  have hnot1 : ¬(maxElements > 0xffffffff) := by omega
  have hnot2 : ¬(maxElements + 1 > 0xffffffff) := by omega
  simp only [hne, hnot1, hnot2, Bool.false_eq_true, ↓reduceIte]
  by_cases hb1 : baseFPBits bits (maxElements + 1) ≥ fpbits <;>
    by_cases hb0 : baseFPBits bits maxElements ≥ fpbits
  · simp only [hb1, hb0, ↓reduceIte]; omega
  · simp only [hb1, hb0, ↓reduceIte]
    have hq0 := Nat.zero_le ((fpbits - baseFPBits bits maxElements + bits - 1) / bits)
    omega
  · omega
  · simp only [hb1, hb0, ↓reduceIte]
    have hdiv : (fpbits - baseFPBits bits (maxElements + 1) + bits - 1) / bits ≤
        (fpbits - baseFPBits bits maxElements + bits - 1) / bits :=
      Nat.div_le_div_right (by omega)
    omega

theorem computeCapacity_le_add_diff (bits m1 m2 fpbits : Nat)
    (hb : 0 < bits) (hle : m1 ≤ m2) (hhi : m2 ≤ 0xffffffff) :
    computeCapacity bits m2 fpbits ≤ computeCapacity bits m1 fpbits + (m2 - m1) := by
  obtain ⟨d, rfl⟩ : ∃ d, m2 = m1 + d := ⟨m2 - m1, by omega⟩
  induction d with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := computeCapacity_step_le bits (m1 + k) fpbits hb (by omega)
    rw [← Nat.add_assoc]
    omega

private theorem computeMaxElementsLoop_maximal (bits capacity fpbits : Nat) (maxElements : Nat)
    (hb : 0 < bits) (hhi : maxElements ≤ 0xffffffff) :
    ∀ m', computeMaxElementsLoop bits capacity fpbits maxElements < m' →
      m' ≤ maxElements → capacity < computeCapacity bits m' fpbits := by
  unfold computeMaxElementsLoop
  dsimp only
  split
  · intro m' h1 h2; omega
  · rename_i hgt
    split
    · rename_i hlt_adj
      intro m' _ hm'
      have hdiff := computeCapacity_le_add_diff bits m' maxElements fpbits hb hm' hhi
      omega
    · rename_i hge_adj
      intro m' hm_gt hm_le
      by_cases hnext : m' ≤ maxElements - (computeCapacity bits maxElements fpbits - capacity)
      · exact computeMaxElementsLoop_maximal bits capacity fpbits
          (maxElements - (computeCapacity bits maxElements fpbits - capacity)) hb (by omega) m' hm_gt hnext
      · have hdiff := computeCapacity_le_add_diff bits m' maxElements fpbits hb hm_le hhi
        omega
termination_by maxElements
decreasing_by omega

theorem computeMaxElements_maximal (bits capacity fpbits : Nat)
    (hb : 0 < bits) (hhi : capacity ≤ 0xffffffff) :
    ∀ m', computeMaxElements bits capacity fpbits < m' →
      m' ≤ capacity → capacity < computeCapacity bits m' fpbits := by
  unfold computeMaxElements
  have hne : (bits == 0) = false := by simp; omega
  have hnotgt : ¬(capacity > 0xffffffff) := by omega
  simp only [hne, hnotgt, Bool.false_eq_true, ↓reduceIte]
  exact computeMaxElementsLoop_maximal bits capacity fpbits capacity hb hhi

theorem computeMaxElements_succ_gt (bits capacity fpbits : Nat)
    (hb : 0 < bits) (hhi : capacity ≤ 0xffffffff)
    (hnext : computeMaxElements bits capacity fpbits + 1 ≤ capacity) :
    capacity < computeCapacity bits (computeMaxElements bits capacity fpbits + 1) fpbits :=
  computeMaxElements_maximal bits capacity fpbits hb hhi
    (computeMaxElements bits capacity fpbits + 1) (by omega) hnext

end Minisketch
