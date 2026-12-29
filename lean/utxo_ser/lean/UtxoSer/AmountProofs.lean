import UtxoSer.Types
import UtxoSer.Amount
import UtxoSer.Undo
import ConsensusSer

namespace UtxoSer

/-!
# Exact Amount Compression Bijection, Overflow Safety, and Wire VarInt Bounds

Formal verification of Bitcoin Core's `CompressAmount` / `DecompressAmount`
(`src/compressor.cpp:140-192`) and `AmountCompression` (`src/compressor.h:98-110`):

1. **Exact two-sided bijection on all `Nat`:**
   `decompressAmount (compressAmount n) = n` and
   `compressAmount (decompressAmount x) = x`.
2. **Zero `uint64_t` overflow on `[0, MAX_MONEY]` (and sharper `compressAmount n ≤ 9 * n`):**
   Every valid Bitcoin amount satisfies `compressAmount n ≤ 9 * MAX_MONEY < 10 * MAX_MONEY < 2^64`,
   so `compressAmountU64` and `decompressAmountU64` are exact with zero wrapping.
3. **Wire VarInt roundtrip, prefix-freeness, and byte-size ceilings:**
   `serializeCompressedAmount` / `unserializeCompressedAmount` round-trip losslessly for all
   `0 ≤ val ≤ MAX_MONEY`, every `UInt64` compressed amount fits in at most 10 VarInt bytes,
   every valid Bitcoin amount fits in at most 8 VarInt bytes, and common round BTC amounts
   such as `1 BTC` (`9`) and `50 BTC` (`50`) occupy a single wire byte.
-/

/-! ### 1. Structural helper lemmas for `stripTrailingZeros` -/

theorem stripTrailingZeros_of_mod_ne_zero (fuel n e : Nat) (h : n % 10 ≠ 0) :
    stripTrailingZeros fuel n e = (n, e) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    have hbeq : (n % 10 == 0) = false := by simp [h]
    simp [stripTrailingZeros, hbeq]

theorem stripTrailingZeros_mul_pow10 (fuel n e k : Nat) (hk : k ≤ fuel) :
    stripTrailingZeros fuel (n * 10 ^ k) e = stripTrailingZeros (fuel - k) n (e + k) := by
  induction k generalizing fuel n e with
  | zero =>
    simp
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hk' : k ≤ fuel := by omega
      have hmul : n * 10 ^ (k + 1) = (n * 10 ^ k) * 10 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc]
      have hmod : (n * 10 ^ (k + 1)) % 10 = 0 := by
        rw [hmul, Nat.mul_mod_left]
      have hdiv : (n * 10 ^ (k + 1)) / 10 = n * 10 ^ k := by
        rw [hmul, Nat.mul_div_cancel _ (by decide : 0 < 10)]
      have hbeq : (n * 10 ^ (k + 1) % 10 == 0) = true := by simp [hmod]
      simp only [stripTrailingZeros, hbeq, ↓reduceIte, hdiv]
      rw [ih fuel n (e + 1) hk']
      have hsub : fuel + 1 - (k + 1) = fuel - k := by omega
      have hadd : e + 1 + k = e + (k + 1) := by omega
      rw [hsub, hadd]

theorem stripTrailingZeros_pos (fuel n e : Nat) (hn : 0 < n) :
    0 < (stripTrailingZeros fuel n e).1 := by
  have hrec := stripTrailingZeros_reconstruct fuel n e
  cases hst : stripTrailingZeros fuel n e with
  | mk m e' =>
    rw [hst] at hrec
    dsimp only at hrec ⊢
    cases m with
    | zero =>
      rw [Nat.zero_mul] at hrec
      have hpow : 0 < 10 ^ e := Nat.pow_pos (by decide : 0 < 10)
      have hprod : 0 < n * 10 ^ e := Nat.mul_pos hn hpow
      omega
    | succ m' =>
      exact Nat.succ_pos m'

theorem stripTrailingZeros_fst_le (fuel n e : Nat) :
    (stripTrailingZeros fuel n e).1 ≤ n := by
  induction fuel generalizing n e with
  | zero => simp [stripTrailingZeros]
  | succ fuel ih =>
    simp only [stripTrailingZeros]
    split
    · have hrec := ih (n / 10) (e + 1)
      have hdiv : n / 10 ≤ n := Nat.div_le_self n 10
      exact Nat.le_trans hrec hdiv
    · exact Nat.le_refl n

/-! ### 2. Exact two-sided bijection on all `Nat` -/

theorem compressAmount_zero : compressAmount 0 = 0 := rfl

theorem decompressAmount_zero : decompressAmount 0 = 0 := rfl

/-- Exact left-inverse property of `DecompressAmount` on all `n : Nat`. -/
theorem decompressAmount_compressAmount (n : Nat) :
    decompressAmount (compressAmount n) = n := by
  by_cases hn : n = 0
  · subst hn; rfl
  · have hpos : 0 < n := by omega
    have hbeq : (n == 0) = false := by simp [hn]
    have hrec := stripTrailingZeros_reconstruct 9 n 0
    have hbnd := stripTrailingZeros_bound 9 n 0
    have hmpos := stripTrailingZeros_pos 9 n 0 hpos
    unfold compressAmount
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    cases hst : stripTrailingZeros 9 n 0 with
    | mk m e =>
      rw [hst] at hrec hbnd hmpos
      dsimp only at hrec hbnd hmpos ⊢
      have hrecm : m * 10 ^ e = n := by simpa using hrec
      rcases hbnd with ⟨_, he9, hmod⟩
      by_cases he : e < 9
      · simp only [he, ↓reduceIte]
        have hm10 : m % 10 ≠ 0 := hmod he
        have hd1 : 1 ≤ m % 10 := by omega
        have hd9 : m % 10 ≤ 9 := by omega
        have hnzb : ((1 + (m / 10 * 9 + m % 10 - 1) * 10 + e) == 0) = false := by simp
        unfold decompressAmount
        simp only [hnzb, Bool.false_eq_true, ↓reduceIte]
        have hsub : 1 + (m / 10 * 9 + m % 10 - 1) * 10 + e - 1 =
            (m / 10 * 9 + m % 10 - 1) * 10 + e := by omega
        have hmod10 : ((m / 10 * 9 + m % 10 - 1) * 10 + e) % 10 = e := by omega
        have hdiv10 : ((m / 10 * 9 + m % 10 - 1) * 10 + e) / 10 = m / 10 * 9 + m % 10 - 1 := by
          omega
        have hmod9 : (m / 10 * 9 + m % 10 - 1) % 9 + 1 = m % 10 := by omega
        have hdiv9 : (m / 10 * 9 + m % 10 - 1) / 9 = m / 10 := by omega
        have hrecomb : m / 10 * 10 + m % 10 = m := by omega
        simp only [hsub, hmod10, hdiv10, he, ↓reduceIte, hmod9, hdiv9, hrecomb, hrecm]
      · have heq9 : e = 9 := by omega
        simp only [he, ↓reduceIte]
        have hnzb : ((1 + (m - 1) * 10 + 9) == 0) = false := by simp
        unfold decompressAmount
        simp only [hnzb, Bool.false_eq_true, ↓reduceIte]
        have hsub : 1 + (m - 1) * 10 + 9 - 1 = (m - 1) * 10 + 9 := by omega
        have hmod10 : ((m - 1) * 10 + 9) % 10 = 9 := by omega
        have hdiv10 : ((m - 1) * 10 + 9) / 10 = m - 1 := by omega
        have hlt9 : ¬ (9 < 9) := by omega
        have hm1 : m - 1 + 1 = m := by omega
        simp only [hsub, hmod10, hdiv10, hlt9, ↓reduceIte, hm1]
        rw [← heq9, hrecm]

/-- Exact right-inverse property: `CompressAmount` and `DecompressAmount` form a full bijection on `Nat`. -/
theorem compressAmount_decompressAmount (x : Nat) :
    compressAmount (decompressAmount x) = x := by
  by_cases hx : x = 0
  · subst hx; rfl
  · have hxb : (x == 0) = false := by simp [hx]
    unfold decompressAmount
    simp only [hxb, Bool.false_eq_true, ↓reduceIte]
    let x' := x - 1
    let e := x' % 10
    let x'' := x' / 10
    have he9 : e ≤ 9 := by omega
    change compressAmount
      ((if e < 9 then x'' / 9 * 10 + (x'' % 9 + 1) else x'' + 1) * 10 ^ e) = x
    by_cases he : e < 9
    · simp only [he, ↓reduceIte]
      let d := x'' % 9 + 1
      let q := x'' / 9
      let m := q * 10 + d
      have hm_mod : m % 10 = d := by omega
      have hm_div : m / 10 = q := by omega
      have hm_nz : m % 10 ≠ 0 := by omega
      have hm_pos : 0 < m := by omega
      have hpow_pos : 0 < 10 ^ e := Nat.pow_pos (by decide : 0 < 10)
      have hval_pos : 0 < m * 10 ^ e := Nat.mul_pos hm_pos hpow_pos
      have hval_nz : (m * 10 ^ e == 0) = false := by
        have : m * 10 ^ e ≠ 0 := by omega
        simp [this]
      change compressAmount (m * 10 ^ e) = x
      unfold compressAmount
      simp only [hval_nz, Bool.false_eq_true, ↓reduceIte]
      have hstrip : stripTrailingZeros 9 (m * 10 ^ e) 0 = (m, e) := by
        rw [stripTrailingZeros_mul_pow10 9 m 0 e he9]
        simpa using stripTrailingZeros_of_mod_ne_zero (9 - e) m e hm_nz
      rw [hstrip]
      simp only [he, ↓reduceIte, hm_mod, hm_div]
      omega
    · have heq9 : e = 9 := by omega
      simp only [he, ↓reduceIte]
      let m := x'' + 1
      have hm_pos : 0 < m := by omega
      have hpow_pos : 0 < 10 ^ e := Nat.pow_pos (by decide : 0 < 10)
      have hval_pos : 0 < m * 10 ^ e := Nat.mul_pos hm_pos hpow_pos
      have hval_nz : (m * 10 ^ e == 0) = false := by
        have : m * 10 ^ e ≠ 0 := by omega
        simp [this]
      change compressAmount (m * 10 ^ e) = x
      unfold compressAmount
      simp only [hval_nz, Bool.false_eq_true, ↓reduceIte]
      have hstrip : stripTrailingZeros 9 (m * 10 ^ e) 0 = (m, 9) := by
        rw [heq9, stripTrailingZeros_mul_pow10 9 m 0 9 (Nat.le_refl 9)]
        simp [stripTrailingZeros]
      rw [hstrip]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      omega

theorem compressAmount_injective {n₁ n₂ : Nat} (h : compressAmount n₁ = compressAmount n₂) :
    n₁ = n₂ := by
  have h' := congrArg decompressAmount h
  simpa [decompressAmount_compressAmount] using h'

theorem compressAmount_surjective : Function.Surjective compressAmount :=
  fun x => ⟨decompressAmount x, compressAmount_decompressAmount x⟩

theorem compressAmount_bijective :
    Function.Injective compressAmount ∧ Function.Surjective compressAmount :=
  ⟨fun _ _ h => compressAmount_injective h, compressAmount_surjective⟩

theorem decompressAmount_injective {x₁ x₂ : Nat} (h : decompressAmount x₁ = decompressAmount x₂) :
    x₁ = x₂ := by
  have h' := congrArg compressAmount h
  simpa [compressAmount_decompressAmount] using h'

theorem decompressAmount_surjective : Function.Surjective decompressAmount :=
  fun n => ⟨compressAmount n, decompressAmount_compressAmount n⟩

theorem decompressAmount_bijective :
    Function.Injective decompressAmount ∧ Function.Surjective decompressAmount :=
  ⟨fun _ _ h => decompressAmount_injective h, decompressAmount_surjective⟩

theorem compressAmount_eq_zero_iff (n : Nat) : compressAmount n = 0 ↔ n = 0 := by
  constructor
  · intro h
    exact compressAmount_injective (h.trans compressAmount_zero.symm)
  · intro h
    subst h; exact compressAmount_zero

theorem decompressAmount_eq_zero_iff (x : Nat) : decompressAmount x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact decompressAmount_injective (h.trans decompressAmount_zero.symm)
  · intro h
    subst h; exact decompressAmount_zero

theorem compressAmount_pos_iff (n : Nat) : 0 < compressAmount n ↔ 0 < n := by
  have h := compressAmount_eq_zero_iff n
  omega

theorem decompressAmount_pos_iff (x : Nat) : 0 < decompressAmount x ↔ 0 < x := by
  have h := decompressAmount_eq_zero_iff x
  omega

/-! ### 3. Zero `uint64_t` overflow bounds & `UInt64` exactness -/

/-- Sharp linear ceiling: for ALL `n : Nat`, `compressAmount n ≤ 9 * n`. -/
theorem compressAmount_le_nine_mul (n : Nat) : compressAmount n ≤ 9 * n := by
  by_cases hn : n = 0
  · subst hn; simp [compressAmount_zero]
  · have hpos : 0 < n := by omega
    have hbeq : (n == 0) = false := by simp [hn]
    have hrec := stripTrailingZeros_reconstruct 9 n 0
    have hbnd := stripTrailingZeros_bound 9 n 0
    have hmpos := stripTrailingZeros_pos 9 n 0 hpos
    unfold compressAmount
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    cases hst : stripTrailingZeros 9 n 0 with
    | mk m e =>
      rw [hst] at hrec hbnd hmpos
      dsimp only at hrec hbnd hmpos ⊢
      have hrecm : m * 10 ^ e = n := by simpa using hrec
      rcases hbnd with ⟨_, he9, hmod⟩
      by_cases he : e < 9
      · simp only [he, ↓reduceIte]
        have hm10 : m % 10 ≠ 0 := hmod he
        by_cases he0 : e = 0
        · subst he0
          have hmn : m = n := by simpa using hrecm
          omega
        · have hge1 : 1 ≤ e := by omega
          have hpow10 : 10 ≤ 10 ^ e := by
            calc
              10 = 10 ^ 1 := by decide
              _ ≤ 10 ^ e := Nat.pow_le_pow_right (by decide : 0 < 10) hge1
          have hmul10 : m * 10 ≤ n := by
            rw [← hrecm]
            exact Nat.mul_le_mul_left m hpow10
          omega
      · simp only [he, ↓reduceIte]
        have heq9 : e = 9 := by omega
        rw [heq9] at hrecm
        have hpow10 : 10 ≤ 10 ^ 9 := by decide
        have hmul10 : m * 10 ≤ n := by
          rw [← hrecm]
          exact Nat.mul_le_mul_left m hpow10
        omega

/-- Linear ceiling `compressAmount n ≤ 10 * n` for ALL `n : Nat`. -/
theorem compressAmount_le_ten_mul (n : Nat) : compressAmount n ≤ 10 * n :=
  Nat.le_trans (compressAmount_le_nine_mul n) (by omega)

theorem compressAmount_le_nine_max_money (n : Nat) (h : n ≤ MAX_MONEY) :
    compressAmount n ≤ 9 * MAX_MONEY :=
  Nat.le_trans (compressAmount_le_nine_mul n) (by omega)

theorem compressAmount_le_ten_max_money (n : Nat) (h : n ≤ MAX_MONEY) :
    compressAmount n ≤ 10 * MAX_MONEY :=
  Nat.le_trans (compressAmount_le_ten_mul n) (by omega)

theorem compressAmount_lt_u64_of_le_max_money (n : Nat) (h : n ≤ MAX_MONEY) :
    compressAmount n < 2 ^ 64 := by
  have h9 := compressAmount_le_nine_max_money n h
  unfold MAX_MONEY COIN at h9
  omega

theorem compressAmount_le_of_le_max_money (n : Nat) (h : n ≤ MAX_MONEY) :
    compressAmount n ≤ 2 ^ 64 - 1 := by
  have hlt := compressAmount_lt_u64_of_le_max_money n h
  omega

/-- General `uint64_t` non-overflow theorem: whenever `9 * n < 2 ^ 64`, `compressAmountU64`
    matches `compressAmount` without wrapping. -/
theorem compressAmountU64_eq_of_lt (n : Nat) (h : 9 * n < 2 ^ 64) :
    (compressAmountU64 (UInt64.ofNat n)).toNat = compressAmount n := by
  unfold compressAmountU64
  have hn : n < 2 ^ 64 := by omega
  have hto : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
  have hlt : compressAmount n < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (compressAmount_le_nine_mul n) h
  rw [hto, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]

/-- Zero `uint64_t` overflow for ALL `0 ≤ n ≤ MAX_MONEY`. -/
theorem compressAmountU64_eq (n : Nat) (h : n ≤ MAX_MONEY) :
    (compressAmountU64 (UInt64.ofNat n)).toNat = compressAmount n := by
  apply compressAmountU64_eq_of_lt
  unfold MAX_MONEY COIN at h
  omega

/-- Exact `UInt64` roundtrip for ALL `0 ≤ n ≤ MAX_MONEY`. -/
theorem decompressAmountU64_compressAmountU64 (n : Nat) (h : n ≤ MAX_MONEY) :
    decompressAmountU64 (compressAmountU64 (UInt64.ofNat n)) = UInt64.ofNat n := by
  unfold decompressAmountU64
  rw [compressAmountU64_eq n h, decompressAmount_compressAmount]

/-- Exact `UInt64` roundtrip stated directly on `n : UInt64` with `n.toNat ≤ MAX_MONEY`. -/
theorem decompressAmountU64_compressAmountU64_u64 (n : UInt64) (h : n.toNat ≤ MAX_MONEY) :
    decompressAmountU64 (compressAmountU64 n) = n := by
  have h1 := decompressAmountU64_compressAmountU64 n.toNat h
  simpa [UInt64.ofNat_toNat] using h1

/-- `compressAmountU64` is injective on all valid Bitcoin amounts `[0, MAX_MONEY]`. -/
theorem compressAmountU64_injective_of_le_max_money {n₁ n₂ : UInt64}
    (h₁ : n₁.toNat ≤ MAX_MONEY) (h₂ : n₂.toNat ≤ MAX_MONEY)
    (heq : compressAmountU64 n₁ = compressAmountU64 n₂) : n₁ = n₂ := by
  have h := congrArg decompressAmountU64 heq
  rw [decompressAmountU64_compressAmountU64_u64 n₁ h₁,
      decompressAmountU64_compressAmountU64_u64 n₂ h₂] at h
  exact h

private theorem int64_ofInt_toUInt64_toNat (val : Int) (h0 : 0 ≤ val) (hmax : val < 2 ^ 63) :
    (Int64.ofInt val).toUInt64.toNat = val.toNat := by
  have hbv : (Int64.ofInt val).toUInt64.toNat = (BitVec.ofInt 64 val).toNat := rfl
  rw [hbv, BitVec.toNat_ofInt]
  have h1 : val % ((2 ^ 64 : Nat) : Int) = val := Int.emod_eq_of_lt h0 (by omega)
  rw [h1]

private theorem uint64_ofNat_toInt64_toInt (n : Nat) (h : n < 2 ^ 63) :
    (UInt64.ofNat n).toInt64.toInt = (n : Int) := by
  have hbv : (UInt64.ofNat n).toInt64.toInt = (BitVec.ofNat 64 n).toInt := rfl
  rw [hbv, BitVec.toInt_eq_toNat_cond]
  have hmod : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  simp only [BitVec.toNat_ofNat, hmod]
  split <;> omega

/-- Exact signed `CAmount` (`Int`) roundtrip through `compressAmountU64` / `decompressAmountU64`
    for all `0 ≤ val ≤ MAX_MONEY`. -/
theorem decompressAmountU64_compressAmountU64_int (val : Int)
    (h0 : 0 ≤ val) (hmax : val ≤ (MAX_MONEY : Int)) :
    (decompressAmountU64 (compressAmountU64 (Int64.ofInt val).toUInt64)).toInt64.toInt = val := by
  have hlt63 : val < 2 ^ 63 := by
    unfold MAX_MONEY COIN at hmax
    omega
  have htoNat : (Int64.ofInt val).toUInt64.toNat = val.toNat :=
    int64_ofInt_toUInt64_toNat val h0 hlt63
  have hval_le : val.toNat ≤ MAX_MONEY := by omega
  have hu64 : (Int64.ofInt val).toUInt64 = UInt64.ofNat val.toNat := by
    apply UInt64.toNat_inj.mp
    rw [htoNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold MAX_MONEY COIN at hval_le; omega)]
  rw [hu64, decompressAmountU64_compressAmountU64 val.toNat hval_le]
  rw [uint64_ofNat_toInt64_toInt val.toNat (by unfold MAX_MONEY COIN at hval_le; omega)]
  omega

/-! ### 4. Wire VarInt roundtrip, prefix-freeness, and byte-size ceilings -/

/-- Full wire roundtrip for `AmountCompression::Ser` / `AmountCompression::Unser`
    on all valid Bitcoin amounts `0 ≤ val ≤ MAX_MONEY`. -/
theorem compressedAmount_wire_roundtrip (val : Int) (rest : List UInt8)
    (h0 : 0 ≤ val) (hmax : val ≤ (MAX_MONEY : Int)) :
    unserializeCompressedAmount (serializeCompressedAmount val ++ rest) = some (val, rest) := by
  unfold unserializeCompressedAmount serializeCompressedAmount
  rw [ConsensusSer.varIntDefault_roundtrip]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [decompressAmountU64_compressAmountU64_int val h0 hmax]

/-- Wire roundtrip stated for natural numbers `n ≤ MAX_MONEY`. -/
theorem compressedAmount_wire_roundtrip_nat (n : Nat) (rest : List UInt8) (h : n ≤ MAX_MONEY) :
    unserializeCompressedAmount (serializeCompressedAmount (n : Int) ++ rest) =
      some ((n : Int), rest) :=
  compressedAmount_wire_roundtrip (n : Int) rest (Int.natCast_nonneg n) (Int.ofNat_le.mpr h)

/-- Wire roundtrip directly from Bitcoin Core's `moneyRange` predicate. -/
theorem compressedAmount_wire_roundtrip_moneyRange (val : Int) (rest : List UInt8)
    (h : moneyRange val = true) :
    unserializeCompressedAmount (serializeCompressedAmount val ++ rest) = some (val, rest) := by
  unfold moneyRange at h
  have ⟨h0, hmax⟩ := of_decide_eq_true h
  exact compressedAmount_wire_roundtrip val rest h0 hmax

/-- Wire roundtrip at the `UInt64` + `ConsensusSer.writeVarIntDefault` / `readVarIntDefault` level. -/
theorem compressedAmount_varInt_roundtrip (n : Nat) (rest : List UInt8) (h : n ≤ MAX_MONEY) :
    (do
      let (v, r) ← ConsensusSer.readVarIntDefault
        (ConsensusSer.writeVarIntDefault (compressAmountU64 (UInt64.ofNat n)) ++ rest)
      some (decompressAmountU64 v, r)) = some (UInt64.ofNat n, rest) := by
  rw [ConsensusSer.varIntDefault_roundtrip]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [decompressAmountU64_compressAmountU64 n h]

/-- `serializeCompressedAmount` is prefix-free on `[0, MAX_MONEY]`. -/
theorem serializeCompressedAmount_prefix_free {v₁ v₂ : Int} {r₁ r₂ : List UInt8}
    (h₁₀ : 0 ≤ v₁) (h₁m : v₁ ≤ (MAX_MONEY : Int))
    (h₂₀ : 0 ≤ v₂) (h₂m : v₂ ≤ (MAX_MONEY : Int))
    (h : serializeCompressedAmount v₁ ++ r₁ = serializeCompressedAmount v₂ ++ r₂) :
    v₁ = v₂ ∧ r₁ = r₂ := by
  have h1 := compressedAmount_wire_roundtrip v₁ r₁ h₁₀ h₁m
  have h2 := compressedAmount_wire_roundtrip v₂ r₂ h₂₀ h₂m
  rw [h] at h1
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl⟩

/-- `serializeCompressedAmount` is injective on `[0, MAX_MONEY]`. -/
theorem serializeCompressedAmount_injective {v₁ v₂ : Int}
    (h₁₀ : 0 ≤ v₁) (h₁m : v₁ ≤ (MAX_MONEY : Int))
    (h₂₀ : 0 ≤ v₂) (h₂m : v₂ ≤ (MAX_MONEY : Int))
    (h : serializeCompressedAmount v₁ = serializeCompressedAmount v₂) :
    v₁ = v₂ :=
  (serializeCompressedAmount_prefix_free h₁₀ h₁m h₂₀ h₂m (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Canonical encoding uniqueness for `unserializeCompressedAmount` whenever the decoded
    VarInt decompresses without `int64_t` overflow (`decompressAmount v.toNat < 2 ^ 63`). -/
theorem unserializeCompressedAmount_canonical (bs : List UInt8) (val : Int) (rest : List UInt8)
    (v : UInt64)
    (hread : ConsensusSer.readVarIntDefault bs = some (v, rest))
    (hval : (decompressAmountU64 v).toInt64.toInt = val)
    (hnoovf : decompressAmount v.toNat < 2 ^ 63) :
    bs = serializeCompressedAmount val ++ rest := by
  have hcan := ConsensusSer.varIntDefault_canonical bs v rest hread
  have hval_eq : val = (decompressAmount v.toNat : Int) := by
    rw [← hval]
    unfold decompressAmountU64
    exact uint64_ofNat_toInt64_toInt (decompressAmount v.toNat) hnoovf
  have hser : serializeCompressedAmount val = ConsensusSer.writeVarIntDefault v := by
    unfold serializeCompressedAmount
    congr 1
    rw [hval_eq]
    have h0 : (0 : Int) ≤ (decompressAmount v.toNat : Int) := Int.natCast_nonneg _
    have hlt : (decompressAmount v.toNat : Int) < 2 ^ 63 := by omega
    have hu : (Int64.ofInt (decompressAmount v.toNat : Int)).toUInt64.toNat =
        decompressAmount v.toNat := by
      simpa using int64_ofInt_toUInt64_toNat (decompressAmount v.toNat : Int) h0 hlt
    unfold compressAmountU64
    rw [hu, compressAmount_decompressAmount, UInt64.ofNat_toNat]
  rw [hser]
  exact hcan

/-! ### 5. VarInt wire byte-size bounds -/

private theorem writeVarIntPrefix_length_le (k : Nat) (m : Nat) (hk : 1 ≤ k) (hm : m < 128 ^ k) :
    (ConsensusSer.writeVarIntPrefix m).length ≤ k := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    unfold ConsensusSer.writeVarIntPrefix
    by_cases hle : m ≤ 0x7f
    · simp only [hle, ↓reduceIte, List.length_singleton]
      omega
    · simp only [hle, ↓reduceIte, List.length_append, List.length_singleton]
      have hk1 : 1 ≤ k := by
        cases k with
        | zero =>
          simp at hm
          omega
        | succ _ => omega
      have hdiv : m / 128 - 1 < 128 ^ k := by
        have hpow : 128 ^ (k + 1) = 128 ^ k * 128 := Nat.pow_succ 128 k
        rw [hpow] at hm
        omega
      have hrec := ih (m / 128 - 1) hk1 hdiv
      omega

private theorem writeVarIntNat_length_le (k : Nat) (n : Nat) (hk : 1 ≤ k) (hn : n < 128 ^ k) :
    (ConsensusSer.writeVarIntNat n).length ≤ k := by
  unfold ConsensusSer.writeVarIntNat
  by_cases hle : n ≤ 0x7f
  · simp only [hle, ↓reduceIte, List.length_singleton]
    exact hk
  · simp only [hle, ↓reduceIte, List.length_append, List.length_singleton]
    have hk2 : 2 ≤ k := by
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          simp at hn
          omega
        | succ _ => omega
    have hdiv : n / 128 - 1 < 128 ^ (k - 1) := by
      have hpow : 128 ^ k = 128 ^ (k - 1) * 128 := by
        conv => lhs; rw [show k = (k - 1) + 1 by omega]
        exact Nat.pow_succ 128 (k - 1)
      rw [hpow] at hn
      omega
    have hrec := writeVarIntPrefix_length_le (k - 1) (n / 128 - 1) (by omega) hdiv
    omega

theorem writeVarIntDefault_length_le_10 (n : UInt64) :
    (ConsensusSer.writeVarIntDefault n).length ≤ 10 := by
  unfold ConsensusSer.writeVarIntDefault
  have hn : n.toNat < 128 ^ 10 := by
    have hlt := n.toNat_lt
    omega
  exact writeVarIntNat_length_le 10 n.toNat (by omega) hn

theorem writeVarIntDefault_length_pos (n : UInt64) :
    1 ≤ (ConsensusSer.writeVarIntDefault n).length := by
  have hne := ConsensusSer.varIntDefault_nonempty n
  cases h : ConsensusSer.writeVarIntDefault n with
  | nil => exact absurd h hne
  | cons _ _ => simp

/-- Every `UInt64` compressed amount encodes into at most 10 VarInt bytes on the wire. -/
theorem compressedAmount_varint_len_le_10 (n : UInt64) :
    (ConsensusSer.writeVarIntDefault (compressAmountU64 n)).length ≤ 10 :=
  writeVarIntDefault_length_le_10 (compressAmountU64 n)

/-- Every valid Bitcoin amount (`n ≤ MAX_MONEY`) encodes into at most 8 VarInt bytes on the wire
    (since `compressAmount n ≤ 9 * MAX_MONEY = 18_900_000_000_000_000 < 128 ^ 8`). -/
theorem compressedAmount_varint_len_le_8 (n : Nat) (h : n ≤ MAX_MONEY) :
    (ConsensusSer.writeVarIntDefault (compressAmountU64 (UInt64.ofNat n))).length ≤ 8 := by
  unfold ConsensusSer.writeVarIntDefault
  rw [compressAmountU64_eq n h]
  have hle := compressAmount_le_nine_max_money n h
  have hlt : compressAmount n < 128 ^ 8 := by
    unfold MAX_MONEY COIN at hle
    omega
  exact writeVarIntNat_length_le 8 (compressAmount n) (by omega) hlt

theorem compressedAmount_wire_len_le_10 (val : Int) :
    (serializeCompressedAmount val).length ≤ 10 :=
  writeVarIntDefault_length_le_10 _

theorem compressedAmount_wire_len_le_8 (val : Int) (h0 : 0 ≤ val) (hmax : val ≤ (MAX_MONEY : Int)) :
    (serializeCompressedAmount val).length ≤ 8 := by
  unfold serializeCompressedAmount
  have hlt63 : val < 2 ^ 63 := by unfold MAX_MONEY COIN at hmax; omega
  have htoNat : (Int64.ofInt val).toUInt64.toNat = val.toNat :=
    int64_ofInt_toUInt64_toNat val h0 hlt63
  have hval_le : val.toNat ≤ MAX_MONEY := by omega
  have hu64 : (Int64.ofInt val).toUInt64 = UInt64.ofNat val.toNat := by
    apply UInt64.toNat_inj.mp
    rw [htoNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold MAX_MONEY COIN at hval_le; omega)]
  rw [hu64]
  exact compressedAmount_varint_len_le_8 val.toNat hval_le

theorem compressedAmount_wire_len_pos (val : Int) :
    1 ≤ (serializeCompressedAmount val).length :=
  writeVarIntDefault_length_pos _

/-! ### 6. Exact compression formulas for whole BTC amounts & 1-byte wire encodings -/

/-- Exact wire byte representation for any natural number `n ≤ MAX_MONEY`. -/
theorem serializeCompressedAmount_nat (n : Nat) (h : n ≤ MAX_MONEY) :
    serializeCompressedAmount (n : Int) = ConsensusSer.writeVarIntNat (compressAmount n) := by
  unfold serializeCompressedAmount ConsensusSer.writeVarIntDefault
  have hlt63 : (n : Int) < 2 ^ 63 := by unfold MAX_MONEY COIN at h; omega
  have htoNat : (Int64.ofInt (n : Int)).toUInt64.toNat = n := by
    rw [int64_ofInt_toUInt64_toNat (n : Int) (Int.natCast_nonneg n) hlt63, Int.toNat_natCast]
  have hu64 : (Int64.ofInt (n : Int)).toUInt64 = UInt64.ofNat n := by
    apply UInt64.toNat_inj.mp
    rw [htoNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold MAX_MONEY COIN at h; omega)]
  rw [hu64, compressAmountU64_eq n h]

/-- Evaluation lemma for `compressAmount` given the result of `stripTrailingZeros 9 n 0`. -/
theorem compressAmount_of_strip {n m e : Nat} (hn : n ≠ 0)
    (hstrip : stripTrailingZeros 9 n 0 = (m, e)) :
    compressAmount n =
      if e < 9 then 1 + (m / 10 * 9 + m % 10 - 1) * 10 + e
      else 1 + (m - 1) * 10 + 9 := by
  have hnzb : (n == 0) = false := by simp [hn]
  unfold compressAmount
  simp only [hnzb, Bool.false_eq_true, ↓reduceIte]
  rw [hstrip]

/-- Exact compressed representation of `k` BTC when `10 ∤ k` (`e = 8`). -/
theorem compressAmount_btc_of_mod_ne_zero (k : Nat) (hk : k % 10 ≠ 0) :
    compressAmount (k * COIN) = 1 + ((k / 10) * 9 + k % 10 - 1) * 10 + 8 := by
  have hcoin : COIN = 10 ^ 8 := by unfold COIN; omega
  have hnz : k * COIN ≠ 0 := by unfold COIN; omega
  have hstrip : stripTrailingZeros 9 (k * COIN) 0 = (k, 8) := by
    rw [hcoin, stripTrailingZeros_mul_pow10 9 k 0 8 (by omega)]
    have h1 : 9 - 8 = 1 := rfl
    have h2 : 0 + 8 = 8 := rfl
    rw [h1, h2]
    exact stripTrailingZeros_of_mod_ne_zero 1 k 8 hk
  rw [compressAmount_of_strip hnz hstrip]
  have hlt : 8 < 9 := by omega
  simp only [hlt, ↓reduceIte]

/-- Exact compressed representation of `10 * j` BTC (`j ≥ 1`, `e = 9`): compresses simply to `10 * j`. -/
theorem compressAmount_btc_of_dvd_ten (j : Nat) (hj : 1 ≤ j) :
    compressAmount ((10 * j) * COIN) = 10 * j := by
  have hcoin : (10 * j) * COIN = j * 10 ^ 9 := by
    unfold COIN
    omega
  have hnz : (10 * j) * COIN ≠ 0 := by unfold COIN; omega
  have hstrip : stripTrailingZeros 9 ((10 * j) * COIN) 0 = (j, 9) := by
    rw [hcoin, stripTrailingZeros_mul_pow10 9 j 0 9 (Nat.le_refl 9)]
    have h1 : 9 - 9 = 0 := rfl
    have h2 : 0 + 9 = 9 := rfl
    rw [h1, h2]
    rfl
  rw [compressAmount_of_strip hnz hstrip]
  simp only [Nat.lt_irrefl, ↓reduceIte]
  omega

/-- `1 BTC` (`100_000_000` satoshis) compresses to `9`. -/
theorem compressAmount_coin : compressAmount COIN = 9 := by
  have h := compressAmount_btc_of_mod_ne_zero 1 (by omega)
  simpa using h

/-- `1 * COIN` compresses to `9`. -/
theorem compressAmount_one_btc : compressAmount (1 * COIN) = 9 := by
  simpa using compressAmount_coin

/-- `1 BTC` serializes to the single wire byte `[0x09]`. -/
theorem serializeCompressedAmount_one_btc :
    serializeCompressedAmount (COIN : Int) = [9] := by
  rw [serializeCompressedAmount_nat COIN (by unfold MAX_MONEY COIN; omega), compressAmount_coin]
  unfold ConsensusSer.writeVarIntNat
  simp

/-- `1 BTC` occupies exactly 1 byte on the wire. -/
theorem serializeCompressedAmount_one_btc_len :
    (serializeCompressedAmount (COIN : Int)).length = 1 := by
  rw [serializeCompressedAmount_one_btc]
  rfl

/-- `50 BTC` (genesis block subsidy) compresses to `50`. -/
theorem compressAmount_fifty_btc : compressAmount (50 * COIN) = 50 := by
  have h := compressAmount_btc_of_dvd_ten 5 (by omega)
  simpa using h

/-- `50 BTC` serializes to the single wire byte `[0x32]` (`50`). -/
theorem serializeCompressedAmount_fifty_btc :
    serializeCompressedAmount ((50 * COIN : Nat) : Int) = [50] := by
  rw [serializeCompressedAmount_nat (50 * COIN) (by unfold MAX_MONEY COIN; omega),
      compressAmount_fifty_btc]
  unfold ConsensusSer.writeVarIntNat
  simp

/-- `50 BTC` occupies exactly 1 byte on the wire. -/
theorem serializeCompressedAmount_fifty_btc_len :
    (serializeCompressedAmount ((50 * COIN : Nat) : Int)).length = 1 := by
  rw [serializeCompressedAmount_fifty_btc]
  rfl

/-- `MAX_MONEY` (`21,000,000 BTC`) compresses to `21,000,000`. -/
theorem compressAmount_max_money : compressAmount MAX_MONEY = 21000000 := by
  unfold MAX_MONEY
  have h := compressAmount_btc_of_dvd_ten 2100000 (by omega)
  simpa using h

/-- `MAX_MONEY` serializes to the exact 4-byte VarInt `[0x89, 0x80, 0xdd, 0x40]`. -/
theorem serializeCompressedAmount_max_money :
    serializeCompressedAmount (MAX_MONEY : Int) = [0x89, 0x80, 0xdd, 0x40] := by
  rw [serializeCompressedAmount_nat MAX_MONEY (Nat.le_refl _), compressAmount_max_money]
  unfold ConsensusSer.writeVarIntNat
  have h0 : ¬ (21000000 ≤ 0x7f) := by omega
  simp only [h0, ↓reduceIte]
  have hd0 : 21000000 / 128 - 1 = 164061 := by omega
  have hm0 : UInt8.ofNat (21000000 % 128) = 0x40 := by decide
  rw [hd0, hm0]
  rw [ConsensusSer.writeVarIntPrefix]
  have h1 : ¬ (164061 ≤ 0x7f) := by omega
  simp only [h1, ↓reduceIte]
  have hd1 : 164061 / 128 - 1 = 1280 := by omega
  have hm1 : UInt8.ofNat (164061 % 128 + 128) = 0xdd := by decide
  rw [hd1, hm1]
  rw [ConsensusSer.writeVarIntPrefix]
  have h2 : ¬ (1280 ≤ 0x7f) := by omega
  simp only [h2, ↓reduceIte]
  have hd2 : 1280 / 128 - 1 = 9 := by omega
  have hm2 : UInt8.ofNat (1280 % 128 + 128) = 0x80 := by decide
  rw [hd2, hm2]
  rw [ConsensusSer.writeVarIntPrefix]
  have h3 : 9 ≤ 0x7f := by omega
  simp only [h3, ↓reduceIte]
  have hm3 : UInt8.ofNat (9 % 128 + 128) = 0x89 := by decide
  rw [hm3]
  rfl

/-- `MAX_MONEY` occupies just 4 bytes on the wire (down from 8 raw `int64_t` bytes). -/
theorem serializeCompressedAmount_max_money_len :
    (serializeCompressedAmount (MAX_MONEY : Int)).length = 4 := by
  rw [serializeCompressedAmount_max_money]
  rfl

/-- Every single-digit whole BTC amount (`1 BTC` .. `9 BTC`) compresses to 1 wire byte. -/
theorem serializeCompressedAmount_small_btc_one_byte (k : Nat) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    (serializeCompressedAmount ((k * COIN : Nat) : Int)).length = 1 := by
  rw [serializeCompressedAmount_nat (k * COIN) (by unfold MAX_MONEY COIN; omega)]
  rw [compressAmount_btc_of_mod_ne_zero k (by omega)]
  unfold ConsensusSer.writeVarIntNat
  have hle127 : 1 + (k / 10 * 9 + k % 10 - 1) * 10 + 8 ≤ 0x7f := by omega
  simp [hle127]

/-- Every multiple of `10 BTC` from `10 BTC` up to `120 BTC` compresses to 1 wire byte. -/
theorem serializeCompressedAmount_ten_btc_mult_one_byte (j : Nat) (hj1 : 1 ≤ j) (hj12 : j ≤ 12) :
    (serializeCompressedAmount (((10 * j) * COIN : Nat) : Int)).length = 1 := by
  rw [serializeCompressedAmount_nat ((10 * j) * COIN) (by unfold MAX_MONEY COIN; omega)]
  rw [compressAmount_btc_of_dvd_ten j hj1]
  unfold ConsensusSer.writeVarIntNat
  have hle127 : 10 * j ≤ 0x7f := by omega
  simp [hle127]

end UtxoSer
