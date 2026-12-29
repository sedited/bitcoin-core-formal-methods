import BlockTypes

namespace BlockCheck

/-- Bitcoin Core `GetBlockSubsidy` (`src/validation.cpp`).
    Computes the block subsidy in satoshis at `nHeight` for a given `halvingInterval`.
    Forces reward to `0` once `halvings ≥ 64` to avoid C++ right-shift UB. -/
def getBlockSubsidy (nHeight : Nat) (halvingInterval : Nat) : Nat :=
  let halvings := nHeight / halvingInterval
  if halvings ≥ 64 then
    0
  else
    (50 * COIN) >>> halvings

/-- Mainnet subsidy halving interval (210,000 blocks). -/
def MAINNET_HALVING_INTERVAL : Nat := 210000

/-- Sum of block subsidies across the first `nHalvings` halving eras of length `interval`:
    `∑_{k=0}^{nHalvings-1} interval * ((50 * COIN) >>> k)`. -/
def totalSubsidy : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, interval => totalSubsidy n interval + interval * ((50 * COIN) >>> n)

/-- Sum of `getBlockSubsidy` over heights `start, start + 1, ..., start + count - 1`. -/
def sumSubsidyRange (start count interval : Nat) : Nat :=
  match count with
  | 0 => 0
  | c + 1 => sumSubsidyRange start c interval + getBlockSubsidy (start + c) interval

/-- Shift-UB safety: once `nHeight / halvingInterval ≥ 64`, `getBlockSubsidy` returns `0`. -/
theorem subsidy_zero_after_64_halvings (nHeight halvingInterval : Nat)
    (_hPos : halvingInterval > 0)
    (hGe : nHeight / halvingInterval ≥ 64) :
    getBlockSubsidy nHeight halvingInterval = 0 := by
  simp [getBlockSubsidy, hGe]

/-- Block subsidy is monotonically non-increasing (antitone) with block height. -/
theorem subsidy_monotone_antitone (h1 h2 halvingInterval : Nat) (hLe : h1 ≤ h2) :
    getBlockSubsidy h2 halvingInterval ≤ getBlockSubsidy h1 halvingInterval := by
  simp only [getBlockSubsidy]
  have hDivLe : h1 / halvingInterval ≤ h2 / halvingInterval := Nat.div_le_div_right hLe
  split
  · exact Nat.zero_le _
  · rename_i h2Lt
    have h1Lt : ¬ (h1 / halvingInterval ≥ 64) := by omega
    simp only [h1Lt, ↓reduceIte]
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hPowPos : 0 < 2 ^ (h1 / halvingInterval) := Nat.pow_pos (by omega)
    have hPowLe : 2 ^ (h1 / halvingInterval) ≤ 2 ^ (h2 / halvingInterval) :=
      Nat.pow_le_pow_right (by omega) hDivLe
    exact Nat.div_le_div_left hPowLe hPowPos

/-- Block subsidy never exceeds the initial 50 BTC (5,000,000,000 satoshis). -/
theorem subsidy_le_50_btc (h halvingInterval : Nat) :
    getBlockSubsidy h halvingInterval ≤ 50 * COIN := by
  simp only [getBlockSubsidy]
  split
  · exact Nat.zero_le _
  · rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_self _ _

/-- On mainnet (`halvingInterval = 210000`), subsidy reaches 0 at halving 33
    because `50 * 10^8 = 5,000,000,000 < 2^33 = 8,589,934,592`. -/
theorem subsidy_zero_at_halving_33 (h : Nat) (hGe : h ≥ 33 * 210000) :
    getBlockSubsidy h 210000 = 0 := by
  simp only [getBlockSubsidy]
  split
  · rfl
  · rw [Nat.shiftRight_eq_div_pow]
    have hDivGe : 33 ≤ h / 210000 := by omega
    have hPowGe : 2 ^ 33 ≤ 2 ^ (h / 210000) := Nat.pow_le_pow_right (by omega) hDivGe
    have hLt : 50 * COIN < 2 ^ (h / 210000) := by
      have hBase : 50 * COIN < 2 ^ 33 := by decide
      omega
    exact Nat.div_eq_of_lt hLt

/-- Every mainnet height `≥ 64 * 210000` contributes `0` subsidy. -/
theorem subsidy_zero_from_era_64 (h : Nat) (hGe : h ≥ 64 * 210000) :
    getBlockSubsidy h 210000 = 0 := by
  apply subsidy_zero_after_64_halvings h 210000 (by omega)
  omega

/-- Exact total Bitcoin supply over the 64 halving eras: 20,999,999.97690000 BTC
    (2,099,999,997,690,000 satoshis). -/
theorem total_supply_exact :
    totalSubsidy 64 210000 = 2099999997690000 := by
  decide

/-- Exact 21M BTC supply cap theorem: total subsidy across all 64 eras is `≤ MAX_MONEY`. -/
theorem total_supply_cap_21M :
    totalSubsidy 64 210000 ≤ MAX_MONEY := by
  rw [total_supply_exact]
  decide

private theorem sumSubsidyRange_add (start a b interval : Nat) :
    sumSubsidyRange start (a + b) interval =
      sumSubsidyRange start a interval + sumSubsidyRange (start + a) b interval := by
  induction b with
  | zero => simp [sumSubsidyRange]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [sumSubsidyRange]
    rw [ih, Nat.add_assoc, Nat.add_assoc]

private theorem sumSubsidyRange_era_aux (k c interval : Nat)
    (hPos : interval > 0) (hk : k < 64) (hc : c ≤ interval) :
    sumSubsidyRange (k * interval) c interval = c * ((50 * COIN) >>> k) := by
  induction c with
  | zero => simp [sumSubsidyRange]
  | succ c ih =>
    simp only [sumSubsidyRange]
    rw [ih (by omega)]
    have hDiv : (k * interval + c) / interval = k := by
      rw [Nat.mul_comm, Nat.mul_add_div hPos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hSub : getBlockSubsidy (k * interval + c) interval = (50 * COIN) >>> k := by
      unfold getBlockSubsidy
      rw [hDiv]
      have hNotGe : ¬ (k ≥ 64) := by omega
      simp [hNotGe]
    rw [hSub]
    exact (Nat.succ_mul c _).symm

private theorem sumSubsidyRange_eras (n interval : Nat) (hPos : interval > 0) (hn : n ≤ 64) :
    sumSubsidyRange 0 (n * interval) interval = totalSubsidy n interval := by
  induction n with
  | zero => simp [sumSubsidyRange, totalSubsidy]
  | succ n ih =>
    rw [Nat.succ_mul, sumSubsidyRange_add, Nat.zero_add, ih (by omega)]
    rw [sumSubsidyRange_era_aux n interval interval hPos (by omega) (Nat.le_refl _)]
    rfl

private theorem sumSubsidyRange_mono (start a b interval : Nat) (hLe : a ≤ b) :
    sumSubsidyRange start a interval ≤ sumSubsidyRange start b interval := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLe
  rw [sumSubsidyRange_add]
  exact Nat.le_add_right _ _

private theorem sumSubsidyRange_zero_tail (start count : Nat) (hStart : start ≥ 64 * 210000) :
    sumSubsidyRange start count 210000 = 0 := by
  induction count with
  | zero => rfl
  | succ c ih =>
    simp only [sumSubsidyRange, ih, Nat.zero_add]
    exact subsidy_zero_from_era_64 (start + c) (by omega)

/-- Block-by-block sum of mainnet subsidies from height `0` to `n - 1` equals
    `totalSubsidy 64 210000` for every `n ≥ 64 * 210000`. -/
theorem mainnet_cumulative_supply_stabilizes (n : Nat) (hGe : n ≥ 64 * 210000) :
    sumSubsidyRange 0 n 210000 = totalSubsidy 64 210000 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hGe
  rw [sumSubsidyRange_add, Nat.zero_add]
  rw [sumSubsidyRange_eras 64 210000 (by omega) (Nat.le_refl _)]
  rw [sumSubsidyRange_zero_tail (64 * 210000) d (Nat.le_refl _), Nat.add_zero]

/-- For EVERY block height horizon `n`, the cumulative mainnet block subsidy never exceeds `MAX_MONEY`. -/
theorem mainnet_cumulative_supply_le_max_money (n : Nat) :
    sumSubsidyRange 0 n 210000 ≤ MAX_MONEY := by
  by_cases h : n ≤ 64 * 210000
  · calc
      sumSubsidyRange 0 n 210000
          ≤ sumSubsidyRange 0 (64 * 210000) 210000 := sumSubsidyRange_mono 0 n (64 * 210000) 210000 h
      _ = totalSubsidy 64 210000 := sumSubsidyRange_eras 64 210000 (by omega) (Nat.le_refl _)
      _ ≤ MAX_MONEY := total_supply_cap_21M
  · rw [mainnet_cumulative_supply_stabilizes n (by omega)]
    exact total_supply_cap_21M

end BlockCheck
