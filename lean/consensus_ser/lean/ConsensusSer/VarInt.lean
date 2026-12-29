import ConsensusSer.Types

namespace ConsensusSer

/-- Maximum value for `VarIntMode::DEFAULT` (`uint64_t` max). -/
def VARINT_DEFAULT_MAX : Nat := 0xffffffffffffffff

/-- Maximum value for `VarIntMode::NONNEGATIVE_SIGNED` (`int64_t` max). -/
def VARINT_NONNEG_MAX : Nat := 0x7fffffffffffffff

/-- Continuation-byte prefix emitted before the terminating low byte of a Bitcoin Core VarInt.
    Every byte in `writeVarIntPrefix m` has bit 7 (`0x80`) set. -/
def writeVarIntPrefix (m : Nat) : List UInt8 :=
  let byte : UInt8 := UInt8.ofNat (m % 128 + 128)
  if m ≤ 0x7f then
    [byte]
  else
    writeVarIntPrefix (m / 128 - 1) ++ [byte]
termination_by m
decreasing_by omega

/-- Encode a natural number using Bitcoin Core's MSB base-128 VarInt format
    (`WriteVarInt` in `src/serialize.h:396-411`). -/
def writeVarIntNat (n : Nat) : List UInt8 :=
  let last : UInt8 := UInt8.ofNat (n % 128)
  if n ≤ 0x7f then
    [last]
  else
    writeVarIntPrefix (n / 128 - 1) ++ [last]

/-- Decode a Bitcoin Core VarInt with destination upper bound `maxVal`
    (`ReadVarInt` in `src/serialize.h:413-433`). -/
def readVarIntLoop (maxVal : Nat) (n : Nat) : List UInt8 → Option (UInt64 × List UInt8)
  | [] => none
  | chData :: rest =>
    if n > maxVal / 128 then
      none
    else
      let n' := n * 128 + chData.toNat % 128
      if chData.toNat ≥ 128 then
        if n' == maxVal then
          none
        else
          readVarIntLoop maxVal (n' + 1) rest
      else
        some (UInt64.ofNat n', rest)

/-- Encode a `UInt64` in `VarIntMode::DEFAULT`. -/
def writeVarIntDefault (n : UInt64) : List UInt8 :=
  writeVarIntNat n.toNat

/-- Decode a `UInt64` in `VarIntMode::DEFAULT`. -/
def readVarIntDefault (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  readVarIntLoop VARINT_DEFAULT_MAX 0 bs

/-- Encode a non-negative 64-bit integer in `VarIntMode::NONNEGATIVE_SIGNED`. -/
def writeVarIntNonNeg (n : UInt64) : List UInt8 :=
  writeVarIntNat n.toNat

/-- Decode a non-negative 64-bit integer in `VarIntMode::NONNEGATIVE_SIGNED`,
    rejecting encodings whose value exceeds `Int64.max` (`0x7fffffffffffffff`). -/
def readVarIntNonNeg (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  readVarIntLoop VARINT_NONNEG_MAX 0 bs

private theorem readVarIntLoop_writeVarIntPrefix (maxVal : Nat) (m : Nat) (rest : List UInt8)
    (hm : m < maxVal) :
    readVarIntLoop maxVal 0 (writeVarIntPrefix m ++ rest) =
      readVarIntLoop maxVal (m + 1) rest := by
  induction m using Nat.strongRecOn generalizing rest with
  | ind m ih =>
    unfold writeVarIntPrefix
    by_cases hle : m ≤ 0x7f
    · rw [ite_eq_left hle]
      simp only [List.singleton_append, readVarIntLoop]
      have h0 : ¬ (0 > maxVal / 128) := by omega
      have hb : (UInt8.ofNat (m % 128 + 128)).toNat = m + 128 := by
        simp [UInt8.toNat_ofNat']; omega
      have hge : (UInt8.ofNat (m % 128 + 128)).toNat ≥ 128 := by omega
      have hmod : (UInt8.ofNat (m % 128 + 128)).toNat % 128 = m := by omega
      have hne : (m == maxVal) = false := by simp; omega
      simp only [h0, ↓reduceIte, hge, hmod, Nat.zero_mul, Nat.zero_add, hne, Bool.false_eq_true]
    · rw [ite_eq_right hle, List.append_assoc, List.singleton_append]
      have hlt : m / 128 - 1 < m := by omega
      have hm' : m / 128 - 1 < maxVal := by omega
      rw [ih (m / 128 - 1) hlt (UInt8.ofNat (m % 128 + 128) :: rest) hm']
      have hsucc : m / 128 - 1 + 1 = m / 128 := by omega
      rw [hsucc]
      simp only [readVarIntLoop]
      have hdiv : ¬ (m / 128 > maxVal / 128) := by omega
      have hb : (UInt8.ofNat (m % 128 + 128)).toNat = m % 128 + 128 := by
        simp [UInt8.toNat_ofNat']; omega
      have hge : (UInt8.ofNat (m % 128 + 128)).toNat ≥ 128 := by omega
      have hrecomb : m / 128 * 128 + (UInt8.ofNat (m % 128 + 128)).toNat % 128 = m := by
        rw [hb]; omega
      have hne : (m == maxVal) = false := by simp; omega
      simp only [hdiv, ↓reduceIte, hge, hrecomb, hne, Bool.false_eq_true]

private theorem readVarIntLoop_writeVarIntNat (maxVal : Nat) (n : UInt64) (rest : List UInt8)
    (hn : n.toNat ≤ maxVal) :
    readVarIntLoop maxVal 0 (writeVarIntNat n.toNat ++ rest) = some (n, rest) := by
  unfold writeVarIntNat
  by_cases hle : n.toNat ≤ 0x7f
  · rw [ite_eq_left hle]
    simp only [List.singleton_append, readVarIntLoop]
    have h0 : ¬ (0 > maxVal / 128) := by omega
    have hb : (UInt8.ofNat (n.toNat % 128)).toNat = n.toNat := by
      simp [UInt8.toNat_ofNat']; omega
    have hlt : ¬ ((UInt8.ofNat (n.toNat % 128)).toNat ≥ 128) := by omega
    have hmod : (UInt8.ofNat (n.toNat % 128)).toNat % 128 = n.toNat := by omega
    simp only [h0, ↓reduceIte, hlt, hmod, Nat.zero_mul, Nat.zero_add, UInt64.ofNat_toNat]
  · rw [ite_eq_right hle, List.append_assoc, List.singleton_append]
    have hm : n.toNat / 128 - 1 < maxVal := by omega
    rw [readVarIntLoop_writeVarIntPrefix maxVal (n.toNat / 128 - 1) _ hm]
    have hsucc : n.toNat / 128 - 1 + 1 = n.toNat / 128 := by omega
    rw [hsucc]
    simp only [readVarIntLoop]
    have hdiv : ¬ (n.toNat / 128 > maxVal / 128) := by omega
    have hb : (UInt8.ofNat (n.toNat % 128)).toNat = n.toNat % 128 := by
      simp [UInt8.toNat_ofNat']; omega
    have hlt : ¬ ((UInt8.ofNat (n.toNat % 128)).toNat ≥ 128) := by omega
    have hrecomb : n.toNat / 128 * 128 + (UInt8.ofNat (n.toNat % 128)).toNat % 128 = n.toNat := by
      rw [hb]; omega
    simp only [hdiv, ↓reduceIte, hlt, hrecomb, UInt64.ofNat_toNat]

/-- Roundtrip property for `VarIntMode::DEFAULT`: every `UInt64` round-trips cleanly. -/
theorem varIntDefault_roundtrip (n : UInt64) (rest : List UInt8) :
    readVarIntDefault (writeVarIntDefault n ++ rest) = some (n, rest) := by
  have hn := n.toNat_lt
  exact readVarIntLoop_writeVarIntNat VARINT_DEFAULT_MAX n rest (by unfold VARINT_DEFAULT_MAX; omega)

/-- Roundtrip property for `VarIntMode::NONNEGATIVE_SIGNED`: every `UInt64` with
    `n.toNat ≤ 0x7fffffffffffffff` round-trips cleanly. -/
theorem varIntNonNeg_roundtrip (n : UInt64) (rest : List UInt8)
    (h : n.toNat ≤ 0x7fffffffffffffff) :
    readVarIntNonNeg (writeVarIntNonNeg n ++ rest) = some (n, rest) :=
  readVarIntLoop_writeVarIntNat VARINT_NONNEG_MAX n rest h

private def prefixForAcc (acc : Nat) : List UInt8 :=
  if acc = 0 then [] else writeVarIntPrefix (acc - 1)

private theorem readVarIntLoop_canonical (maxVal : Nat) (hmax : maxVal < 2 ^ 64)
    (hmod : maxVal % 128 = 127)
    (bs : List UInt8) (acc : Nat) (n : UInt64) (rest : List UInt8)
    (h : readVarIntLoop maxVal acc bs = some (n, rest)) :
    prefixForAcc acc ++ bs = writeVarIntNat n.toNat ++ rest := by
  induction bs generalizing acc with
  | nil => simp [readVarIntLoop] at h
  | cons chData bs' ih =>
    simp only [readVarIntLoop] at h
    split at h
    · cases h
    · next hleDiv =>
      have hch := chData.toNat_lt
      have hn'Lt : acc * 128 + chData.toNat % 128 < 2 ^ 64 := by omega
      split at h
      · next hge128 =>
        split at h
        · cases h
        · next hneMax =>
          have hrec := ih (acc * 128 + chData.toNat % 128 + 1) h
          rw [← hrec]
          have hbyte : UInt8.ofNat ((acc * 128 + chData.toNat % 128) % 128 + 128) = chData := by
            apply UInt8.toNat_inj.mp
            simp [UInt8.toNat_ofNat']
            omega
          unfold prefixForAcc
          have hpos : acc * 128 + chData.toNat % 128 + 1 ≠ 0 := by omega
          simp only [hpos, ↓reduceIte, Nat.add_sub_cancel]
          by_cases hacc : acc = 0
          · subst hacc
            simp only [↓reduceIte, List.nil_append, Nat.zero_mul, Nat.zero_add]
            have hpre : writeVarIntPrefix (chData.toNat % 128) = [chData] := by
              rw [writeVarIntPrefix]
              have hle7f : chData.toNat % 128 ≤ 0x7f := by omega
              have hbyte0 : UInt8.ofNat (chData.toNat % 128 % 128 + 128) = chData := by
                apply UInt8.toNat_inj.mp; simp [UInt8.toNat_ofNat']; omega
              simp only [hle7f, ↓reduceIte, hbyte0]
            rw [hpre, List.singleton_append]
          · simp only [hacc, ↓reduceIte]
            have hpre : writeVarIntPrefix (acc * 128 + chData.toNat % 128) =
                writeVarIntPrefix (acc - 1) ++ [chData] := by
              rw [writeVarIntPrefix]
              have hgt7f : ¬ (acc * 128 + chData.toNat % 128 ≤ 0x7f) := by omega
              have hdiv : (acc * 128 + chData.toNat % 128) / 128 - 1 = acc - 1 := by omega
              simp only [hgt7f, ↓reduceIte, hdiv, hbyte]
            rw [hpre, List.append_assoc, List.singleton_append]
      · next hlt128 =>
        cases h
        have htoNat : (UInt64.ofNat (acc * 128 + chData.toNat % 128)).toNat =
            acc * 128 + chData.toNat % 128 := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn'Lt]
        rw [htoNat]
        have hbyte : UInt8.ofNat ((acc * 128 + chData.toNat % 128) % 128) = chData := by
          apply UInt8.toNat_inj.mp
          simp [UInt8.toNat_ofNat']
          omega
        unfold prefixForAcc writeVarIntNat
        by_cases hacc : acc = 0
        · subst hacc
          have hle7f : 0 * 128 + chData.toNat % 128 ≤ 0x7f := by omega
          simp only [↓reduceIte, hle7f, List.nil_append, List.singleton_append, hbyte]
        · have hgt7f : ¬ (acc * 128 + chData.toNat % 128 ≤ 0x7f) := by omega
          have hdiv : (acc * 128 + chData.toNat % 128) / 128 - 1 = acc - 1 := by omega
          simp only [hacc, hgt7f, ↓reduceIte, hdiv, hbyte, List.append_assoc, List.singleton_append]

/-- Canonical encoding uniqueness for `VarIntMode::DEFAULT`:
    every decodable byte stream starts with `writeVarIntDefault n`. -/
theorem varIntDefault_canonical (bs : List UInt8) (n : UInt64) (rest : List UInt8)
    (h : readVarIntDefault bs = some (n, rest)) :
    bs = writeVarIntDefault n ++ rest := by
  have hcan := readVarIntLoop_canonical VARINT_DEFAULT_MAX
    (by unfold VARINT_DEFAULT_MAX; omega) (by unfold VARINT_DEFAULT_MAX; omega) bs 0 n rest h
  simpa [prefixForAcc, writeVarIntDefault] using hcan

/-- Canonical encoding uniqueness for `VarIntMode::NONNEGATIVE_SIGNED`. -/
theorem varIntNonNeg_canonical (bs : List UInt8) (n : UInt64) (rest : List UInt8)
    (h : readVarIntNonNeg bs = some (n, rest)) :
    bs = writeVarIntNonNeg n ++ rest := by
  have hcan := readVarIntLoop_canonical VARINT_NONNEG_MAX
    (by unfold VARINT_NONNEG_MAX; omega) (by unfold VARINT_NONNEG_MAX; omega) bs 0 n rest h
  simpa [prefixForAcc, writeVarIntNonNeg] using hcan

/-- Every `writeVarIntDefault` output is non-empty. -/
theorem varIntDefault_nonempty (n : UInt64) : writeVarIntDefault n ≠ [] := by
  unfold writeVarIntDefault writeVarIntNat
  split
  · simp
  · simp

private theorem readVarIntLoop_le_max (maxVal : Nat) (hmax : maxVal < 2 ^ 64)
    (hmod : maxVal % 128 = 127)
    (bs : List UInt8) (acc : Nat) (n : UInt64) (rest : List UInt8)
    (h : readVarIntLoop maxVal acc bs = some (n, rest)) :
    n.toNat ≤ maxVal := by
  induction bs generalizing acc with
  | nil => simp [readVarIntLoop] at h
  | cons chData bs' ih =>
    simp only [readVarIntLoop] at h
    split at h
    · cases h
    · next hleDiv =>
      split at h
      · split at h
        · cases h
        · exact ih _ h
      · cases h
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega

/-- `readVarIntNonNeg` rejects any encoded value strictly exceeding `Int64.max`. -/
theorem varIntNonNeg_rejects_gt_max (n : UInt64) (rest : List UInt8)
    (h : n.toNat > 0x7fffffffffffffff) :
    readVarIntNonNeg (writeVarIntDefault n ++ rest) = none := by
  cases hres : readVarIntNonNeg (writeVarIntDefault n ++ rest) with
  | none => rfl
  | some p =>
    rcases p with ⟨m, rest'⟩
    have hle := readVarIntLoop_le_max VARINT_NONNEG_MAX
      (by unfold VARINT_NONNEG_MAX; omega) (by unfold VARINT_NONNEG_MAX; omega) _ 0 m rest' hres
    have hcan := varIntNonNeg_canonical _ m rest' hres
    have h1 := varIntDefault_roundtrip n rest
    have h2 := varIntDefault_roundtrip m rest'
    change readVarIntDefault (writeVarIntDefault n ++ rest) = some (n, rest) at h1
    change writeVarIntDefault n ++ rest = writeVarIntDefault m ++ rest' at hcan
    rw [hcan] at h1
    rw [h1] at h2
    cases h2
    unfold VARINT_NONNEG_MAX at hle
    omega

end ConsensusSer
