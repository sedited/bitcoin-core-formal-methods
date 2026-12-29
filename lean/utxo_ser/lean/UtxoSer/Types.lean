import ConsensusSer.Types
import ConsensusSer.VarInt
import ConsensusSer.BlockSer

namespace UtxoSer

/-! ### Bitcoin Core consensus & compression constants (`src/consensus/amount.h`, `src/compressor.h`, `src/script/script.h`, `src/chain.h`) -/

/-- Number of satoshis in 1 BTC (`src/consensus/amount.h:15`). -/
def COIN : Nat := 100000000

/-- Maximum valid money supply in satoshis (`src/consensus/amount.h:26`). -/
def MAX_MONEY : Nat := 21000000 * COIN

/-- Check whether a signed `CAmount` is within `[0, MAX_MONEY]` (`src/consensus/amount.h:27`). -/
def moneyRange (v : Int) : Bool :=
  decide (0 ≤ v ∧ v ≤ (MAX_MONEY : Int))

/-- Number of special compressed script templates (`ScriptCompression::nSpecialScripts`, `src/compressor.h:62`). -/
def N_SPECIAL_SCRIPTS : Nat := 6

/-- Maximum script length in bytes (`src/script/script.h:46`). -/
def MAX_SCRIPT_SIZE : Nat := 10000

/-- Script opcodes referenced by `compressor.h` / `compressor.cpp` (`src/script/script.h`). -/
def OP_RETURN : UInt8 := 0x6a
def OP_DUP : UInt8 := 0x76
def OP_EQUAL : UInt8 := 0x87
def OP_EQUALVERIFY : UInt8 := 0x88
def OP_HASH160 : UInt8 := 0xa9
def OP_CHECKSIG : UInt8 := 0xac

/-- `BlockStatus` flags (`src/chain.h:46-90`). -/
def BLOCK_VALID_UNKNOWN : UInt32 := 0
def BLOCK_VALID_RESERVED : UInt32 := 1
def BLOCK_VALID_TREE : UInt32 := 2
def BLOCK_VALID_TRANSACTIONS : UInt32 := 3
def BLOCK_VALID_CHAIN : UInt32 := 4
def BLOCK_VALID_SCRIPTS : UInt32 := 5
def BLOCK_VALID_MASK : UInt32 :=
  BLOCK_VALID_RESERVED ||| BLOCK_VALID_TREE ||| BLOCK_VALID_TRANSACTIONS |||
    BLOCK_VALID_CHAIN ||| BLOCK_VALID_SCRIPTS
def BLOCK_HAVE_DATA : UInt32 := 8
def BLOCK_HAVE_UNDO : UInt32 := 16
def BLOCK_HAVE_MASK : UInt32 := BLOCK_HAVE_DATA ||| BLOCK_HAVE_UNDO
def BLOCK_FAILED_VALID : UInt32 := 32
def BLOCK_FAILED_CHILD : UInt32 := 64
def BLOCK_FAILED_MASK : UInt32 := BLOCK_FAILED_VALID ||| BLOCK_FAILED_CHILD
def BLOCK_OPT_WITNESS : UInt32 := 128
def BLOCK_STATUS_RESERVED : UInt32 := 256

/-- Hard-coded legacy client version written by `CDiskBlockIndex` (`src/chain.h:329`). -/
def DISK_BLOCK_INDEX_DUMMY_VERSION : Int32 := 259900

/-- Maximum height representable in `Coin::nHeight` (31-bit unsigned bitfield, `src/coins.h:55`). -/
def MAX_COIN_HEIGHT : Nat := 0x7fffffff

/-! ### 32-bit VarInt helpers matching `WriteVarInt` / `ReadVarInt` for `uint32_t` and `int32_t` (`src/serialize.h:395-433`) -/

/-- Maximum value for `VarIntMode::DEFAULT` with `uint32_t` (`std::numeric_limits<uint32_t>::max()`). -/
def VARINT_U32_MAX : Nat := 0xffffffff

/-- Maximum value for `VarIntMode::NONNEGATIVE_SIGNED` with `int32_t` (`std::numeric_limits<int32_t>::max()`). -/
def VARINT_I32_NONNEG_MAX : Nat := 0x7fffffff

/-- Encode a `UInt32` in `VarIntMode::DEFAULT` (`WriteVarInt<..., DEFAULT, uint32_t>`). -/
def writeVarIntU32 (n : UInt32) : List UInt8 :=
  ConsensusSer.writeVarIntNat n.toNat

/-- Decode a `UInt32` in `VarIntMode::DEFAULT` (`ReadVarInt<..., DEFAULT, uint32_t>`),
    rejecting values strictly exceeding `0xffffffff`. -/
def readVarIntU32 (bs : List UInt8) : Option (UInt32 × List UInt8) := do
  let (v, rest) ← ConsensusSer.readVarIntLoop VARINT_U32_MAX 0 bs
  some (v.toUInt32, rest)

/-- Encode an `Int32` in `VarIntMode::NONNEGATIVE_SIGNED` (`WriteVarInt<..., NONNEGATIVE_SIGNED, int32_t>`).
    Matches Bitcoin Core bit-for-bit including negative values (where `n <= 0x7F` breaks after 1 byte `n & 0x7F`). -/
def writeVarIntInt32NonNeg (n : Int32) : List UInt8 :=
  if n.toInt < 0 then
    [UInt8.ofNat (n.toUInt32.toNat % 128)]
  else
    ConsensusSer.writeVarIntNat n.toUInt32.toNat

/-- Decode an `Int32` in `VarIntMode::NONNEGATIVE_SIGNED` (`ReadVarInt<..., NONNEGATIVE_SIGNED, int32_t>`),
    rejecting values strictly exceeding `0x7fffffff`. -/
def readVarIntInt32NonNeg (bs : List UInt8) : Option (Int32 × List UInt8) := do
  let (v, rest) ← ConsensusSer.readVarIntLoop VARINT_I32_NONNEG_MAX 0 bs
  some (v.toUInt32.toInt32, rest)

/-! ### Core UTXO, undo, and disk block index data structures -/

/-- A UTXO entry (`Coin` in `src/coins.h:45-101`).
    `nHeight` is a 31-bit unsigned height (`nHeight.toNat < 2^31`) and `fCoinBase` is a 1-bit flag. -/
structure Coin where
  out : ConsensusSer.TxOut
  nHeight : UInt32
  fCoinBase : Bool
  deriving DecidableEq, Repr

/-- Whether a `Coin` is spent (`Coin::IsSpent` in `src/coins.h:94-96`, delegating to `CTxOut::IsNull`). -/
def Coin.isSpent (c : Coin) : Bool :=
  c.out.nValue == -1

/-- Well-formedness of an unspent `Coin` for lossless UTXO/undo serialization. -/
def Coin.WellFormed (c : Coin) : Prop :=
  0 ≤ c.out.nValue ∧
  c.out.nValue ≤ (MAX_MONEY : Int) ∧
  c.nHeight.toNat ≤ MAX_COIN_HEIGHT ∧
  c.out.scriptPubKey.length ≤ MAX_SCRIPT_SIZE

/-- Undo information for a single transaction (`CTxUndo` in `src/undo.h:53-60`). -/
structure TxUndo where
  vprevout : List Coin
  deriving DecidableEq, Repr

/-- Undo information for a block (`CBlockUndo` in `src/undo.h:63-69`). -/
structure BlockUndo where
  vtxundo : List TxUndo
  deriving DecidableEq, Repr

/-- Position of a record inside a numbered flat file (`FlatFilePos` in `src/flatfile.h:14-35`). -/
structure FlatFilePos where
  nFile : Int32 := -1
  nPos : UInt64 := 0
  deriving DecidableEq, Repr

/-- Null check for `FlatFilePos` (`FlatFilePos::IsNull` in `src/flatfile.h:32`). -/
def FlatFilePos.isNull (p : FlatFilePos) : Bool :=
  p.nFile == (-1 : Int32)

/-- Non-negative `nFile` invariant required for lossless `FlatFilePos` roundtrip. -/
def FlatFilePos.WellFormed (p : FlatFilePos) : Prop :=
  0 ≤ p.nFile.toInt

/-- On-disk block index entry (`CDiskBlockIndex` in `src/chain.h:321-380`). -/
structure DiskBlockIndex where
  nHeight : Int32
  nStatus : UInt32
  nTx : UInt32
  nFile : Int32 := 0
  nDataPos : UInt64 := 0
  nUndoPos : UInt64 := 0
  header : ConsensusSer.BlockHeader
  deriving DecidableEq, Repr

/-- Well-formedness of `DiskBlockIndex` for lossless roundtrip serialization. -/
def DiskBlockIndex.WellFormed (idx : DiskBlockIndex) : Prop :=
  0 ≤ idx.nHeight.toInt ∧
  ((idx.nStatus &&& BLOCK_HAVE_MASK) != 0 → 0 ≤ idx.nFile.toInt) ∧
  ((idx.nStatus &&& BLOCK_HAVE_MASK) == 0 → idx.nFile = 0) ∧
  ((idx.nStatus &&& BLOCK_HAVE_DATA) == 0 → idx.nDataPos = 0) ∧
  ((idx.nStatus &&& BLOCK_HAVE_UNDO) == 0 → idx.nUndoPos = 0) ∧
  idx.header.WellFormed

/-! ### Auxiliary 32-bit VarInt roundtrip, canonical, and range theorems -/

private theorem readVarIntLoop_writeVarIntPrefix_gen (maxVal : Nat) (m : Nat) (rest : List UInt8)
    (hm : m < maxVal) :
    ConsensusSer.readVarIntLoop maxVal 0 (ConsensusSer.writeVarIntPrefix m ++ rest) =
      ConsensusSer.readVarIntLoop maxVal (m + 1) rest := by
  induction m using Nat.strongRecOn generalizing rest with
  | ind m ih =>
    unfold ConsensusSer.writeVarIntPrefix
    by_cases hle : m ≤ 0x7f
    · rw [ite_eq_left hle]
      simp only [List.singleton_append, ConsensusSer.readVarIntLoop]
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
      simp only [ConsensusSer.readVarIntLoop]
      have hdiv : ¬ (m / 128 > maxVal / 128) := by omega
      have hb : (UInt8.ofNat (m % 128 + 128)).toNat = m % 128 + 128 := by
        simp [UInt8.toNat_ofNat']; omega
      have hge : (UInt8.ofNat (m % 128 + 128)).toNat ≥ 128 := by omega
      have hrecomb : m / 128 * 128 + (UInt8.ofNat (m % 128 + 128)).toNat % 128 = m := by
        rw [hb]; omega
      have hne : (m == maxVal) = false := by simp; omega
      simp only [hdiv, ↓reduceIte, hge, hrecomb, hne, Bool.false_eq_true]

theorem readVarIntLoop_writeVarIntNat_gen (maxVal : Nat) (n : Nat) (rest : List UInt8)
    (hn : n ≤ maxVal) :
    ConsensusSer.readVarIntLoop maxVal 0 (ConsensusSer.writeVarIntNat n ++ rest) =
      some (UInt64.ofNat n, rest) := by
  unfold ConsensusSer.writeVarIntNat
  by_cases hle : n ≤ 0x7f
  · rw [ite_eq_left hle]
    simp only [List.singleton_append, ConsensusSer.readVarIntLoop]
    have h0 : ¬ (0 > maxVal / 128) := by omega
    have hb : (UInt8.ofNat (n % 128)).toNat = n := by
      simp [UInt8.toNat_ofNat']; omega
    have hlt : ¬ ((UInt8.ofNat (n % 128)).toNat ≥ 128) := by omega
    have hmod : (UInt8.ofNat (n % 128)).toNat % 128 = n := by omega
    simp only [h0, ↓reduceIte, hlt, hmod, Nat.zero_mul, Nat.zero_add]
  · rw [ite_eq_right hle, List.append_assoc, List.singleton_append]
    have hm : n / 128 - 1 < maxVal := by omega
    rw [readVarIntLoop_writeVarIntPrefix_gen maxVal (n / 128 - 1) _ hm]
    have hsucc : n / 128 - 1 + 1 = n / 128 := by omega
    rw [hsucc]
    simp only [ConsensusSer.readVarIntLoop]
    have hdiv : ¬ (n / 128 > maxVal / 128) := by omega
    have hb : (UInt8.ofNat (n % 128)).toNat = n % 128 := by
      simp [UInt8.toNat_ofNat']; omega
    have hlt : ¬ ((UInt8.ofNat (n % 128)).toNat ≥ 128) := by omega
    have hrecomb : n / 128 * 128 + (UInt8.ofNat (n % 128)).toNat % 128 = n := by
      rw [hb]; omega
    simp only [hdiv, ↓reduceIte, hlt, hrecomb]

private def prefixForAccUtxo (acc : Nat) : List UInt8 :=
  if acc = 0 then [] else ConsensusSer.writeVarIntPrefix (acc - 1)

theorem readVarIntLoop_le_max_gen (maxVal : Nat) (hmax : maxVal < 2 ^ 64)
    (hmod : maxVal % 128 = 127)
    (bs : List UInt8) (acc : Nat) (n : UInt64) (rest : List UInt8)
    (h : ConsensusSer.readVarIntLoop maxVal acc bs = some (n, rest)) :
    n.toNat ≤ maxVal := by
  induction bs generalizing acc with
  | nil => simp [ConsensusSer.readVarIntLoop] at h
  | cons chData bs' ih =>
    simp only [ConsensusSer.readVarIntLoop] at h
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

private theorem readVarIntLoop_canonical_gen (maxVal : Nat) (hmax : maxVal < 2 ^ 64)
    (hmod : maxVal % 128 = 127)
    (bs : List UInt8) (acc : Nat) (n : UInt64) (rest : List UInt8)
    (h : ConsensusSer.readVarIntLoop maxVal acc bs = some (n, rest)) :
    prefixForAccUtxo acc ++ bs = ConsensusSer.writeVarIntNat n.toNat ++ rest := by
  induction bs generalizing acc with
  | nil => simp [ConsensusSer.readVarIntLoop] at h
  | cons chData bs' ih =>
    simp only [ConsensusSer.readVarIntLoop] at h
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
          unfold prefixForAccUtxo
          have hpos : acc * 128 + chData.toNat % 128 + 1 ≠ 0 := by omega
          simp only [hpos, ↓reduceIte, Nat.add_sub_cancel]
          by_cases hacc : acc = 0
          · subst hacc
            simp only [↓reduceIte, List.nil_append, Nat.zero_mul, Nat.zero_add]
            have hpre : ConsensusSer.writeVarIntPrefix (chData.toNat % 128) = [chData] := by
              rw [ConsensusSer.writeVarIntPrefix]
              have hle7f : chData.toNat % 128 ≤ 0x7f := by omega
              have hbyte0 : UInt8.ofNat (chData.toNat % 128 % 128 + 128) = chData := by
                apply UInt8.toNat_inj.mp; simp [UInt8.toNat_ofNat']; omega
              simp only [hle7f, ↓reduceIte, hbyte0]
            rw [hpre, List.singleton_append]
          · simp only [hacc, ↓reduceIte]
            have hpre : ConsensusSer.writeVarIntPrefix (acc * 128 + chData.toNat % 128) =
                ConsensusSer.writeVarIntPrefix (acc - 1) ++ [chData] := by
              rw [ConsensusSer.writeVarIntPrefix]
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
        unfold prefixForAccUtxo ConsensusSer.writeVarIntNat
        by_cases hacc : acc = 0
        · subst hacc
          have hle7f : 0 * 128 + chData.toNat % 128 ≤ 0x7f := by omega
          simp only [↓reduceIte, hle7f, List.nil_append, List.singleton_append, hbyte]
        · have hgt7f : ¬ (acc * 128 + chData.toNat % 128 ≤ 0x7f) := by omega
          have hdiv : (acc * 128 + chData.toNat % 128) / 128 - 1 = acc - 1 := by omega
          simp only [hacc, hgt7f, ↓reduceIte, hdiv, hbyte, List.append_assoc, List.singleton_append]

/-- Every `UInt32` round-trips cleanly through `writeVarIntU32` / `readVarIntU32`. -/
theorem varIntU32_roundtrip (n : UInt32) (rest : List UInt8) :
    readVarIntU32 (writeVarIntU32 n ++ rest) = some (n, rest) := by
  unfold readVarIntU32 writeVarIntU32
  have hn : n.toNat ≤ VARINT_U32_MAX := by
    have := n.toNat_lt
    unfold VARINT_U32_MAX
    omega
  rw [readVarIntLoop_writeVarIntNat_gen VARINT_U32_MAX n.toNat rest hn]
  simp only [Option.bind_eq_bind, Option.bind_some]
  congr 2
  apply UInt32.toNat_inj.mp
  simp

/-- Canonical encoding uniqueness for `readVarIntU32`. -/
theorem varIntU32_canonical (bs : List UInt8) (n : UInt32) (rest : List UInt8)
    (h : readVarIntU32 bs = some (n, rest)) :
    bs = writeVarIntU32 n ++ rest := by
  unfold readVarIntU32 at h
  cases hloop : ConsensusSer.readVarIntLoop VARINT_U32_MAX 0 bs with
  | none => simp [hloop] at h
  | some p =>
    rcases p with ⟨v, rest'⟩
    simp only [hloop, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hle := readVarIntLoop_le_max_gen VARINT_U32_MAX
      (by unfold VARINT_U32_MAX; omega) (by unfold VARINT_U32_MAX; omega) bs 0 v rest' hloop
    have hcan := readVarIntLoop_canonical_gen VARINT_U32_MAX
      (by unfold VARINT_U32_MAX; omega) (by unfold VARINT_U32_MAX; omega) bs 0 v rest' hloop
    have hv : v.toUInt32.toNat = v.toNat := by
      simp only [UInt64.toNat_toUInt32]
      unfold VARINT_U32_MAX at hle
      omega
    simpa [prefixForAccUtxo, writeVarIntU32, hv] using hcan

private theorem int32_toUInt32_toNat_le_of_nonneg (n : Int32) (h : 0 ≤ n.toInt) :
    n.toUInt32.toNat ≤ VARINT_I32_NONNEG_MAX := by
  have hlt := n.toUInt32.toNat_lt
  have hbv : n.toInt = n.toBitVec.toInt := rfl
  have hnat : n.toUInt32.toNat = n.toBitVec.toNat := rfl
  rw [hbv, BitVec.toInt_eq_toNat_cond] at h
  rw [hnat]
  unfold VARINT_I32_NONNEG_MAX
  split at h <;> omega

private theorem uint32_toInt32_nonneg_of_lt (u : UInt32) (h : u.toNat < 2 ^ 31) :
    0 ≤ u.toInt32.toInt := by
  have hbv : u.toInt32.toInt = u.toBitVec.toInt := rfl
  have hnat : u.toNat = u.toBitVec.toNat := rfl
  rw [hbv, BitVec.toInt_eq_toNat_cond]
  rw [hnat] at h
  split <;> omega

/-- Every non-negative `Int32` round-trips cleanly through `writeVarIntInt32NonNeg` / `readVarIntInt32NonNeg`. -/
theorem varIntInt32NonNeg_roundtrip (n : Int32) (rest : List UInt8) (h : 0 ≤ n.toInt) :
    readVarIntInt32NonNeg (writeVarIntInt32NonNeg n ++ rest) = some (n, rest) := by
  unfold readVarIntInt32NonNeg writeVarIntInt32NonNeg
  have hnotlt : ¬ (n.toInt < 0) := by omega
  simp only [hnotlt, ↓reduceIte]
  have hn := int32_toUInt32_toNat_le_of_nonneg n h
  rw [readVarIntLoop_writeVarIntNat_gen VARINT_I32_NONNEG_MAX n.toUInt32.toNat rest hn]
  simp only [Option.bind_eq_bind, Option.bind_some]
  congr 2
  have hu32 : (UInt64.ofNat n.toUInt32.toNat).toUInt32 = n.toUInt32 := by
    apply UInt32.toNat_inj.mp
    simp
  rw [hu32, Int32.toInt32_toUInt32]

/-- Every value decoded by `readVarIntInt32NonNeg` is non-negative (`0 ≤ n.toInt`). -/
theorem varIntInt32NonNeg_nonneg (bs : List UInt8) (n : Int32) (rest : List UInt8)
    (h : readVarIntInt32NonNeg bs = some (n, rest)) :
    0 ≤ n.toInt := by
  unfold readVarIntInt32NonNeg at h
  cases hloop : ConsensusSer.readVarIntLoop VARINT_I32_NONNEG_MAX 0 bs with
  | none => simp [hloop] at h
  | some p =>
    rcases p with ⟨v, rest'⟩
    simp only [hloop, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hle := readVarIntLoop_le_max_gen VARINT_I32_NONNEG_MAX
      (by unfold VARINT_I32_NONNEG_MAX; omega) (by unfold VARINT_I32_NONNEG_MAX; omega) bs 0 v rest' hloop
    have hlt : v.toUInt32.toNat < 2 ^ 31 := by
      simp only [UInt64.toNat_toUInt32]
      unfold VARINT_I32_NONNEG_MAX at hle
      omega
    exact uint32_toInt32_nonneg_of_lt v.toUInt32 hlt

/-- Canonical encoding uniqueness for `readVarIntInt32NonNeg`. -/
theorem varIntInt32NonNeg_canonical (bs : List UInt8) (n : Int32) (rest : List UInt8)
    (h : readVarIntInt32NonNeg bs = some (n, rest)) :
    bs = writeVarIntInt32NonNeg n ++ rest := by
  have hnn := varIntInt32NonNeg_nonneg bs n rest h
  unfold readVarIntInt32NonNeg at h
  cases hloop : ConsensusSer.readVarIntLoop VARINT_I32_NONNEG_MAX 0 bs with
  | none => simp [hloop] at h
  | some p =>
    rcases p with ⟨v, rest'⟩
    simp only [hloop, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hle := readVarIntLoop_le_max_gen VARINT_I32_NONNEG_MAX
      (by unfold VARINT_I32_NONNEG_MAX; omega) (by unfold VARINT_I32_NONNEG_MAX; omega) bs 0 v rest' hloop
    have hcan := readVarIntLoop_canonical_gen VARINT_I32_NONNEG_MAX
      (by unfold VARINT_I32_NONNEG_MAX; omega) (by unfold VARINT_I32_NONNEG_MAX; omega) bs 0 v rest' hloop
    have hnotlt : ¬ (v.toUInt32.toInt32.toInt < 0) := by omega
    have hv : v.toNat % 4294967296 = v.toNat := by
      unfold VARINT_I32_NONNEG_MAX at hle
      omega
    simpa [prefixForAccUtxo, writeVarIntInt32NonNeg, hnotlt, hv] using hcan

end UtxoSer
