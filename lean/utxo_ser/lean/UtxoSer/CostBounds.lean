import UtxoSer.Types
import UtxoSer.Amount
import UtxoSer.Script
import UtxoSer.Undo
import UtxoSer.DiskIndex
import ConsensusSer.VarInt
import ConsensusSer.BlockSer
import ConsensusSer.CostBounds

namespace UtxoSer

/-! ### Exported wire & compression size constants (`lean-cost-bounds-v1`) -/

/-- Maximum serialized wire byte length of a `FlatFilePos` (`5 + 10 = 15`). -/
def FLAT_FILE_POS_MAX_BYTES : Nat := 15

/-- Maximum serialized wire byte length of a well-formed `DiskBlockIndex`
    (`5 + 5 + 5 + 5 + 5 + 10 + 10 + 80 = 125`). -/
def DISK_BLOCK_INDEX_MAX_BYTES : Nat := 125

/-- Maximum serialized wire byte length of a well-formed pruned/headers-only `DiskBlockIndex`
    (`¬BLOCK_HAVE_DATA ∧ ¬BLOCK_HAVE_UNDO`, omitting `nFile`, `nDataPos`, and `nUndoPos`:
    `5 + 5 + 5 + 5 + 80 = 100`). -/
def DISK_BLOCK_INDEX_PRUNED_MAX_BYTES : Nat := 100

/-! ### VarInt wire-length helper bounds -/

private theorem writeVarIntPrefix_length_le :
    ∀ k m : Nat, m < 128 ^ (k + 1) → (ConsensusSer.writeVarIntPrefix m).length ≤ k + 1
  | 0, m, hm => by
    unfold ConsensusSer.writeVarIntPrefix
    have hle : m ≤ 0x7f := by omega
    simp [hle]
  | k + 1, m, hm => by
    unfold ConsensusSer.writeVarIntPrefix
    by_cases hle : m ≤ 0x7f
    · simp [hle]
    · simp only [hle, ↓reduceIte, List.length_append, List.length_singleton]
      have hlt : m / 128 - 1 < 128 ^ (k + 1) := by
        have hpow : 128 ^ (k + 2) = 128 ^ (k + 1) * 128 := Nat.pow_succ _ _
        omega
      have ih := writeVarIntPrefix_length_le k (m / 128 - 1) hlt
      omega

/-- Any natural number `< 128 ^ (k + 1)` encodes in at most `k + 1` VarInt bytes. -/
theorem writeVarIntNat_length_le (k n : Nat) (hn : n < 128 ^ (k + 1)) :
    (ConsensusSer.writeVarIntNat n).length ≤ k + 1 := by
  unfold ConsensusSer.writeVarIntNat
  by_cases hle : n ≤ 0x7f
  · simp [hle]
  · simp only [hle, ↓reduceIte, List.length_append, List.length_singleton]
    cases k with
    | zero =>
      exfalso
      have : 128 ^ 1 = 128 := by decide
      omega
    | succ k' =>
      have hlt : n / 128 - 1 < 128 ^ (k' + 1) := by
        have hpow : 128 ^ (k' + 2) = 128 ^ (k' + 1) * 128 := Nat.pow_succ _ _
        omega
      have hpre := writeVarIntPrefix_length_le k' (n / 128 - 1) hlt
      omega

/-- Every `UInt32` VarInt encoding fits in at most 5 bytes (`2^32 < 128^5`). -/
theorem writeVarIntU32_length_le_5 (n : UInt32) :
    (writeVarIntU32 n).length ≤ 5 := by
  unfold writeVarIntU32
  have hn : n.toNat < 128 ^ 5 := by
    have hlt := n.toNat_lt
    omega
  exact writeVarIntNat_length_le 4 n.toNat hn

/-- Every `Int32` `NONNEGATIVE_SIGNED` VarInt encoding fits in at most 5 bytes. -/
theorem writeVarIntInt32NonNeg_length_le_5 (n : Int32) :
    (writeVarIntInt32NonNeg n).length ≤ 5 := by
  unfold writeVarIntInt32NonNeg
  split
  · simp
  · have hn : n.toUInt32.toNat < 128 ^ 5 := by
      have hlt := n.toUInt32.toNat_lt
      omega
    exact writeVarIntNat_length_le 4 n.toUInt32.toNat hn

/-! ### Amount compression wire-size bound -/

/-- Any compressed 64-bit amount VarInt encoding fits in at most 10 bytes. -/
theorem compressedAmount_varint_le_10 (n : UInt64) :
    (ConsensusSer.writeVarIntDefault (compressAmountU64 n)).length ≤ 10 :=
  ConsensusSer.varIntDefault_max_10_bytes (compressAmountU64 n)

/-- `serializeCompressedAmount` produces at most 10 bytes for any `CAmount`. -/
theorem serializeCompressedAmount_le_10 (val : Int) :
    (serializeCompressedAmount val).length ≤ 10 :=
  compressedAmount_varint_le_10 (Int64.ofInt val).toUInt64

/-! ### Script compression exact sizes & worst-case wire bound -/

private theorem isToKeyID_lengths {script keyHash : List UInt8}
    (h : isToKeyID script = some keyHash) :
    script.length = 25 ∧ keyHash.length = 20 := by
  unfold isToKeyID at h
  split at h
  · next hcond =>
    cases h
    have hlen : script.length = 25 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact hcond.1.1.1.1.1
    refine ⟨hlen, ?_⟩
    simp [hlen]
  · cases h

private theorem isToScriptID_lengths {script scriptHash : List UInt8}
    (h : isToScriptID script = some scriptHash) :
    script.length = 23 ∧ scriptHash.length = 20 := by
  unfold isToScriptID at h
  split at h
  · next hcond =>
    cases h
    have hlen : script.length = 23 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact hcond.1.1.1
    refine ⟨hlen, ?_⟩
    simp [hlen]
  · cases h

private theorem isToCompressedPubKey_lengths {script xBytes : List UInt8} {tag : Nat}
    (h : isToCompressedPubKey script = some (tag, xBytes)) :
    script.length = 35 ∧ xBytes.length = 32 := by
  unfold isToCompressedPubKey at h
  split at h
  · next hcond =>
    cases h
    have hlen : script.length = 35 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact hcond.1.1.1
    refine ⟨hlen, ?_⟩
    simp [hlen]
  · cases h

private theorem isToUncompressedPubKey_lengths {codec : PubKeyCodec} {script xBytes : List UInt8}
    {tag : Nat} (h : isToUncompressedPubKey codec script = some (tag, xBytes)) :
    script.length = 67 ∧ xBytes.length = 32 := by
  unfold isToUncompressedPubKey at h
  split at h
  · next hcond =>
    dsimp only at h
    split at h
    · cases h
      have hlen : script.length = 67 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.1.1.1
      refine ⟨hlen, ?_⟩
      simp [hlen]
    · cases h
  · cases h

/-- Exact compressed wire size of any P2PKH script (`1 + 20 = 21` bytes). -/
theorem compressedScript_p2pkh_exact_21 (codec : PubKeyCodec) (script keyHash : List UInt8)
    (h : isToKeyID script = some keyHash) :
    (serializeCompressedScriptWith codec script).length = 21 := by
  have hlen := (isToKeyID_lengths h).2
  unfold serializeCompressedScriptWith compressScriptWith
  rw [h]
  simp [hlen]

/-- Exact compressed wire size of any P2SH script (`1 + 20 = 21` bytes). -/
theorem compressedScript_p2sh_exact_21 (codec : PubKeyCodec) (script scriptHash : List UInt8)
    (h : isToScriptID script = some scriptHash) :
    (serializeCompressedScriptWith codec script).length = 21 := by
  have ⟨hslen, hlen⟩ := isToScriptID_lengths h
  have hnotKey : isToKeyID script = none := by
    unfold isToKeyID
    simp [hslen]
  unfold serializeCompressedScriptWith compressScriptWith
  rw [hnotKey, h]
  simp [hlen]

/-- Exact compressed wire size of any compressed or valid uncompressed P2PK script (`1 + 32 = 33` bytes). -/
theorem compressedScript_p2pk_exact_33 (codec : PubKeyCodec) (script : List UInt8)
    (tag : Nat) (xBytes : List UInt8)
    (h : isToCompressedPubKey script = some (tag, xBytes) ∨
         isToUncompressedPubKey codec script = some (tag, xBytes)) :
    (serializeCompressedScriptWith codec script).length = 33 := by
  rcases h with hcomp | huncomp
  · have ⟨hslen, hlen⟩ := isToCompressedPubKey_lengths hcomp
    have hnotKey : isToKeyID script = none := by unfold isToKeyID; simp [hslen]
    have hnotScript : isToScriptID script = none := by unfold isToScriptID; simp [hslen]
    unfold serializeCompressedScriptWith compressScriptWith
    rw [hnotKey, hnotScript, hcomp]
    simp [hlen]
  · have ⟨hslen, hlen⟩ := isToUncompressedPubKey_lengths huncomp
    have hnotKey : isToKeyID script = none := by unfold isToKeyID; simp [hslen]
    have hnotScript : isToScriptID script = none := by unfold isToScriptID; simp [hslen]
    have hnotComp : isToCompressedPubKey script = none := by unfold isToCompressedPubKey; simp [hslen]
    unfold serializeCompressedScriptWith compressScriptWith
    rw [hnotKey, hnotScript, hnotComp, huncomp]
    simp [hlen]

/-- Constructive template corollary: every 25-byte P2PKH script compresses to exactly 21 bytes. -/
theorem compressedScript_p2pkh_template_exact_21 (codec : PubKeyCodec) (keyHash : List UInt8)
    (h : keyHash.length = 20) :
    (serializeCompressedScriptWith codec
      ([OP_DUP, OP_HASH160, 20] ++ keyHash ++ [OP_EQUALVERIFY, OP_CHECKSIG])).length = 21 := by
  apply compressedScript_p2pkh_exact_21 codec _ keyHash
  unfold isToKeyID
  simp [h]

/-- Constructive template corollary: every 23-byte P2SH script compresses to exactly 21 bytes. -/
theorem compressedScript_p2sh_template_exact_21 (codec : PubKeyCodec) (scriptHash : List UInt8)
    (h : scriptHash.length = 20) :
    (serializeCompressedScriptWith codec
      ([OP_HASH160, 20] ++ scriptHash ++ [OP_EQUAL])).length = 21 := by
  apply compressedScript_p2sh_exact_21 codec _ scriptHash
  unfold isToScriptID
  simp [h]

/-- Every script with `s.length ≤ MAX_SCRIPT_SIZE` serializes to at most `3 + s.length` bytes
    (and hence at most `10003` bytes). -/
theorem compressedScript_wire_le (codec : PubKeyCodec) (s : List UInt8)
    (hs : s.length ≤ MAX_SCRIPT_SIZE) :
    (serializeCompressedScriptWith codec s).length ≤ 3 + s.length := by
  unfold serializeCompressedScriptWith compressScriptWith
  cases hk : isToKeyID s with
  | some kh =>
    have ⟨hslen, hlen⟩ := isToKeyID_lengths hk
    simp only [List.length_cons]
    omega
  | none =>
    cases hsh : isToScriptID s with
    | some sh =>
      have ⟨hslen, hlen⟩ := isToScriptID_lengths hsh
      simp only [List.length_cons]
      omega
    | none =>
      cases hcp : isToCompressedPubKey s with
      | some p =>
        rcases p with ⟨tag, xb⟩
        have ⟨hslen, hlen⟩ := isToCompressedPubKey_lengths hcp
        simp only [List.length_cons]
        omega
      | none =>
        cases hup : isToUncompressedPubKey codec s with
        | some p =>
          rcases p with ⟨tag, xb⟩
          have ⟨hslen, hlen⟩ := isToUncompressedPubKey_lengths hup
          simp only [List.length_cons]
          omega
        | none =>
          simp only [List.length_append]
          unfold writeVarIntU32
          have hval : (UInt32.ofNat (s.length + N_SPECIAL_SCRIPTS)).toNat < 128 ^ 3 := by
            rw [UInt32.toNat_ofNat']
            unfold MAX_SCRIPT_SIZE N_SPECIAL_SCRIPTS at *
            omega
          have hvi := writeVarIntNat_length_le 2 _ hval
          omega

/-- Worst-case wire byte bound for any script within `MAX_SCRIPT_SIZE` (`≤ 10003` bytes). -/
theorem compressedScript_wire_max_bytes (codec : PubKeyCodec) (s : List UInt8)
    (hs : s.length ≤ MAX_SCRIPT_SIZE) :
    (serializeCompressedScriptWith codec s).length ≤ 10003 := by
  have h := compressedScript_wire_le codec s hs
  unfold MAX_SCRIPT_SIZE at hs
  omega

/-! ### `Coin`, `FlatFilePos`, and `DiskBlockIndex` worst-case wire bounds -/

/-- Every well-formed `Coin` (`scriptPubKey.length ≤ MAX_SCRIPT_SIZE`) serializes to at most
    `5 + 10 + 10003 = 10018` bytes. -/
theorem coin_wire_max_bytes_bound (codec : PubKeyCodec) (c : Coin)
    (hwf : c.WellFormed) :
    (serializeCoinWith codec c).length ≤ 10018 := by
  unfold serializeCoinWith serializeTxOutCompressionWith
  simp only [List.length_append]
  have hcode := writeVarIntU32_length_le_5 (coinCode c.nHeight c.fCoinBase)
  have hamt := serializeCompressedAmount_le_10 c.out.nValue
  have hscr := compressedScript_wire_max_bytes codec c.out.scriptPubKey hwf.2.2.2
  omega

/-- Every P2PKH `Coin` serializes to at most `5 + 10 + 21 = 36` bytes. -/
theorem coin_wire_p2pkh_le_36 (codec : PubKeyCodec) (c : Coin) (keyHash : List UInt8)
    (hp2pkh : isToKeyID c.out.scriptPubKey = some keyHash) :
    (serializeCoinWith codec c).length ≤ 36 := by
  unfold serializeCoinWith serializeTxOutCompressionWith
  simp only [List.length_append]
  have hcode := writeVarIntU32_length_le_5 (coinCode c.nHeight c.fCoinBase)
  have hamt := serializeCompressedAmount_le_10 c.out.nValue
  have hscr := compressedScript_p2pkh_exact_21 codec c.out.scriptPubKey keyHash hp2pkh
  omega

/-- Every P2SH `Coin` serializes to at most `5 + 10 + 21 = 36` bytes. -/
theorem coin_wire_p2sh_le_36 (codec : PubKeyCodec) (c : Coin) (scriptHash : List UInt8)
    (hp2sh : isToScriptID c.out.scriptPubKey = some scriptHash) :
    (serializeCoinWith codec c).length ≤ 36 := by
  unfold serializeCoinWith serializeTxOutCompressionWith
  simp only [List.length_append]
  have hcode := writeVarIntU32_length_le_5 (coinCode c.nHeight c.fCoinBase)
  have hamt := serializeCompressedAmount_le_10 c.out.nValue
  have hscr := compressedScript_p2sh_exact_21 codec c.out.scriptPubKey scriptHash hp2sh
  omega

/-- Every `FlatFilePos` serializes to at most `5 + 10 = 15` bytes. -/
theorem flatFilePos_wire_le_15 (p : FlatFilePos) :
    (serializeFlatFilePos p).length ≤ 15 := by
  unfold serializeFlatFilePos
  simp only [List.length_append]
  have hfile := writeVarIntInt32NonNeg_length_le_5 p.nFile
  have hpos := ConsensusSer.varIntDefault_max_10_bytes p.nPos
  omega

/-- Every well-formed `DiskBlockIndex` serializes to at most
    `5 + 5 + 5 + 5 + 5 + 10 + 10 + 80 = 125` bytes. -/
theorem diskBlockIndex_wire_le_125 (idx : DiskBlockIndex) (hwf : idx.WellFormed) :
    (serializeDiskBlockIndex idx).length ≤ 125 := by
  unfold serializeDiskBlockIndex
  simp only [List.length_append]
  have hver := writeVarIntInt32NonNeg_length_le_5 DISK_BLOCK_INDEX_DUMMY_VERSION
  have hht := writeVarIntInt32NonNeg_length_le_5 idx.nHeight
  have hst := writeVarIntU32_length_le_5 idx.nStatus
  have htx := writeVarIntU32_length_le_5 idx.nTx
  have hfile :
      (if ((idx.nStatus &&& BLOCK_HAVE_DATA) != 0 || (idx.nStatus &&& BLOCK_HAVE_UNDO) != 0) then
        writeVarIntInt32NonNeg idx.nFile
      else []).length ≤ 5 := by
    split
    · exact writeVarIntInt32NonNeg_length_le_5 idx.nFile
    · simp
  have hdata :
      (if (idx.nStatus &&& BLOCK_HAVE_DATA) != 0 then
        ConsensusSer.writeVarIntDefault idx.nDataPos
      else []).length ≤ 10 := by
    split
    · exact ConsensusSer.varIntDefault_max_10_bytes idx.nDataPos
    · simp
  have hundo :
      (if (idx.nStatus &&& BLOCK_HAVE_UNDO) != 0 then
        ConsensusSer.writeVarIntDefault idx.nUndoPos
      else []).length ≤ 10 := by
    split
    · exact ConsensusSer.varIntDefault_max_10_bytes idx.nUndoPos
    · simp
  have hhdr : (ConsensusSer.serializeBlockHeader idx.header).length = 80 :=
    ConsensusSer.blockHeader_len_80 idx.header hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2
  omega

/-- Exact arithmetic relation between the pruned/headers-only and full `DiskBlockIndex`
    wire-byte ceilings: omitting the three optional VarInt fields (`nFile ≤ 5`, `nDataPos ≤ 10`,
    `nUndoPos ≤ 10`, totaling `FLAT_FILE_POS_MAX_BYTES + 10 = 25` bytes) yields
    `DISK_BLOCK_INDEX_PRUNED_MAX_BYTES + 25 = DISK_BLOCK_INDEX_MAX_BYTES` (`100 + 25 = 125`)
    and `DISK_BLOCK_INDEX_PRUNED_MAX_BYTES < DISK_BLOCK_INDEX_MAX_BYTES`. -/
theorem diskBlockIndex_pruned_lt_full :
    DISK_BLOCK_INDEX_PRUNED_MAX_BYTES < DISK_BLOCK_INDEX_MAX_BYTES ∧
    DISK_BLOCK_INDEX_PRUNED_MAX_BYTES + (FLAT_FILE_POS_MAX_BYTES + 10) =
      DISK_BLOCK_INDEX_MAX_BYTES := by
  unfold DISK_BLOCK_INDEX_PRUNED_MAX_BYTES FLAT_FILE_POS_MAX_BYTES DISK_BLOCK_INDEX_MAX_BYTES
  omega

private theorem writeVarIntPrefix_length_base (m : Nat) (h : m ≤ 0x7f) :
    (ConsensusSer.writeVarIntPrefix m).length = 1 := by
  rw [ConsensusSer.writeVarIntPrefix]
  simp [h]

private theorem writeVarIntPrefix_length_step (m : Nat) (h : ¬ m ≤ 0x7f) :
    (ConsensusSer.writeVarIntPrefix m).length =
      (ConsensusSer.writeVarIntPrefix (m / 128 - 1)).length + 1 := by
  rw [ConsensusSer.writeVarIntPrefix]
  simp [h]

private theorem writeVarIntNat_length_gt (n : Nat) (h : ¬ n ≤ 0x7f) :
    (ConsensusSer.writeVarIntNat n).length =
      (ConsensusSer.writeVarIntPrefix (n / 128 - 1)).length + 1 := by
  unfold ConsensusSer.writeVarIntNat
  simp [h]

theorem serializeCompressedAmount_tight_10 :
    ∃ val : Int, (serializeCompressedAmount val).length = 10 := by
  refine ⟨-1, ?_⟩
  unfold serializeCompressedAmount ConsensusSer.writeVarIntDefault
  have hv : (compressAmountU64 (Int64.ofInt (-1)).toUInt64).toNat = 18446744073709551603 := by
    decide
  rw [hv, writeVarIntNat_length_gt _ (by omega)]
  repeat rw [writeVarIntPrefix_length_step _ (by omega)]
  rw [writeVarIntPrefix_length_base _ (by omega)]

theorem compressedScript_p2pkh_exists :
    ∃ x : PubKeyCodec × List UInt8 × List UInt8, isToKeyID x.2.1 = some x.2.2 :=
  ⟨(secp256k1Codec,
    [OP_DUP, OP_HASH160, 20] ++ List.replicate 20 0 ++ [OP_EQUALVERIFY, OP_CHECKSIG],
    List.replicate 20 0),
    by decide⟩

theorem compressedScript_p2sh_exists :
    ∃ x : PubKeyCodec × List UInt8 × List UInt8, isToScriptID x.2.1 = some x.2.2 :=
  ⟨(secp256k1Codec,
    [OP_HASH160, 20] ++ List.replicate 20 0 ++ [OP_EQUAL],
    List.replicate 20 0),
    by decide⟩

theorem compressedScript_p2pk_exists :
    ∃ x : PubKeyCodec × List UInt8 × Nat × List UInt8,
      isToCompressedPubKey x.2.1 = some (x.2.2.1, x.2.2.2) ∨
      isToUncompressedPubKey x.1 x.2.1 = some (x.2.2.1, x.2.2.2) :=
  ⟨(secp256k1Codec,
    [33, 0x02] ++ List.replicate 32 0 ++ [OP_CHECKSIG],
    2,
    List.replicate 32 0),
    Or.inl (by decide)⟩

theorem flatFilePos_wire_tight_15 :
    ∃ p : FlatFilePos, (serializeFlatFilePos p).length = 15 := by
  refine ⟨{ nFile := Int32.ofInt 0x7fffffff, nPos := UInt64.ofNat 0xffffffffffffffff }, ?_⟩
  unfold serializeFlatFilePos writeVarIntInt32NonNeg ConsensusSer.writeVarIntDefault
  simp only [List.length_append]
  have hneg : ¬ ((Int32.ofInt 0x7fffffff).toInt < 0) := by decide
  have hf : (Int32.ofInt 0x7fffffff).toUInt32.toNat = 2147483647 := by decide
  have hp : (UInt64.ofNat 0xffffffffffffffff).toNat = 18446744073709551615 := by decide
  simp only [hneg, ↓reduceIte, hf, hp]
  have h1 : (ConsensusSer.writeVarIntNat 2147483647).length = 5 := by
    rw [writeVarIntNat_length_gt _ (by omega)]
    repeat rw [writeVarIntPrefix_length_step _ (by omega)]
    rw [writeVarIntPrefix_length_base _ (by omega)]
  have h2 : (ConsensusSer.writeVarIntNat 18446744073709551615).length = 10 := by
    rw [writeVarIntNat_length_gt _ (by omega)]
    repeat rw [writeVarIntPrefix_length_step _ (by omega)]
    rw [writeVarIntPrefix_length_base _ (by omega)]
  omega

theorem compressedScript_p2pkh_exact_21_spec
    (x : PubKeyCodec × List UInt8 × List UInt8) (h : isToKeyID x.2.1 = some x.2.2) :
    (serializeCompressedScriptWith x.1 x.2.1).length = 21 :=
  compressedScript_p2pkh_exact_21 x.1 x.2.1 x.2.2 h

theorem compressedScript_p2sh_exact_21_spec
    (x : PubKeyCodec × List UInt8 × List UInt8) (h : isToScriptID x.2.1 = some x.2.2) :
    (serializeCompressedScriptWith x.1 x.2.1).length = 21 :=
  compressedScript_p2sh_exact_21 x.1 x.2.1 x.2.2 h

theorem compressedScript_p2pk_exact_33_spec
    (x : PubKeyCodec × List UInt8 × Nat × List UInt8)
    (h : isToCompressedPubKey x.2.1 = some (x.2.2.1, x.2.2.2) ∨
         isToUncompressedPubKey x.1 x.2.1 = some (x.2.2.1, x.2.2.2)) :
    (serializeCompressedScriptWith x.1 x.2.1).length = 33 :=
  compressedScript_p2pk_exact_33 x.1 x.2.1 x.2.2.1 x.2.2.2 h

end UtxoSer
