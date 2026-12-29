import MerkleBlock.Types
import Common.Bytes
import Common.CompactSize
import ConsensusSer.TxSer
import ConsensusSer.BlockSer

namespace MerkleBlock

open Bytes
open Common.CompactSize

/-! ### LSB-first bit packing (`BitsToBytes` / `BytesToBits`, `src/merkleblock.cpp:15-31`) -/

/-- Helper packing bits LSB-first starting at bit offset `i` into a single byte. -/
def packByteAux : List Bool → Nat → UInt8
  | [], _ => 0
  | b :: rest, i =>
    let bit : UInt8 := if b then (1 : UInt8) <<< i.toUInt8 else 0
    bit ||| packByteAux rest (i + 1)

/-- Pack up to 8 bits LSB-first into a byte (`bit k` maps to `1 <<< k`). -/
def packByte (chunk : List Bool) : UInt8 :=
  packByteAux chunk 0

/-- Pack a bit sequence into bytes, 8 bits per byte, LSB first, zero-padding any unused
    high bits in the final byte (`BitsToBytes` in `src/merkleblock.cpp:15-22`). -/
def packBits : List Bool → List UInt8
  | [] => []
  | b :: rest => packByte ((b :: rest).take 8) :: packBits ((b :: rest).drop 8)
termination_by bs => bs.length
decreasing_by
  simp
  omega

/-- Unpack one byte into 8 bits, LSB first (`bit k = ((byte &&& (1 <<< k)) != 0)`). -/
def unpackByte (b : UInt8) : List Bool :=
  [ (b &&& 0x01) != 0,
    (b &&& 0x02) != 0,
    (b &&& 0x04) != 0,
    (b &&& 0x08) != 0,
    (b &&& 0x10) != 0,
    (b &&& 0x20) != 0,
    (b &&& 0x40) != 0,
    (b &&& 0x80) != 0 ]

/-- Unpack a byte sequence into `8 * bytes.length` bits, LSB first
    (`BytesToBits` in `src/merkleblock.cpp:24-31`). -/
def unpackBits : List UInt8 → List Bool
  | [] => []
  | b :: rest => unpackByte b ++ unpackBits rest

/-! ### Bit packing / unpacking length and roundtrip theorems -/

theorem unpackByte_length (b : UInt8) : (unpackByte b).length = 8 := rfl

theorem unpackBits_length (bytes : List UInt8) :
    (unpackBits bytes).length = 8 * bytes.length := by
  induction bytes with
  | nil => simp [unpackBits]
  | cons b rest ih =>
    simp only [unpackBits, List.length_append, unpackByte_length, List.length_cons, ih]
    omega

theorem packBits_length (bits : List Bool) :
    (packBits bits).length = ceilDiv8 bits.length := by
  induction hn : bits.length using Nat.strongRecOn generalizing bits with
  | ind n ih =>
    match bits with
    | [] =>
      simp only [List.length_nil] at hn
      subst hn
      simp [packBits, ceilDiv8]
    | b :: rest =>
      rw [packBits]
      simp only [List.length_cons] at hn ⊢
      have hdropLt : ((b :: rest).drop 8).length < n := by
        simp only [List.length_drop, List.length_cons]
        omega
      rw [ih ((b :: rest).drop 8).length hdropLt ((b :: rest).drop 8) rfl]
      unfold ceilDiv8
      simp only [List.length_drop, List.length_cons]
      omega

private theorem getLsbD_mask (b k : UInt8) (j : Nat) :
    ((if (b &&& k) != 0 then k else 0).toBitVec.getLsbD j) =
      (decide ((b &&& k) ≠ 0) && k.toBitVec.getLsbD j) := by
  by_cases h : (b &&& k) = 0
  · simp [h]
  · simp [h]

private theorem decide_and_twoPow_zero (b : UInt8) (i : Nat) (hi : i < 8) :
    decide (b &&& UInt8.ofNat (2 ^ i) = 0) = !b.toBitVec[i] := by
  have hpow : (UInt8.ofNat (2 ^ i)).toBitVec = BitVec.twoPow 8 i := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_twoPow]
    exact UInt8.toNat_ofNat'
  have hiff : (b &&& UInt8.ofNat (2 ^ i) = 0) ↔
      (b.toBitVec &&& BitVec.twoPow 8 i = 0#8) := by
    constructor
    · intro h
      have := congrArg UInt8.toBitVec h
      simpa [hpow] using this
    · intro h
      apply UInt8.eq_of_toBitVec_eq
      simpa [hpow] using h
  cases hget : b.toBitVec[i] with
  | false =>
    simp only [Bool.not_false, decide_eq_true_eq]
    rw [hiff]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_twoPow, BitVec.getLsbD_zero]
    by_cases hij : i = j
    · subst hij
      rw [BitVec.getLsbD_eq_getElem hi, hget]
      simp
    · simp [hij]
  | true =>
    simp only [Bool.not_true, decide_eq_false_iff_not]
    intro heq
    rw [hiff] at heq
    have h0 := congrArg (fun v => v.getLsbD i) heq
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_twoPow, hi, decide_true, Bool.and_true,
      BitVec.getLsbD_zero] at h0
    rw [BitVec.getLsbD_eq_getElem hi, hget] at h0
    cases h0

theorem packByte_unpackByte (b : UInt8) : packByte (unpackByte b) = b := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [packByte, packByteAux, unpackByte, UInt8.toBitVec_or, BitVec.getLsbD_or,
    show ((1 : UInt8) <<< (0 : Nat).toUInt8) = 0x01 from rfl,
    show ((1 : UInt8) <<< (1 : Nat).toUInt8) = 0x02 from rfl,
    show ((1 : UInt8) <<< (2 : Nat).toUInt8) = 0x04 from rfl,
    show ((1 : UInt8) <<< (3 : Nat).toUInt8) = 0x08 from rfl,
    show ((1 : UInt8) <<< (4 : Nat).toUInt8) = 0x10 from rfl,
    show ((1 : UInt8) <<< (5 : Nat).toUInt8) = 0x20 from rfl,
    show ((1 : UInt8) <<< (6 : Nat).toUInt8) = 0x40 from rfl,
    show ((1 : UInt8) <<< (7 : Nat).toUInt8) = 0x80 from rfl,
    getLsbD_mask b _ i]
  match i, hi with
  | 0, _ => simpa using decide_and_twoPow_zero b 0 (by omega)
  | 1, _ => simpa using decide_and_twoPow_zero b 1 (by omega)
  | 2, _ => simpa using decide_and_twoPow_zero b 2 (by omega)
  | 3, _ => simpa using decide_and_twoPow_zero b 3 (by omega)
  | 4, _ => simpa using decide_and_twoPow_zero b 4 (by omega)
  | 5, _ => simpa using decide_and_twoPow_zero b 5 (by omega)
  | 6, _ => simpa using decide_and_twoPow_zero b 6 (by omega)
  | 7, _ => simpa using decide_and_twoPow_zero b 7 (by omega)

/-- Exact byte roundtrip: `BitsToBytes(BytesToBits(bytes)) = bytes`
    (matching `src/test/fuzz/kitchen_sink.cpp:58-59`). -/
theorem packBits_unpackBits (bytes : List UInt8) :
    packBits (unpackBits bytes) = bytes := by
  induction bytes with
  | nil => simp [unpackBits, packBits]
  | cons b rest ih =>
    simp only [unpackBits]
    cases h : unpackByte b ++ unpackBits rest with
    | nil =>
      have hlen := congrArg List.length h
      simp [unpackByte_length] at hlen
    | cons x xs =>
      rw [packBits, ← h]
      have htake : (unpackByte b ++ unpackBits rest).take 8 = unpackByte b :=
        List.take_left' (unpackByte_length b)
      have hdrop : (unpackByte b ++ unpackBits rest).drop 8 = unpackBits rest :=
        List.drop_left' (unpackByte_length b)
      rw [htake, hdrop, packByte_unpackByte, ih]

private theorem unpackByte_packByte_8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    unpackByte (packByte [b0, b1, b2, b3, b4, b5, b6, b7]) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> rfl

private theorem packByteAux_append_false :
    ∀ (xs : List Bool) (k i : Nat),
      packByteAux (xs ++ List.replicate k false) i = packByteAux xs i
  | [], 0, _ => rfl
  | [], k + 1, i => by
    simp only [List.nil_append, List.replicate_succ, packByteAux, Bool.false_eq_true, ↓reduceIte]
    have ih := packByteAux_append_false [] k (i + 1)
    simp only [List.nil_append] at ih
    rw [ih]
    simp [packByteAux]
  | b :: xs, k, i => by
    simp only [List.cons_append, packByteAux]
    rw [packByteAux_append_false xs k (i + 1)]

theorem packByte_pad_false (chunk : List Bool) (k : Nat) :
    packByte (chunk ++ List.replicate k false) = packByte chunk :=
  packByteAux_append_false chunk k 0

theorem unpackByte_packByte (chunk : List Bool) (hlen : chunk.length ≤ 8) :
    unpackByte (packByte chunk) = chunk ++ List.replicate (8 - chunk.length) false := by
  rw [← packByte_pad_false chunk (8 - chunk.length)]
  have h8 : (chunk ++ List.replicate (8 - chunk.length) false).length = 8 := by
    simp; omega
  generalize hp : chunk ++ List.replicate (8 - chunk.length) false = padded at h8 ⊢
  match padded, h8 with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    exact unpackByte_packByte_8 b0 b1 b2 b3 b4 b5 b6 b7

/-- Unpacking packed bits recovers the original bits followed by zero (`false`) padding
    up to the next byte boundary. -/
theorem unpackBits_packBits (bits : List Bool) :
    unpackBits (packBits bits) = bits ++ List.replicate ((8 - bits.length % 8) % 8) false := by
  induction hn : bits.length using Nat.strongRecOn generalizing bits with
  | ind n ih =>
    match bits with
    | [] =>
      simp only [List.length_nil] at hn
      subst hn
      simp [packBits, unpackBits]
    | b :: rest =>
      rw [packBits, unpackBits]
      by_cases hle : (b :: rest).length ≤ 8
      · have htake : (b :: rest).take 8 = b :: rest := List.take_of_length_le hle
        have hdrop : (b :: rest).drop 8 = [] := List.drop_eq_nil_of_le hle
        rw [htake, hdrop, packBits, unpackBits, List.append_nil]
        rw [unpackByte_packByte (b :: rest) hle]
        have hpad : 8 - (b :: rest).length = (8 - n % 8) % 8 := by
          simp only [List.length_cons] at hn hle ⊢
          omega
        rw [hpad]
      · have htakeLen : ((b :: rest).take 8).length = 8 := by
          simp only [List.length_take, List.length_cons] at hle ⊢
          omega
        have hdropLt : ((b :: rest).drop 8).length < n := by
          simp only [List.length_drop, List.length_cons] at hn ⊢
          omega
        rw [unpackByte_packByte ((b :: rest).take 8) (by omega)]
        rw [htakeLen, Nat.sub_self, List.replicate_zero, List.append_nil]
        rw [ih ((b :: rest).drop 8).length hdropLt ((b :: rest).drop 8) rfl]
        rw [← List.append_assoc, List.take_append_drop]
        have hmod : ((b :: rest).drop 8).length % 8 = n % 8 := by
          simp only [List.length_drop, List.length_cons] at hn hle ⊢
          omega
        rw [hmod]

theorem unpackBits_packBits_exact (bits : List Bool) (h : bits.length % 8 = 0) :
    unpackBits (packBits bits) = bits := by
  rw [unpackBits_packBits, h]
  simp

/-! ### Wire serialization (`CPartialMerkleTree` & `CMerkleBlock`, `src/merkleblock.h:92-155`) -/

/-- Serialize a `PartialMerkleTree` matching `CPartialMerkleTree::SERIALIZE_METHODS`
    (`src/merkleblock.h:92-100`):
    `le32(nTransactions) ++ CompactSize(|vHash|) ++ vHash ++ CompactSize(|bytes|) ++ bytes`
    where `bytes = BitsToBytes(vBits)`. -/
def serializePartialMerkleTree (pmt : PartialMerkleTree) : List UInt8 :=
  le32bytes pmt.nTransactions ++
    encode pmt.vHash.length ++
    ConsensusSer.serializeList id pmt.vHash ++
    serBytes (packBits pmt.vBits)

/-- Deserialize a `PartialMerkleTree` matching `CPartialMerkleTree::SERIALIZE_METHODS`
    (`src/merkleblock.h:92-100`), enforcing canonical CompactSize with `MAX_SIZE` range check. -/
def unserializePartialMerkleTree (bs : List UInt8) : Option (PartialMerkleTree × List UInt8) := do
  let (nTransactions, bs) ← ConsensusSer.readUInt32LE bs
  let (nHash, bs) ← Common.CompactSize.readCompactSize bs true
  let (vHash, bs) ← ConsensusSer.readList nHash.toNat (fun s => readBytes s 32) bs
  let (bitBytes, bs) ← ConsensusSer.readVarBytes bs
  some ({ nTransactions, vHash, vBits := unpackBits bitBytes }, bs)

/-- Serialize a `MerkleBlock` matching `CMerkleBlock::SERIALIZE_METHODS`
    (`src/merkleblock.h:155`): 80-byte `CBlockHeader` followed by `CPartialMerkleTree`. -/
def serializeMerkleBlock (mb : MerkleBlock) : List UInt8 :=
  ConsensusSer.serializeBlockHeader mb.header ++ serializePartialMerkleTree mb.txn

/-- Deserialize a `MerkleBlock` matching `CMerkleBlock::SERIALIZE_METHODS`
    (`src/merkleblock.h:155`). -/
def unserializeMerkleBlock (bs : List UInt8) : Option (MerkleBlock × List UInt8) := do
  let (header, bs) ← ConsensusSer.unserializeBlockHeader bs
  let (txn, bs) ← unserializePartialMerkleTree bs
  some ({ header, txn }, bs)

/-! ### Serialization roundtrip theorems -/

/-- Roundtrip for `PartialMerkleTree`: deserializing serialized bytes recovers `nTransactions`,
    `vHash`, and `unpackBits (packBits pmt.vBits)` (which equals `pmt.vBits` up to 0-7 zero
    padding bits in the final byte). -/
theorem partialMerkleTree_roundtrip (pmt : PartialMerkleTree) (rest : List UInt8)
    (hwf : pmt.WellFormed) :
    unserializePartialMerkleTree (serializePartialMerkleTree pmt ++ rest) =
      some ({ pmt with vBits := unpackBits (packBits pmt.vBits) }, rest) := by
  rcases hwf with ⟨hhLen, hh32, hbLen⟩
  unfold serializePartialMerkleTree unserializePartialMerkleTree
  simp only [List.append_assoc]
  rw [ConsensusSer.readUInt32LE_le32bytes]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readCompactSize_encode pmt.vHash.length _ hhLen]
  simp only [Option.bind_some]
  have hnat : (UInt64.ofNat pmt.vHash.length).toNat = pmt.vHash.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold MAX_SIZE ConsensusSer.MAX_SIZE at hhLen; omega)
  rw [hnat]
  have hreadHash :
      ∀ (h : List UInt8) (r : List UInt8), h.length = 32 → readBytes (id h ++ r) 32 = some (h, r) := by
    intro h r hl
    simp only [id_eq]
    rw [← hl, ConsensusSer.readBytes_append]
  rw [ConsensusSer.readList_serializeList hreadHash pmt.vHash _ hh32]
  simp only [Option.bind_some]
  have hpackLen : (packBits pmt.vBits).length ≤ ConsensusSer.MAX_SIZE := by
    rw [packBits_length]
    exact hbLen
  rw [ConsensusSer.readVarBytes_serBytes (packBits pmt.vBits) rest hpackLen]
  simp

/-- Exact roundtrip for `PartialMerkleTree` when `vBits` is byte-aligned (`vBits.length % 8 = 0`). -/
theorem partialMerkleTree_roundtrip_aligned (pmt : PartialMerkleTree) (rest : List UInt8)
    (hwf : pmt.WellFormed) (halign : pmt.vBits.length % 8 = 0) :
    unserializePartialMerkleTree (serializePartialMerkleTree pmt ++ rest) = some (pmt, rest) := by
  rw [partialMerkleTree_roundtrip pmt rest hwf, unpackBits_packBits_exact pmt.vBits halign]

/-- Roundtrip for `MerkleBlock`. -/
theorem merkleBlock_roundtrip (mb : MerkleBlock) (rest : List UInt8)
    (hwf : mb.WellFormed) :
    unserializeMerkleBlock (serializeMerkleBlock mb ++ rest) =
      some ({ mb with txn := { mb.txn with vBits := unpackBits (packBits mb.txn.vBits) } }, rest) := by
  rcases hwf with ⟨⟨hp, hm⟩, htxn⟩
  unfold serializeMerkleBlock unserializeMerkleBlock
  rw [List.append_assoc, ConsensusSer.blockHeader_roundtrip mb.header _ hp hm]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [partialMerkleTree_roundtrip mb.txn rest htxn]
  simp

end MerkleBlock
