import ConsensusSer
import CmpctBlock

namespace CmpctBlock

/-! ### `CmpctBlock.BlockHeader` <-> `ConsensusSer.BlockHeader` Bridge -/

/-- Convert a `CmpctBlock.BlockHeader` into a wire-level `ConsensusSer.BlockHeader`. -/
def toSerHeader (h : CmpctBlock.BlockHeader) : ConsensusSer.BlockHeader :=
  { version := h.nVersion.toInt32
    prevBlock := h.hashPrevBlock
    merkleRoot := h.hashMerkleRoot
    time := h.nTime
    bits := h.nBits
    nonce := h.nNonce }

/-- Convert a wire-level `ConsensusSer.BlockHeader` into a `CmpctBlock.BlockHeader`. -/
def fromSerHeader (sh : ConsensusSer.BlockHeader) : CmpctBlock.BlockHeader :=
  { nVersion := sh.version.toUInt32
    hashPrevBlock := sh.prevBlock
    hashMerkleRoot := sh.merkleRoot
    nTime := sh.time
    nBits := sh.bits
    nNonce := sh.nonce }

private theorem fixBytes32_eq_self (bs : List UInt8) (hlen : bs.length = 32) :
    fixBytes32 bs = bs := by
  unfold fixBytes32
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- Roundtrip: converting `CmpctBlock.BlockHeader` -> `ConsensusSer.BlockHeader` -> `CmpctBlock.BlockHeader`
    is the identity (in particular on any header with 32-byte hashes). -/
theorem fromSerHeader_toSerHeader (h : CmpctBlock.BlockHeader) :
    fromSerHeader (toSerHeader h) = h := by
  cases h
  simp [fromSerHeader, toSerHeader, UInt32.toUInt32_toInt32]

/-- Roundtrip: converting `ConsensusSer.BlockHeader` -> `CmpctBlock.BlockHeader` -> `ConsensusSer.BlockHeader`
    is the identity. -/
theorem toSerHeader_fromSerHeader (sh : ConsensusSer.BlockHeader) :
    toSerHeader (fromSerHeader sh) = sh := by
  cases sh
  simp [toSerHeader, fromSerHeader, Int32.toInt32_toUInt32]

/-- A `CmpctBlock.BlockHeader` with 32-byte prev-block and merkle-root hashes maps to a
    `ConsensusSer.BlockHeader.WellFormed` header. -/
theorem toSerHeader_wellFormed (h : CmpctBlock.BlockHeader)
    (hp : h.hashPrevBlock.length = 32) (hm : h.hashMerkleRoot.length = 32) :
    (toSerHeader h).WellFormed :=
  ⟨hp, hm⟩

/-- Any block header decoded by `ConsensusSer.unserializeBlockHeader` has 32-byte hashes. -/
theorem unserializeBlockHeader_wellFormed {bs rest : List UInt8} {sh : ConsensusSer.BlockHeader}
    (hu : ConsensusSer.unserializeBlockHeader bs = some (sh, rest)) :
    sh.WellFormed :=
  ConsensusSer.unserializeBlockHeader_wellFormed hu

/-! ### Anchoring `BlockHeader.serialize` and `fillShortTxIDSelector` to `ConsensusSer` -/

/-- For headers with 32-byte prev-block and merkle-root hashes, `CmpctBlock.BlockHeader.serialize`
    produces the exact same 80-byte wire encoding as `ConsensusSer.serializeBlockHeader`. -/
theorem blockHeader_serialize_eq_consensusSer (h : CmpctBlock.BlockHeader)
    (hp : h.hashPrevBlock.length = 32) (hm : h.hashMerkleRoot.length = 32) :
    CmpctBlock.BlockHeader.serialize h = ConsensusSer.serializeBlockHeader (toSerHeader h) := by
  unfold CmpctBlock.BlockHeader.serialize ConsensusSer.serializeBlockHeader toSerHeader
  simp only [UInt32.toUInt32_toInt32, fixBytes32_eq_self _ hp, fixBytes32_eq_self _ hm]

/-- `CmpctBlock.BlockHeader.serialize` always produces exactly 80 bytes. -/
theorem blockHeader_serialize_length_80 (h : CmpctBlock.BlockHeader) :
    (CmpctBlock.BlockHeader.serialize h).length = 80 := by
  unfold CmpctBlock.BlockHeader.serialize fixBytes32 Bytes.le32bytes
  simp only [List.length_append, List.length_take, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

/-- Serializing a `CmpctBlock.BlockHeader` (with 32-byte hashes) followed by any trailing bytes
    and deserializing via `ConsensusSer.unserializeBlockHeader` recovers `toSerHeader h` and `rest`. -/
theorem blockHeader_deserialize_roundtrip (h : CmpctBlock.BlockHeader) (rest : List UInt8)
    (hp : h.hashPrevBlock.length = 32) (hm : h.hashMerkleRoot.length = 32) :
    ConsensusSer.unserializeBlockHeader (CmpctBlock.BlockHeader.serialize h ++ rest) =
      some (toSerHeader h, rest) := by
  rw [blockHeader_serialize_eq_consensusSer h hp hm]
  exact ConsensusSer.blockHeader_roundtrip (toSerHeader h) rest hp hm

/-- `CmpctBlock.fillShortTxIDSelector` hashes the exact 88-byte canonical wire preimage
    `ConsensusSer.serializeBlockHeader (toSerHeader h) ++ Bytes.le64bytes nonce`, and agrees
    with `fillShortTxIDSelector (fromSerHeader sh) nonce` whenever the header is deserialized
    from raw wire bytes via `ConsensusSer.unserializeBlockHeader`. -/
theorem fillShortTxIDSelector_canonical_header
    (h : CmpctBlock.BlockHeader) (nonce : UInt64)
    (hp : h.hashPrevBlock.length = 32) (hm : h.hashMerkleRoot.length = 32) :
    let preimage := ConsensusSer.serializeBlockHeader (toSerHeader h) ++ Bytes.le64bytes nonce
    preimage.length = 88 ∧
    CmpctBlock.fillShortTxIDSelector h nonce =
      (Common.SipHash.getUint64LE (Sha256.sha256 preimage) 0,
       Common.SipHash.getUint64LE (Sha256.sha256 preimage) 1) ∧
    (∀ rest sh rest',
      ConsensusSer.unserializeBlockHeader (CmpctBlock.BlockHeader.serialize h ++ rest) =
        some (sh, rest') →
      CmpctBlock.fillShortTxIDSelector h nonce =
        CmpctBlock.fillShortTxIDSelector (fromSerHeader sh) nonce) := by
  refine ⟨?_, ?_, ?_⟩
  · have hlen := ConsensusSer.blockHeader_len_80 (toSerHeader h) hp hm
    simp only [List.length_append, hlen]
    rfl
  · unfold CmpctBlock.fillShortTxIDSelector
    rw [blockHeader_serialize_eq_consensusSer h hp hm]
  · intro rest sh rest' hu
    rw [blockHeader_deserialize_roundtrip h rest hp hm] at hu
    simp only [Option.some.injEq, Prod.mk.injEq] at hu
    rcases hu with ⟨hsh, _⟩
    subst hsh
    rw [fromSerHeader_toSerHeader]

/-- Starting directly from raw wire bytes `bs` decoded via `ConsensusSer.unserializeBlockHeader`,
    `fillShortTxIDSelector (fromSerHeader sh) nonce` hashes the exact 88-byte preimage
    `bs.take 80 ++ Bytes.le64bytes nonce` where `bs.take 80 = ConsensusSer.serializeBlockHeader sh`. -/
theorem fillShortTxIDSelector_of_wire_bytes
    (bs rest : List UInt8) (sh : ConsensusSer.BlockHeader) (nonce : UInt64)
    (hu : ConsensusSer.unserializeBlockHeader bs = some (sh, rest)) :
    let preimage := bs.take 80 ++ Bytes.le64bytes nonce
    preimage.length = 88 ∧
    bs.take 80 = ConsensusSer.serializeBlockHeader sh ∧
    CmpctBlock.fillShortTxIDSelector (fromSerHeader sh) nonce =
      (Common.SipHash.getUint64LE (Sha256.sha256 preimage) 0,
       Common.SipHash.getUint64LE (Sha256.sha256 preimage) 1) := by
  have ⟨hp, hm⟩ := unserializeBlockHeader_wellFormed hu
  have hcanon := ConsensusSer.blockHeader_canonical bs sh rest hu
  have hlen := ConsensusSer.blockHeader_len_80 sh hp hm
  have htake : bs.take 80 = ConsensusSer.serializeBlockHeader sh := by
    rw [hcanon, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hser : (fromSerHeader sh).serialize = ConsensusSer.serializeBlockHeader sh := by
    rw [blockHeader_serialize_eq_consensusSer (fromSerHeader sh) hp hm, toSerHeader_fromSerHeader]
  refine ⟨?_, htake, ?_⟩
  · simp only [List.length_append, htake, hlen]
    rfl
  · unfold CmpctBlock.fillShortTxIDSelector
    rw [hser, ← htake]

end CmpctBlock
