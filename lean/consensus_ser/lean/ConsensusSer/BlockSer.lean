import ConsensusSer.Types
import ConsensusSer.TxSer
import Common.Bytes
import Common.CompactSize

namespace ConsensusSer

open Bytes
open Common.CompactSize

/-! ### Block header serialization & deserialization (exact 80-byte LE layout) -/

def BlockHeader.WellFormed (h : BlockHeader) : Prop :=
  h.prevBlock.length = 32 ∧ h.merkleRoot.length = 32

def serializeBlockHeader (h : BlockHeader) : List UInt8 :=
  le32bytes h.version.toUInt32 ++
    h.prevBlock ++
    h.merkleRoot ++
    le32bytes h.time ++
    le32bytes h.bits ++
    le32bytes h.nonce

def unserializeBlockHeader (bs : List UInt8) : Option (BlockHeader × List UInt8) := do
  let (verU32, bs) ← readUInt32LE bs
  let (prevBlock, bs) ← readBytes bs 32
  let (merkleRoot, bs) ← readBytes bs 32
  let (time, bs) ← readUInt32LE bs
  let (bits, bs) ← readUInt32LE bs
  let (nonce, bs) ← readUInt32LE bs
  some ({ version := verU32.toInt32, prevBlock, merkleRoot, time, bits, nonce }, bs)

/-! ### Full block serialization, deserialization & weight -/

def serializeBlock (b : Block) (allowWitness : Bool) : List UInt8 :=
  serializeBlockHeader b.header ++
    encode b.vtx.length ++
    serializeList (fun tx => serializeTransaction tx allowWitness) b.vtx

def unserializeBlock (bs : List UInt8) (allowWitness : Bool) : Option (Block × List UInt8) := do
  let (header, bs) ← unserializeBlockHeader bs
  let (nTx, bs) ← Common.CompactSize.readCompactSize bs true
  let (vtx, bs) ← readList nTx.toNat (fun s => unserializeTransaction s allowWitness) bs
  some ({ header, vtx }, bs)

def getBlockWeight (b : Block) : Nat :=
  3 * (serializeBlock b false).length + (serializeBlock b true).length

def Block.WellFormed (b : Block) : Prop :=
  b.header.WellFormed ∧
  b.vtx.length ≤ ConsensusSer.MAX_SIZE ∧
  ∀ tx ∈ b.vtx, tx.WellFormed

/-! ### Block header theorems -/

/-- A well-formed block header always serializes to exactly 80 bytes. -/
theorem blockHeader_len_80 (h : BlockHeader)
    (hp : h.prevBlock.length = 32) (hm : h.merkleRoot.length = 32) :
    (serializeBlockHeader h).length = 80 := by
  unfold serializeBlockHeader le32bytes
  simp [hp, hm]

/-- Serializing then deserializing a well-formed block header recovers it identically. -/
theorem blockHeader_roundtrip (h : BlockHeader) (rest : List UInt8)
    (hp : h.prevBlock.length = 32) (hm : h.merkleRoot.length = 32) :
    unserializeBlockHeader (serializeBlockHeader h ++ rest) = some (h, rest) := by
  unfold serializeBlockHeader unserializeBlockHeader
  simp only [List.append_assoc]
  rw [readUInt32LE_le32bytes]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hrp : ∀ tl, readBytes (h.prevBlock ++ tl) 32 = some (h.prevBlock, tl) := by
    intro tl; rw [← hp, readBytes_append]
  have hrm : ∀ tl, readBytes (h.merkleRoot ++ tl) 32 = some (h.merkleRoot, tl) := by
    intro tl; rw [← hm, readBytes_append]
  rw [hrp]
  simp only [Option.bind_some]
  rw [hrm]
  simp only [Option.bind_some]
  rw [readUInt32LE_le32bytes]
  simp only [Option.bind_some]
  rw [readUInt32LE_le32bytes]
  simp only [Option.bind_some]
  rw [readUInt32LE_le32bytes]
  simp only [Option.bind_some, Int32.toInt32_toUInt32]

/-- Block header deserialization is canonical: any decoded byte prefix equals
    `serializeBlockHeader h`. -/
theorem blockHeader_canonical (bs : List UInt8) (h : BlockHeader) (rest : List UInt8)
    (hu : unserializeBlockHeader bs = some (h, rest)) :
    bs = serializeBlockHeader h ++ rest := by
  unfold unserializeBlockHeader at hu
  cases h1 : readUInt32LE bs with
  | none => simp [h1] at hu
  | some p1 =>
    rcases p1 with ⟨verU32, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at hu
    cases h2 : readBytes bs1 32 with
    | none => simp [h2] at hu
    | some p2 =>
      rcases p2 with ⟨prevBlock, bs2⟩
      simp only [h2, Option.bind_some] at hu
      cases h3 : readBytes bs2 32 with
      | none => simp [h3] at hu
      | some p3 =>
        rcases p3 with ⟨merkleRoot, bs3⟩
        simp only [h3, Option.bind_some] at hu
        cases h4 : readUInt32LE bs3 with
        | none => simp [h4] at hu
        | some p4 =>
          rcases p4 with ⟨time, bs4⟩
          simp only [h4, Option.bind_some] at hu
          cases h5 : readUInt32LE bs4 with
          | none => simp [h5] at hu
          | some p5 =>
            rcases p5 with ⟨bits, bs5⟩
            simp only [h5, Option.bind_some] at hu
            cases h6 : readUInt32LE bs5 with
            | none => simp [h6] at hu
            | some p6 =>
              rcases p6 with ⟨nonce, bs6⟩
              simp only [h6, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hu
              rcases hu with ⟨hh, hrest⟩
              subst hh; subst hrest
              have e1 := readUInt32LE_some h1
              have e2 := (readBytes_some h2).1
              have e3 := (readBytes_some h3).1
              have e4 := readUInt32LE_some h4
              have e5 := readUInt32LE_some h5
              have e6 := readUInt32LE_some h6
              unfold serializeBlockHeader
              simp only [UInt32.toUInt32_toInt32, List.append_assoc]
              rw [e1, e2, e3, e4, e5, e6]

/-- Any block header decoded by `unserializeBlockHeader` has 32-byte `prevBlock` and
    `merkleRoot` hashes. -/
theorem unserializeBlockHeader_wellFormed {bs rest : List UInt8} {h : BlockHeader}
    (hu : unserializeBlockHeader bs = some (h, rest)) :
    h.WellFormed := by
  unfold unserializeBlockHeader at hu
  cases h1 : readUInt32LE bs with
  | none => simp [h1] at hu
  | some p1 =>
    rcases p1 with ⟨verU32, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at hu
    cases h2 : readBytes bs1 32 with
    | none => simp [h2] at hu
    | some p2 =>
      rcases p2 with ⟨prevBlock, bs2⟩
      simp only [h2, Option.bind_some] at hu
      cases h3 : readBytes bs2 32 with
      | none => simp [h3] at hu
      | some p3 =>
        rcases p3 with ⟨merkleRoot, bs3⟩
        simp only [h3, Option.bind_some] at hu
        cases h4 : readUInt32LE bs3 with
        | none => simp [h4] at hu
        | some p4 =>
          rcases p4 with ⟨time, bs4⟩
          simp only [h4, Option.bind_some] at hu
          cases h5 : readUInt32LE bs4 with
          | none => simp [h5] at hu
          | some p5 =>
            rcases p5 with ⟨bits, bs5⟩
            simp only [h5, Option.bind_some] at hu
            cases h6 : readUInt32LE bs5 with
            | none => simp [h6] at hu
            | some p6 =>
              rcases p6 with ⟨nonce, bs6⟩
              simp only [h6, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hu
              rcases hu with ⟨rfl, rfl⟩
              exact ⟨(readBytes_some h2).2, (readBytes_some h3).2⟩

/-! ### Block weight and roundtrip theorems -/

private theorem serializeList_tx_length_ge (vtx : List Transaction) :
    (serializeList (fun tx => serializeTransaction tx false) vtx).length ≤
      (serializeList (fun tx => serializeTransaction tx true) vtx).length := by
  induction vtx with
  | nil => simp [serializeList]
  | cons tx txs ih =>
    simp only [serializeList, List.length_append]
    have htx := serializeTransaction_length_ge tx
    omega

private theorem serializeList_tx_eq_of_noWitness (vtx : List Transaction)
    (h : ∀ tx ∈ vtx, tx.hasWitness = false) :
    serializeList (fun tx => serializeTransaction tx true) vtx =
      serializeList (fun tx => serializeTransaction tx false) vtx := by
  induction vtx with
  | nil => rfl
  | cons tx txs ih =>
    simp only [serializeList]
    rw [serializeTransaction_eq_of_noWitness tx (h tx (List.mem_cons_self ..)),
        ih (fun t ht => h t (List.mem_cons_of_mem tx ht))]

theorem serializeBlock_length_ge (b : Block) :
    (serializeBlock b false).length ≤ (serializeBlock b true).length := by
  unfold serializeBlock
  simp only [List.length_append]
  have h := serializeList_tx_length_ge b.vtx
  omega

/-- Block weight is always at least `4 * base_size`. -/
theorem block_weight_ge_4x_base (b : Block) :
    getBlockWeight b ≥ 4 * (serializeBlock b false).length := by
  unfold getBlockWeight
  have h := serializeBlock_length_ge b
  omega

/-- For blocks with no witness data in any transaction, weight equals `4 * base_size`. -/
theorem block_weight_eq_4x_base_of_noWitness (b : Block)
    (h : ∀ tx ∈ b.vtx, tx.hasWitness = false) :
    getBlockWeight b = 4 * (serializeBlock b false).length := by
  unfold getBlockWeight serializeBlock
  rw [serializeList_tx_eq_of_noWitness b.vtx h]
  omega

/-- Extended (`allowWitness = true`) roundtrip for well-formed blocks. -/
theorem block_roundtrip_withWitness (b : Block) (rest : List UInt8)
    (hwf : b.WellFormed) :
    unserializeBlock (serializeBlock b true ++ rest) true = some (b, rest) := by
  rcases hwf with ⟨⟨hp, hm⟩, hvtxLen, hvtxWf⟩
  unfold serializeBlock unserializeBlock
  simp only [List.append_assoc]
  rw [blockHeader_roundtrip b.header _ hp hm]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readCompactSize_encode b.vtx.length _ hvtxLen]
  simp only [Option.bind_some]
  have hvtxNat : (UInt64.ofNat b.vtx.length).toNat = b.vtx.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold ConsensusSer.MAX_SIZE at hvtxLen; omega)
  rw [hvtxNat]
  rw [readList_serializeList (P := Transaction.WellFormed) tx_roundtrip_withWitness b.vtx rest hvtxWf]
  simp

/-- Legacy (`allowWitness = false`) roundtrip for witness-free well-formed blocks. -/
theorem block_roundtrip_noWitness (b : Block) (rest : List UInt8)
    (hwf : b.WellFormed) (hnowit : ∀ tx ∈ b.vtx, tx.hasWitness = false) :
    unserializeBlock (serializeBlock b false ++ rest) false = some (b, rest) := by
  rcases hwf with ⟨⟨hp, hm⟩, hvtxLen, hvtxWf⟩
  unfold serializeBlock unserializeBlock
  simp only [List.append_assoc]
  rw [blockHeader_roundtrip b.header _ hp hm]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readCompactSize_encode b.vtx.length _ hvtxLen]
  simp only [Option.bind_some]
  have hvtxNat : (UInt64.ofNat b.vtx.length).toNat = b.vtx.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold ConsensusSer.MAX_SIZE at hvtxLen; omega)
  rw [hvtxNat]
  have htx : ∀ tx r, (tx.WellFormed ∧ tx.hasWitness = false) →
      unserializeTransaction (serializeTransaction tx false ++ r) false = some (tx, r) :=
    fun tx r ⟨hw, hn⟩ => tx_roundtrip_noWitness tx r hw hn
  rw [readList_serializeList htx b.vtx rest (fun tx hmem => ⟨hvtxWf tx hmem, hnowit tx hmem⟩)]
  simp

end ConsensusSer
