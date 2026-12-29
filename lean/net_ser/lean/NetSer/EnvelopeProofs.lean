import NetSer.Types
import NetSer.Envelope
import ConsensusSer.CompactSize
import ConsensusSer.TxSer

namespace NetSer

open Bytes
open Common.CompactSize (readBytes)
open ConsensusSer (writeCompactSize readCompactSize readUInt32LE serializeList readList
  readBytes_append readBytes_some readUInt32LE_le32bytes readUInt32LE_some
  compactSize_roundtrip compactSize_canonical common_readCompactSize_eq
  readList_serializeList)

/-! ### Helper lemmas for command validation, CompactSize lengths, and fixed-size lists -/

private def commandBytesSpec : List UInt8 → Bool → Bool
  | [], _ => true
  | b :: rest, seenZero =>
    if seenZero then
      b == 0 && commandBytesSpec rest true
    else if b == 0 then
      commandBytesSpec rest true
    else
      (0x20 ≤ b && b ≤ 0x7E) && commandBytesSpec rest false

private theorem isCommandValid_eq_spec (h : MessageHeader) :
    h.isCommandValid =
      (h.msgType.length == MESSAGE_TYPE_SIZE && commandBytesSpec h.msgType false) := by
  by_cases hlen : h.msgType.length = MESSAGE_TYPE_SIZE
  · rcases h with ⟨magic, msgType, msgSize, checksum⟩
    dsimp only at hlen ⊢
    match msgType, hlen with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11], _ => rfl
  · have hne : (h.msgType.length == MESSAGE_TYPE_SIZE) = false := beq_false_of_ne hlen
    unfold MessageHeader.isCommandValid
    rw [hne]
    rfl

private theorem commandBytesSpec_true_iff (bs : List UInt8) :
    commandBytesSpec bs true = true ↔ ∀ (i : Nat) (hi : i < bs.length), bs[i] = 0 := by
  induction bs with
  | nil =>
    simp [commandBytesSpec]
  | cons b rest ih =>
    simp only [commandBytesSpec, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨hb, hrest⟩ i hi
      cases i with
      | zero => exact hb
      | succ i' => exact hrest i' (by simpa using hi)
    · intro hall
      refine ⟨hall 0 (by simp), fun i hi => hall (i + 1) (by simpa using hi)⟩

private theorem commandBytesSpec_false_iff (bs : List UInt8) :
    commandBytesSpec bs false = true ↔
      (∀ (i : Nat) (hi : i < bs.length), bs[i] ≠ 0 → 0x20 ≤ bs[i] ∧ bs[i] ≤ 0x7E) ∧
      (∀ (i j : Nat) (hi : i < bs.length) (hj : j < bs.length),
        i < j → bs[i] = 0 → bs[j] = 0) := by
  induction bs with
  | nil =>
    simp [commandBytesSpec]
  | cons b rest ih =>
    by_cases hb : b = 0
    · subst hb
      simp only [commandBytesSpec, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        commandBytesSpec_true_iff]
      constructor
      · intro hrest
        constructor
        · intro i hi hne
          cases i with
          | zero => exact absurd rfl hne
          | succ i' => exact absurd (hrest i' (by simpa using hi)) hne
        · intro i j hi hj hij _
          cases j with
          | zero => omega
          | succ j' => exact hrest j' (by simpa using hj)
      · rintro ⟨_, hzero⟩ k hk
        exact hzero 0 (k + 1) (by simp) (by simpa using hk) (by omega) rfl
    · have hbeq : (b == 0) = false := beq_false_of_ne hb
      simp only [commandBytesSpec, Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_eq_true,
        decide_eq_true_eq, ih]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hprint, hzero⟩
        constructor
        · intro i hi hne
          cases i with
          | zero => exact ⟨hlo, hhi⟩
          | succ i' => exact hprint i' (by simpa using hi) hne
        · intro i j hi hj hij hzi
          cases i with
          | zero => exact absurd hzi hb
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' => exact hzero i' j' (by simpa using hi) (by simpa using hj) (by omega) hzi
      · rintro ⟨hprint, hzero⟩
        refine ⟨hprint 0 (by simp) hb, ?_, ?_⟩
        · intro i hi hne
          exact hprint (i + 1) (by simpa using hi) hne
        · intro i j hi hj hij hzi
          exact hzero (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega) hzi

private theorem writeCompactSize_length (n : UInt64) :
    (writeCompactSize n).length = Common.CompactSize.encodedLen n.toNat := by
  have c1 : n < 253 ↔ n.toNat < 253 := by rw [UInt64.lt_iff_toNat_lt]; rfl
  have c2 : n ≤ 0xffff ↔ n.toNat ≤ 0xffff := by rw [UInt64.le_iff_toNat_le]; rfl
  have c3 : n ≤ 0xffffffff ↔ n.toNat ≤ 0xffffffff := by rw [UInt64.le_iff_toNat_le]; rfl
  unfold writeCompactSize Common.CompactSize.encodedLen Bytes.compactSizeLen
  by_cases h1 : n.toNat < 253
  · rw [ite_eq_left (c1.mpr h1), ite_eq_left h1]; rfl
  · rw [ite_eq_right (fun h => h1 (c1.mp h)), ite_eq_right h1]
    by_cases h2 : n.toNat ≤ 0xffff
    · rw [ite_eq_left (c2.mpr h2), ite_eq_left h2]; rfl
    · rw [ite_eq_right (fun h => h2 (c2.mp h)), ite_eq_right h2]
      by_cases h3 : n.toNat ≤ 0xffffffff
      · rw [ite_eq_left (c3.mpr h3), ite_eq_left h3]; rfl
      · rw [ite_eq_right (fun h => h3 (c3.mp h)), ite_eq_right h3]; rfl

private theorem rangeCheck_guard_le {x n : UInt64} {r rest : List UInt8}
    (h : (if true && decide (x > Common.CompactSize.MAX_SIZE) then none else some (x, r)) =
      some (n, rest)) :
    n.toNat ≤ MAX_SIZE := by
  simp only [Bool.true_and, decide_eq_true_eq] at h
  split at h
  · cases h
  · next hnot =>
    injection h with hpair
    injection hpair with hn _
    subst hn
    have hle : ¬ (x.toNat > Common.CompactSize.MAX_SIZE.toNat) := fun hgt =>
      hnot (UInt64.lt_iff_toNat_lt.mpr hgt)
    change x.toNat ≤ ConsensusSer.MAX_SIZE
    unfold ConsensusSer.MAX_SIZE
    change ¬ (x.toNat > 0x02000000) at hle
    omega

private theorem readCompactSize_rangeCheck_le {bs rest : List UInt8} {n : UInt64}
    (h : readCompactSize bs true = some (n, rest)) :
    n.toNat ≤ MAX_SIZE := by
  rw [← common_readCompactSize_eq] at h
  unfold Common.CompactSize.readCompactSize at h
  cases h1 : readBytes bs 1 with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨c, is1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · exact rangeCheck_guard_le h
    · split at h
      · cases h2 : readBytes is1 2 with
        | none => simp [h2] at h
        | some p2 =>
          rcases p2 with ⟨b, is2⟩
          simp only [h2, Option.bind_some] at h
          split at h
          · simp at h
          · exact rangeCheck_guard_le h
      · split at h
        · cases h2 : readBytes is1 4 with
          | none => simp [h2] at h
          | some p2 =>
            rcases p2 with ⟨b, is2⟩
            simp only [h2, Option.bind_some] at h
            split at h
            · simp at h
            · exact rangeCheck_guard_le h
        · cases h2 : readBytes is1 8 with
          | none => simp [h2] at h
          | some p2 =>
            rcases p2 with ⟨b, is2⟩
            simp only [h2, Option.bind_some] at h
            split at h
            · simp at h
            · exact rangeCheck_guard_le h

private theorem serializeList_id_length_const (k : Nat) (xs : List (List UInt8))
    (hxs : ∀ x ∈ xs, x.length = k) :
    (serializeList id xs).length = k * xs.length := by
  induction xs with
  | nil => simp [serializeList]
  | cons x xs ih =>
    simp only [serializeList, id, List.length_append, List.length_cons]
    have hx : x.length = k := hxs x (List.mem_cons_self ..)
    have hrest := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
    rw [hx, hrest, Nat.mul_succ, Nat.add_comm]

private theorem readList_readBytes_some :
    ∀ (n k : Nat) (bs : List UInt8) (xs : List (List UInt8)) (rest : List UInt8),
      readList n (fun s => readBytes s k) bs = some (xs, rest) →
      xs.length = n ∧ (∀ x ∈ xs, x.length = k) ∧ bs = serializeList id xs ++ rest
  | 0, _, bs, xs, rest, h => by
    simp only [readList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, by simp, by simp [serializeList]⟩
  | n + 1, k, bs, xs, rest, h => by
    unfold readList at h
    cases h1 : readBytes bs k with
    | none => simp [h1] at h
    | some p1 =>
      rcases p1 with ⟨x, bs1⟩
      simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
      cases h2 : readList n (fun s => readBytes s k) bs1 with
      | none => simp [h2] at h
      | some p2 =>
        rcases p2 with ⟨xs', bs2⟩
        simp only [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases readBytes_some h1 with ⟨hbs, hxlen⟩
        rcases readList_readBytes_some n k bs1 xs' bs2 h2 with ⟨hlen, hall, hbs1⟩
        refine ⟨by simp [hlen], ?_, ?_⟩
        · intro y hy
          cases List.mem_cons.mp hy with
          | inl hyx => subst hyx; exact hxlen
          | inr hyxs => exact hall y hyxs
        · simp only [serializeList, id, List.append_assoc]
          rw [hbs, hbs1]

/-! ### 1. `CMessageHeader` (exact 24-byte V1 P2P framing) -/

/-- A well-formed `CMessageHeader` always serializes to exactly 24 bytes (`HEADER_SIZE`). -/
theorem messageHeader_serialize_length (h : MessageHeader) (hwf : h.WellFormed) :
    h.serialize.length = 24 := by
  rcases hwf with ⟨hmagic, htype, hcsum⟩
  unfold MessageHeader.serialize le32bytes
  unfold MESSAGE_START_SIZE at hmagic
  unfold MESSAGE_TYPE_SIZE at htype
  unfold CHECKSUM_SIZE at hcsum
  simp [hmagic, htype, hcsum]

/-- Serializing then unserializing a well-formed `CMessageHeader` recovers it identically. -/
theorem messageHeader_roundtrip (h : MessageHeader) (rest : List UInt8) (hwf : h.WellFormed) :
    MessageHeader.unserialize (h.serialize ++ rest) = some (h, rest) := by
  rcases hwf with ⟨hmagic, htype, hcsum⟩
  unfold MessageHeader.serialize MessageHeader.unserialize
  simp only [List.append_assoc]
  have hrMagic : ∀ tl, readBytes (h.magic ++ tl) MESSAGE_START_SIZE = some (h.magic, tl) := by
    intro tl; rw [← hmagic, readBytes_append]
  have hrType : ∀ tl, readBytes (h.msgType ++ tl) MESSAGE_TYPE_SIZE = some (h.msgType, tl) := by
    intro tl; rw [← htype, readBytes_append]
  have hrCsum : ∀ tl, readBytes (h.checksum ++ tl) CHECKSUM_SIZE = some (h.checksum, tl) := by
    intro tl; rw [← hcsum, readBytes_append]
  rw [hrMagic]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hrType]
  simp only [Option.bind_some]
  rw [readUInt32LE_le32bytes]
  simp only [Option.bind_some]
  rw [hrCsum]
  simp only [Option.bind_some]

/-- `CMessageHeader` deserialization is canonical and yields a well-formed header whose
    serialization equals the exact consumed 24-byte prefix. -/
theorem messageHeader_canonical (bs : List UInt8) (h : MessageHeader) (rest : List UInt8)
    (hu : MessageHeader.unserialize bs = some (h, rest)) :
    h.WellFormed ∧ bs = h.serialize ++ rest := by
  unfold MessageHeader.unserialize at hu
  cases h1 : readBytes bs MESSAGE_START_SIZE with
  | none => simp [h1] at hu
  | some p1 =>
    rcases p1 with ⟨magic, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at hu
    cases h2 : readBytes bs1 MESSAGE_TYPE_SIZE with
    | none => simp [h2] at hu
    | some p2 =>
      rcases p2 with ⟨msgType, bs2⟩
      simp only [h2, Option.bind_some] at hu
      cases h3 : readUInt32LE bs2 with
      | none => simp [h3] at hu
      | some p3 =>
        rcases p3 with ⟨msgSize, bs3⟩
        simp only [h3, Option.bind_some] at hu
        cases h4 : readBytes bs3 CHECKSUM_SIZE with
        | none => simp [h4] at hu
        | some p4 =>
          rcases p4 with ⟨checksum, bs4⟩
          simp only [h4, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hu
          rcases hu with ⟨rfl, rfl⟩
          rcases readBytes_some h1 with ⟨e1, l1⟩
          rcases readBytes_some h2 with ⟨e2, l2⟩
          have e3 := readUInt32LE_some h3
          rcases readBytes_some h4 with ⟨e4, l4⟩
          refine ⟨⟨l1, l2, l4⟩, ?_⟩
          unfold MessageHeader.serialize
          simp only [List.append_assoc]
          rw [e1, e2, e3, e4]

/-- Any byte stream shorter than 24 bytes is rejected by `MessageHeader.unserialize`. -/
theorem messageHeader_unserialize_short_none (bs : List UInt8) (hshort : bs.length < 24) :
    MessageHeader.unserialize bs = none := by
  cases hu : MessageHeader.unserialize bs with
  | none => rfl
  | some p =>
    rcases p with ⟨h, rest⟩
    rcases messageHeader_canonical bs h rest hu with ⟨hwf, hbs⟩
    have hlen := messageHeader_serialize_length h hwf
    have htot : bs.length = h.serialize.length + rest.length := by rw [hbs, List.length_append]
    omega

/-- Full characterization of `MessageHeader.isCommandValid`:
    exact 12-byte command field, every non-NUL byte is printable ASCII (`0x20 .. 0x7E`),
    and every byte following any NUL byte is strictly NUL (`0x00`). -/
theorem messageHeader_isCommandValid_iff (h : MessageHeader) :
    h.isCommandValid = true ↔
      h.msgType.length = MESSAGE_TYPE_SIZE ∧
      (∀ (i : Nat) (hi : i < h.msgType.length), h.msgType[i] ≠ 0 →
        0x20 ≤ h.msgType[i] ∧ h.msgType[i] ≤ 0x7E) ∧
      (∀ (i j : Nat) (hi : i < h.msgType.length) (hj : j < h.msgType.length),
        i < j → h.msgType[i] = 0 → h.msgType[j] = 0) := by
  rw [isCommandValid_eq_spec, Bool.and_eq_true, beq_iff_eq, commandBytesSpec_false_iff]

/-- Valid command fields contain no non-printable ASCII bytes before the first NUL
    and no non-zero bytes after the first NUL (matching Core's `CMessageHeader::IsCommandValid`). -/
theorem messageHeader_isCommandValid_no_embedded_nul (h : MessageHeader)
    (hvalid : h.isCommandValid = true) :
    h.msgType.length = MESSAGE_TYPE_SIZE ∧
    (∀ (i : Nat) (hi : i < h.msgType.length), h.msgType[i] ≠ 0 →
      0x20 ≤ h.msgType[i] ∧ h.msgType[i] ≤ 0x7E) ∧
    (∀ (i j : Nat) (hi : i < h.msgType.length) (hj : j < h.msgType.length),
      i < j → h.msgType[i] = 0 → h.msgType[j] = 0) :=
  (messageHeader_isCommandValid_iff h).mp hvalid

/-- `MessageHeader.isOversized` holds iff the declared payload length strictly exceeds `MAX_SIZE`. -/
theorem messageHeader_isOversized_iff (h : MessageHeader) :
    h.isOversized = true ↔ h.msgSize.toNat > MAX_SIZE := by
  unfold MessageHeader.isOversized
  simp

/-- `MessageHeader.isProtocolOversized` holds iff the declared payload length strictly exceeds
    `MAX_PROTOCOL_MESSAGE_LENGTH` (since `MAX_PROTOCOL_MESSAGE_LENGTH < MAX_SIZE`). -/
theorem messageHeader_isProtocolOversized_iff (h : MessageHeader) :
    h.isProtocolOversized = true ↔ h.msgSize.toNat > MAX_PROTOCOL_MESSAGE_LENGTH := by
  unfold MessageHeader.isProtocolOversized MAX_SIZE ConsensusSer.MAX_SIZE MAX_PROTOCOL_MESSAGE_LENGTH
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

/-! ### 2. `CInv` (exact 36-byte framing) -/

/-- A well-formed `CInv` always serializes to exactly 36 bytes (`INV_SIZE`). -/
theorem inv_serialize_length (inv : Inv) (hwf : inv.WellFormed) :
    inv.serialize.length = 36 := by
  unfold Inv.WellFormed HASH_SIZE at hwf
  unfold Inv.serialize le32bytes
  simp [hwf]

/-- Serializing then unserializing a well-formed `CInv` recovers it identically. -/
theorem inv_roundtrip (inv : Inv) (rest : List UInt8) (hwf : inv.WellFormed) :
    Inv.unserialize (inv.serialize ++ rest) = some (inv, rest) := by
  unfold Inv.WellFormed at hwf
  unfold Inv.serialize Inv.unserialize
  rw [List.append_assoc, readUInt32LE_le32bytes]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [← hwf, readBytes_append]
  simp only [Option.bind_some]

/-- `CInv` deserialization is canonical and yields a well-formed inventory item whose
    serialization equals the exact consumed 36-byte prefix. -/
theorem inv_canonical (bs : List UInt8) (inv : Inv) (rest : List UInt8)
    (hu : Inv.unserialize bs = some (inv, rest)) :
    inv.WellFormed ∧ bs = inv.serialize ++ rest := by
  unfold Inv.unserialize at hu
  cases h1 : readUInt32LE bs with
  | none => simp [h1] at hu
  | some p1 =>
    rcases p1 with ⟨invType, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at hu
    cases h2 : readBytes bs1 HASH_SIZE with
    | none => simp [h2] at hu
    | some p2 =>
      rcases p2 with ⟨hash, bs2⟩
      simp only [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      have e1 := readUInt32LE_some h1
      rcases readBytes_some h2 with ⟨e2, l2⟩
      refine ⟨l2, ?_⟩
      unfold Inv.serialize
      rw [List.append_assoc, e1, e2]

/-- Any byte stream shorter than 36 bytes is rejected by `Inv.unserialize`. -/
theorem inv_unserialize_short_none (bs : List UInt8) (hshort : bs.length < 36) :
    Inv.unserialize bs = none := by
  cases hu : Inv.unserialize bs with
  | none => rfl
  | some p =>
    rcases p with ⟨inv, rest⟩
    rcases inv_canonical bs inv rest hu with ⟨hwf, hbs⟩
    have hlen := inv_serialize_length inv hwf
    have htot : bs.length = inv.serialize.length + rest.length := by rw [hbs, List.length_append]
    omega

/-- `Inv.isWitness` holds iff the `MSG_WITNESS_FLAG` bit is set in `invType`. -/
theorem inv_isWitness_iff (inv : Inv) :
    inv.isWitness = true ↔ (inv.invType &&& MSG_WITNESS_FLAG) != 0 := by
  rfl

/-- `MSG_WITNESS_TX` carries the witness flag. -/
theorem inv_isWitness_witnessTx (hash : List UInt8) :
    ({ invType := MSG_WITNESS_TX, hash } : Inv).isWitness = true := by
  simp only [Inv.isWitness, MSG_WITNESS_TX, MSG_TX, MSG_WITNESS_FLAG]
  decide

/-- `MSG_WITNESS_BLOCK` carries the witness flag. -/
theorem inv_isWitness_witnessBlock (hash : List UInt8) :
    ({ invType := MSG_WITNESS_BLOCK, hash } : Inv).isWitness = true := by
  simp only [Inv.isWitness, MSG_WITNESS_BLOCK, MSG_BLOCK, MSG_WITNESS_FLAG]
  decide

/-- `MSG_TX` does not carry the witness flag. -/
theorem inv_isWitness_tx (hash : List UInt8) :
    ({ invType := MSG_TX, hash } : Inv).isWitness = false := by
  simp only [Inv.isWitness, MSG_TX, MSG_WITNESS_FLAG]
  decide

/-- `MSG_WTX` (BIP 339 wtxid relay) does not set the legacy `MSG_WITNESS_FLAG` bit. -/
theorem inv_isWitness_wtx (hash : List UInt8) :
    ({ invType := MSG_WTX, hash } : Inv).isWitness = false := by
  simp only [Inv.isWitness, MSG_WTX, MSG_WITNESS_FLAG]
  decide

/-- `MSG_BLOCK` does not carry the witness flag. -/
theorem inv_isWitness_block (hash : List UInt8) :
    ({ invType := MSG_BLOCK, hash } : Inv).isWitness = false := by
  simp only [Inv.isWitness, MSG_BLOCK, MSG_WITNESS_FLAG]
  decide

/-! ### 3. `CBlockLocator` (bounded roundtrip `≤ MAX_LOCATOR_SZ = 101`) -/

/-- Exact serialized wire length of a well-formed `CBlockLocator`. -/
theorem blockLocator_serialize_length (loc : BlockLocator) (hwf : loc.WellFormed) :
    loc.serialize.length =
      4 + Common.CompactSize.encodedLen loc.vHave.length + 32 * loc.vHave.length := by
  rcases hwf with ⟨hlen, hhashes⟩
  unfold BlockLocator.serialize
  simp only [List.length_append]
  have hv : (le32bytes BLOCK_LOCATOR_DUMMY_VERSION.toUInt32).length = 4 := rfl
  have hnat : (UInt64.ofNat loc.vHave.length).toNat = loc.vHave.length := by
    rw [UInt64.toNat_ofNat']
    unfold MAX_SIZE ConsensusSer.MAX_SIZE at hlen
    exact Nat.mod_eq_of_lt (by omega)
  have hcs : (writeCompactSize (UInt64.ofNat loc.vHave.length)).length =
      Common.CompactSize.encodedLen loc.vHave.length := by
    rw [writeCompactSize_length, hnat]
  have hser : (serializeList id loc.vHave).length = 32 * loc.vHave.length :=
    serializeList_id_length_const HASH_SIZE loc.vHave hhashes
  rw [hv, hcs, hser]

/-- Serializing then unserializing a well-formed `CBlockLocator` recovers it identically. -/
theorem blockLocator_roundtrip (loc : BlockLocator) (rest : List UInt8) (hwf : loc.WellFormed) :
    BlockLocator.unserialize (loc.serialize ++ rest) = some (loc, rest) := by
  rcases hwf with ⟨hlen, hhashes⟩
  unfold BlockLocator.serialize BlockLocator.unserialize
  simp only [List.append_assoc]
  rw [readUInt32LE_le32bytes]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hnat : (UInt64.ofNat loc.vHave.length).toNat = loc.vHave.length := by
    rw [UInt64.toNat_ofNat']
    unfold MAX_SIZE ConsensusSer.MAX_SIZE at hlen
    exact Nat.mod_eq_of_lt (by omega)
  have hrc : true = true → (UInt64.ofNat loc.vHave.length).toNat ≤ ConsensusSer.MAX_SIZE := by
    intro _; rw [hnat]; exact hlen
  rw [compactSize_roundtrip (UInt64.ofNat loc.vHave.length) _ true hrc]
  simp only [Option.bind_some, hnat]
  have hreadHash : ∀ (x r : List UInt8), x.length = HASH_SIZE →
      readBytes (id x ++ r) HASH_SIZE = some (x, r) := by
    intro x r hx
    simp only [id]
    rw [← hx, readBytes_append]
  rw [readList_serializeList hreadHash loc.vHave rest hhashes]
  simp only [Option.bind_some]

/-- Unserializing a `CBlockLocator` always produces a well-formed locator (including
    `loc.vHave.length ≤ MAX_SIZE` and 32-byte hashes) and decomposes the consumed wire prefix
    into an arbitrary 4-byte LE version followed by the canonical CompactSize count and hashes. -/
theorem blockLocator_unserialize_wire_decomp (bs : List UInt8) (loc : BlockLocator)
    (rest : List UInt8) (hu : BlockLocator.unserialize bs = some (loc, rest)) :
    loc.WellFormed ∧
    ∃ nVersion : UInt32,
      bs = le32bytes nVersion ++
           writeCompactSize (UInt64.ofNat loc.vHave.length) ++
           serializeList id loc.vHave ++ rest := by
  unfold BlockLocator.unserialize at hu
  cases h1 : readUInt32LE bs with
  | none => simp [h1] at hu
  | some p1 =>
    rcases p1 with ⟨nVersion, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at hu
    cases h2 : readCompactSize bs1 true with
    | none => simp [h2] at hu
    | some p2 =>
      rcases p2 with ⟨count, bs2⟩
      simp only [h2, Option.bind_some] at hu
      cases h3 : readList count.toNat (fun s => readBytes s HASH_SIZE) bs2 with
      | none => simp [h3] at hu
      | some p3 =>
        rcases p3 with ⟨vHave, bs3⟩
        simp only [h3, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hu
        rcases hu with ⟨rfl, rfl⟩
        have e1 := readUInt32LE_some h1
        have hcountLe : count.toNat ≤ MAX_SIZE := readCompactSize_rangeCheck_le h2
        have e2 := compactSize_canonical bs1 true count bs2 h2
        rcases readList_readBytes_some count.toNat HASH_SIZE bs2 vHave bs3 h3 with
          ⟨hvlen, hhashes, e3⟩
        have hvLe : vHave.length ≤ MAX_SIZE := by rw [hvlen]; exact hcountLe
        have hcountEq : UInt64.ofNat vHave.length = count := by
          rw [hvlen]; exact UInt64.ofNat_toNat
        refine ⟨⟨hvLe, hhashes⟩, nVersion, ?_⟩
        simp only [List.append_assoc]
        rw [e1, e2, e3, hcountEq]

/-- Any `CBlockLocator` accepted by `BlockLocator.unserialize` is well-formed
    (in particular `loc.vHave.length ≤ MAX_SIZE` and every hash has length 32). -/
theorem blockLocator_canonical (bs : List UInt8) (loc : BlockLocator) (rest : List UInt8)
    (hu : BlockLocator.unserialize bs = some (loc, rest)) :
    loc.WellFormed :=
  (blockLocator_unserialize_wire_decomp bs loc rest hu).1

/-- Any `CBlockLocator` accepted by `BlockLocator.unserialize` respects `MAX_SIZE`. -/
theorem blockLocator_unserialize_length_le_maxSize (bs : List UInt8) (loc : BlockLocator)
    (rest : List UInt8) (hu : BlockLocator.unserialize bs = some (loc, rest)) :
    loc.vHave.length ≤ MAX_SIZE :=
  (blockLocator_canonical bs loc rest hu).1

/-- A well-formed `CBlockLocator` within P2P's `MAX_LOCATOR_SZ` (101) limit serializes to
    at most `4 + 1 + 32 * 101 = 3237` bytes on the wire. -/
theorem blockLocator_withinLimit_wire_bound (loc : BlockLocator)
    (hwf : loc.WellFormed) (hlim : loc.isWithinLimit = true) :
    loc.serialize.length ≤ 4 + 1 + 32 * 101 := by
  have hle : loc.vHave.length ≤ 101 := by
    unfold BlockLocator.isWithinLimit MAX_LOCATOR_SZ at hlim
    simpa using hlim
  have hlen := blockLocator_serialize_length loc hwf
  have hcs1 : Common.CompactSize.encodedLen loc.vHave.length = 1 := by
    unfold Common.CompactSize.encodedLen Bytes.compactSizeLen
    rw [ite_eq_left (by omega)]
  rw [hlen, hcs1]
  omega

theorem header_size_eq :
    HEADER_SIZE = MESSAGE_START_SIZE + MESSAGE_TYPE_SIZE + MESSAGE_SIZE_SIZE + CHECKSUM_SIZE := rfl

theorem inv_isWitness_undefined (hash : List UInt8) :
    ({ invType := MSG_UNDEFINED, hash } : Inv).isWitness = false := by
  simp only [Inv.isWitness, MSG_UNDEFINED, MSG_WITNESS_FLAG]
  decide

end NetSer
