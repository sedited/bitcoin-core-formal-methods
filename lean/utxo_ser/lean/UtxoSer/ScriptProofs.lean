import UtxoSer.Types
import UtxoSer.Script
import ConsensusSer

namespace UtxoSer

/-!
# Exact `CompressScript` / `DecompressScript` Bijection & Wire-Format Proofs

Proves Bitcoin Core's script compression and decompression theorems across all
6 special script templates (`nSize ∈ {0, 1, 2, 3, 4, 5}`) and raw scripts
(`nSize ≥ 6`, `script.length ≤ MAX_SCRIPT_SIZE`), matching `src/compressor.cpp`
and `src/compressor.h`:

1. Per-template compression, decompression, and byte-savings theorems:
   - Template 0 (P2PKH, 25 B → 21 B, 4-byte savings)
   - Template 1 (P2SH, 23 B → 21 B, 2-byte savings)
   - Templates 2 & 3 (Compressed P2PK, 35 B → 33 B, 2-byte savings)
   - Templates 4 & 5 (Uncompressed P2PK, 67 B → 33 B, 34-byte savings under `PubKeyCodec.Lawful`)
   - Raw scripts (`nSize ≥ 6`, `script.length ≤ MAX_SCRIPT_SIZE`)
2. Unified bijection & roundtrip theorems (`decompressScriptWith_compressScriptWith`,
   `decompressScript_compressScript_unified`, and template-inverse theorems).
3. Wire-format theorems (`compressedScript_wire_roundtrip`,
   `compressedScript_oversize_returns_op_return`, `compressedScript_wire_size_bound`).
-/

/-! ### Internal list, byte-stream, and VarInt length helpers -/

private theorem getD_eq_getElem' {α : Type} (xs : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getElem_eq_of_getD {α : Type} (xs : List α) (i : Nat) (d v : α)
    (hi : i < xs.length) (h : xs.getD i d = v) : xs[i] = v := by
  rw [← getD_eq_getElem' xs i d hi]
  exact h

private theorem readBytes_append (xs rest : List UInt8) :
    Common.CompactSize.readBytes (xs ++ rest) xs.length = some (xs, rest) := by
  unfold Common.CompactSize.readBytes
  simp

private theorem writeVarIntU32_of_lt_128 (n : Nat) (hn : n < 128) :
    writeVarIntU32 (UInt32.ofNat n) = [UInt8.ofNat n] := by
  unfold writeVarIntU32 ConsensusSer.writeVarIntNat
  have hto : (UInt32.ofNat n).toNat = n := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [hto]
  have hle : n ≤ 0x7f := by omega
  have hmod : n % 128 = n := Nat.mod_eq_of_lt hn
  simp [hle, hmod]

private theorem writeVarIntPrefix_length_eq_one (m : Nat) (hm : m ≤ 0x7f) :
    (ConsensusSer.writeVarIntPrefix m).length = 1 := by
  unfold ConsensusSer.writeVarIntPrefix
  simp [hm]

private theorem writeVarIntNat_length_le_two (n : Nat) (hn : n ≤ 16511) :
    (ConsensusSer.writeVarIntNat n).length ≤ 2 := by
  unfold ConsensusSer.writeVarIntNat
  by_cases hle : n ≤ 0x7f
  · simp [hle]
  · simp only [hle, ↓reduceIte, List.length_append, List.length_singleton]
    have hm : n / 128 - 1 ≤ 0x7f := by omega
    rw [writeVarIntPrefix_length_eq_one _ hm]
    omega

private theorem writeVarIntU32_length_le_two (n : UInt32) (hn : n.toNat ≤ 16511) :
    (writeVarIntU32 n).length ≤ 2 :=
  writeVarIntNat_length_le_two n.toNat hn

/-- Witness that `noUncompressedCodec` satisfies `PubKeyCodec.Lawful`. -/
theorem noUncompressedCodec_lawful : noUncompressedCodec.Lawful := by
  intro pk _ _ hvalid
  simp [noUncompressedCodec] at hvalid

/-! ### Template 0: P2PKH (`25 B → 21 B`, 4-byte savings) -/

/-- Template 0 compression: any P2PKH script (`OP_DUP OP_HASH160 <20 B> OP_EQUALVERIFY OP_CHECKSIG`)
    compresses to `(0, h)` for every `PubKeyCodec`. -/
theorem compressScript_p2pkh (codec : PubKeyCodec) (h : List UInt8) (hlen : h.length = 20) :
    compressScriptWith codec ([OP_DUP, OP_HASH160, 20] ++ h ++ [OP_EQUALVERIFY, OP_CHECKSIG]) =
      some (0, h) := by
  unfold compressScriptWith isToKeyID
  have htake : (h ++ [OP_EQUALVERIFY, OP_CHECKSIG]).take 20 = h := by
    rw [← hlen, List.take_left]
  simp [hlen, htake]

/-- Template 0 roundtrip: compressing then decompressing a P2PKH script recovers it exactly. -/
theorem decompressScript_compressScript_p2pkh (codec : PubKeyCodec) (h : List UInt8)
    (hlen : h.length = 20) :
    let script := [OP_DUP, OP_HASH160, 20] ++ h ++ [OP_EQUALVERIFY, OP_CHECKSIG]
    (compressScriptWith codec script >>= fun p => decompressScriptWith codec p.1 p.2) =
      some script := by
  dsimp only
  rw [compressScript_p2pkh codec h hlen]
  simp [decompressScriptWith, hlen]

/-- Template 0 exact reconstruction from `isToKeyID`. -/
theorem decompressScriptWith_of_isToKeyID (codec : PubKeyCodec) (script h : List UInt8)
    (hm : isToKeyID script = some h) :
    script.length = 25 ∧ h.length = 20 ∧ decompressScriptWith codec 0 h = some script := by
  unfold isToKeyID at hm
  split at hm
  · next hcond =>
    cases hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hlen, h0⟩, h1⟩, h2⟩, h23⟩, h24⟩
    have htakeLen : ((script.drop 3).take 20).length = 20 := by
      simp [hlen]
    refine ⟨hlen, htakeLen, ?_⟩
    simp only [decompressScriptWith, htakeLen, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
    apply List.ext_getElem
    · simp [htakeLen, hlen]
    · intro i hi1 hi2
      have hi : i < 25 := by omega
      match i with
      | 0 => exact (getElem_eq_of_getD script 0 0 OP_DUP (by omega) h0).symm
      | 1 => exact (getElem_eq_of_getD script 1 0 OP_HASH160 (by omega) h1).symm
      | 2 => exact (getElem_eq_of_getD script 2 0 20 (by omega) h2).symm
      | j + 3 =>
        simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
        by_cases hj : j < 20
        · have hj' : j < ((script.drop 3).take 20).length := by omega
          rw [List.getElem_append_left hj']
          simp [Nat.add_comm]
        · have hge : ((script.drop 3).take 20).length ≤ j := by omega
          rw [List.getElem_append_right hge]
          have hjcases : j = 20 ∨ j = 21 := by omega
          rcases hjcases with rfl | rfl
          · simp only [htakeLen, Nat.sub_self, List.getElem_cons_zero]
            exact (getElem_eq_of_getD script 23 0 OP_EQUALVERIFY (by omega) h23).symm
          · simp only [htakeLen, show 21 - 20 = 1 from rfl, List.getElem_cons_succ,
              List.getElem_cons_zero]
            exact (getElem_eq_of_getD script 24 0 OP_CHECKSIG (by omega) h24).symm
  · cases hm

/-- Template 0 byte savings: P2PKH scripts shrink from 25 bytes to 21 bytes on wire (4-byte savings). -/
theorem p2pkh_wire_size_savings (codec : PubKeyCodec) (h : List UInt8) (hlen : h.length = 20) :
    let script := [OP_DUP, OP_HASH160, 20] ++ h ++ [OP_EQUALVERIFY, OP_CHECKSIG]
    script.length = 25 ∧
    (serializeCompressedScriptWith codec script).length = 21 ∧
    (serializeCompressedScriptWith codec script).length + 4 = script.length := by
  dsimp only
  unfold serializeCompressedScriptWith
  rw [compressScript_p2pkh codec h hlen]
  simp [hlen]

/-! ### Template 1: P2SH (`23 B → 21 B`, 2-byte savings) -/

/-- Template 1 compression: any P2SH script (`OP_HASH160 <20 B> OP_EQUAL`)
    compresses to `(1, h)` for every `PubKeyCodec`. -/
theorem compressScript_p2sh (codec : PubKeyCodec) (h : List UInt8) (hlen : h.length = 20) :
    compressScriptWith codec ([OP_HASH160, 20] ++ h ++ [OP_EQUAL]) = some (1, h) := by
  unfold compressScriptWith isToKeyID isToScriptID
  have htake : (h ++ [OP_EQUAL]).take 20 = h := by
    rw [← hlen, List.take_left]
  simp [hlen, htake]

/-- Template 1 roundtrip: compressing then decompressing a P2SH script recovers it exactly. -/
theorem decompressScript_compressScript_p2sh (codec : PubKeyCodec) (h : List UInt8)
    (hlen : h.length = 20) :
    let script := [OP_HASH160, 20] ++ h ++ [OP_EQUAL]
    (compressScriptWith codec script >>= fun p => decompressScriptWith codec p.1 p.2) =
      some script := by
  dsimp only
  rw [compressScript_p2sh codec h hlen]
  simp [decompressScriptWith, hlen]

/-- Template 1 exact reconstruction from `isToScriptID`. -/
theorem decompressScriptWith_of_isToScriptID (codec : PubKeyCodec) (script h : List UInt8)
    (hm : isToScriptID script = some h) :
    script.length = 23 ∧ h.length = 20 ∧ decompressScriptWith codec 1 h = some script := by
  unfold isToScriptID at hm
  split at hm
  · next hcond =>
    cases hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨hlen, h0⟩, h1⟩, h22⟩
    have htakeLen : ((script.drop 2).take 20).length = 20 := by
      simp [hlen]
    refine ⟨hlen, htakeLen, ?_⟩
    simp only [decompressScriptWith, htakeLen, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
    apply List.ext_getElem
    · simp [htakeLen, hlen]
    · intro i hi1 hi2
      have hi : i < 23 := by omega
      match i with
      | 0 => exact (getElem_eq_of_getD script 0 0 OP_HASH160 (by omega) h0).symm
      | 1 => exact (getElem_eq_of_getD script 1 0 20 (by omega) h1).symm
      | j + 2 =>
        simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
        by_cases hj : j < 20
        · have hj' : j < ((script.drop 2).take 20).length := by omega
          rw [List.getElem_append_left hj']
          simp [Nat.add_comm]
        · have hge : ((script.drop 2).take 20).length ≤ j := by omega
          rw [List.getElem_append_right hge]
          have hj20 : j = 20 := by omega
          subst hj20
          simp only [htakeLen, Nat.sub_self, List.getElem_cons_zero]
          exact (getElem_eq_of_getD script 22 0 OP_EQUAL (by omega) h22).symm
  · cases hm

/-- Template 1 byte savings: P2SH scripts shrink from 23 bytes to 21 bytes on wire (2-byte savings). -/
theorem p2sh_wire_size_savings (codec : PubKeyCodec) (h : List UInt8) (hlen : h.length = 20) :
    let script := [OP_HASH160, 20] ++ h ++ [OP_EQUAL]
    script.length = 23 ∧
    (serializeCompressedScriptWith codec script).length = 21 ∧
    (serializeCompressedScriptWith codec script).length + 2 = script.length := by
  dsimp only
  unfold serializeCompressedScriptWith
  rw [compressScript_p2sh codec h hlen]
  simp [hlen]

/-! ### Templates 2 & 3: Compressed P2PK (`35 B → 33 B`, 2-byte savings) -/

/-- Templates 2 & 3 compression: any compressed P2PK script (`<33> <0x02|0x03> <32 B> OP_CHECKSIG`)
    compresses to `(prefixByte.toNat, xBytes)` for every `PubKeyCodec`. -/
theorem compressScript_p2pk_compressed (codec : PubKeyCodec) (prefixByte : UInt8)
    (hpre : prefixByte = 0x02 ∨ prefixByte = 0x03)
    (xBytes : List UInt8) (hlen : xBytes.length = 32) :
    compressScriptWith codec ([33, prefixByte] ++ xBytes ++ [OP_CHECKSIG]) =
      some (prefixByte.toNat, xBytes) := by
  unfold compressScriptWith isToKeyID isToScriptID isToCompressedPubKey
  have htake : (xBytes ++ [OP_CHECKSIG]).take 32 = xBytes := by
    rw [← hlen, List.take_left]
  rcases hpre with rfl | rfl <;> simp [hlen, htake]

/-- Templates 2 & 3 roundtrip: compressing then decompressing a compressed P2PK script
    recovers it exactly. -/
theorem decompressScript_compressScript_p2pk_compressed (codec : PubKeyCodec) (prefixByte : UInt8)
    (hpre : prefixByte = 0x02 ∨ prefixByte = 0x03)
    (xBytes : List UInt8) (hlen : xBytes.length = 32) :
    let script := [33, prefixByte] ++ xBytes ++ [OP_CHECKSIG]
    (compressScriptWith codec script >>= fun p => decompressScriptWith codec p.1 p.2) =
      some script := by
  dsimp only
  rw [compressScript_p2pk_compressed codec prefixByte hpre xBytes hlen]
  rcases hpre with rfl | rfl <;> simp [decompressScriptWith, hlen]

/-- Templates 2 & 3 exact reconstruction from `isToCompressedPubKey`. -/
theorem decompressScriptWith_of_isToCompressedPubKey (codec : PubKeyCodec) (script : List UInt8)
    (nSize : Nat) (xBytes : List UInt8)
    (hm : isToCompressedPubKey script = some (nSize, xBytes)) :
    script.length = 35 ∧
    (nSize = 2 ∨ nSize = 3) ∧
    xBytes.length = 32 ∧
    decompressScriptWith codec nSize xBytes = some script := by
  unfold isToCompressedPubKey at hm
  split at hm
  · next hcond =>
    cases hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨hlen, h0⟩, h34⟩, h1⟩
    have htakeLen : ((script.drop 2).take 32).length = 32 := by
      simp [hlen]
    have hpreEq : (script.getD 1 0).toNat = 2 ∨ (script.getD 1 0).toNat = 3 := by
      rcases h1 with h1 | h1
      · rw [h1]; exact Or.inl rfl
      · rw [h1]; exact Or.inr rfl
    refine ⟨hlen, hpreEq, htakeLen, ?_⟩
    rcases h1 with h1 | h1
    · rw [h1]
      simp only [show (2 : UInt8).toNat = 2 from rfl, decompressScriptWith, htakeLen,
        beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      apply List.ext_getElem
      · simp [htakeLen, hlen]
      · intro i hi1 hi2
        have hi : i < 35 := by omega
        match i with
        | 0 => exact (getElem_eq_of_getD script 0 0 33 (by omega) h0).symm
        | 1 => exact (getElem_eq_of_getD script 1 0 2 (by omega) h1).symm
        | j + 2 =>
          simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
          by_cases hj : j < 32
          · have hj' : j < ((script.drop 2).take 32).length := by omega
            rw [List.getElem_append_left hj']
            simp [Nat.add_comm]
          · have hge : ((script.drop 2).take 32).length ≤ j := by omega
            rw [List.getElem_append_right hge]
            have hj32 : j = 32 := by omega
            subst hj32
            simp only [htakeLen, Nat.sub_self, List.getElem_cons_zero]
            exact (getElem_eq_of_getD script 34 0 OP_CHECKSIG (by omega) h34).symm
    · rw [h1]
      simp only [show (3 : UInt8).toNat = 3 from rfl, decompressScriptWith, htakeLen,
        beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      apply List.ext_getElem
      · simp [htakeLen, hlen]
      · intro i hi1 hi2
        have hi : i < 35 := by omega
        match i with
        | 0 => exact (getElem_eq_of_getD script 0 0 33 (by omega) h0).symm
        | 1 => exact (getElem_eq_of_getD script 1 0 3 (by omega) h1).symm
        | j + 2 =>
          simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
          by_cases hj : j < 32
          · have hj' : j < ((script.drop 2).take 32).length := by omega
            rw [List.getElem_append_left hj']
            simp [Nat.add_comm]
          · have hge : ((script.drop 2).take 32).length ≤ j := by omega
            rw [List.getElem_append_right hge]
            have hj32 : j = 32 := by omega
            subst hj32
            simp only [htakeLen, Nat.sub_self, List.getElem_cons_zero]
            exact (getElem_eq_of_getD script 34 0 OP_CHECKSIG (by omega) h34).symm
  · cases hm

/-- Templates 2 & 3 byte savings: compressed P2PK scripts shrink from 35 bytes to 33 bytes
    on wire (2-byte savings). -/
theorem p2pk_compressed_wire_size_savings (codec : PubKeyCodec) (prefixByte : UInt8)
    (hpre : prefixByte = 0x02 ∨ prefixByte = 0x03)
    (xBytes : List UInt8) (hlen : xBytes.length = 32) :
    let script := [33, prefixByte] ++ xBytes ++ [OP_CHECKSIG]
    script.length = 35 ∧
    (serializeCompressedScriptWith codec script).length = 33 ∧
    (serializeCompressedScriptWith codec script).length + 2 = script.length := by
  dsimp only
  unfold serializeCompressedScriptWith
  rw [compressScript_p2pk_compressed codec prefixByte hpre xBytes hlen]
  simp [hlen]

/-! ### Templates 4 & 5: Uncompressed P2PK (`67 B → 33 B`, 34-byte savings under `PubKeyCodec.Lawful`) -/

/-- Templates 4 & 5 compression: any valid uncompressed P2PK script (`<65> <0x04 || X || Y> OP_CHECKSIG`)
    compresses to `(4 + (pk.getD 64 0).toNat % 2, (pk.drop 1).take 32)`. -/
theorem compressScript_p2pk_uncompressed (codec : PubKeyCodec) (pk : List UInt8)
    (hlen : pk.length = 65) (hhead : pk.getD 0 0 = 0x04)
    (hvalid : codec.isFullyValidUncompressed pk = true) :
    compressScriptWith codec ([65] ++ pk ++ [OP_CHECKSIG]) =
      some (4 + (pk.getD 64 0).toNat % 2, (pk.drop 1).take 32) := by
  unfold compressScriptWith isToKeyID isToScriptID isToCompressedPubKey isToUncompressedPubKey
  have hpk0 : pk[0]'(by omega) = 0x04 := getElem_eq_of_getD pk 0 0 0x04 (by omega) hhead
  have hpkTake : (pk ++ [OP_CHECKSIG]).take 65 = pk := by
    rw [← hlen, List.take_left]
  have htailTake : (pk ++ [OP_CHECKSIG]).tail.take 32 = pk.tail.take 32 := by
    cases pk with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.cons_append, List.tail_cons]
      have hbsLen : bs.length = 64 := by simpa using hlen
      rw [List.take_append_of_le_length (by omega)]
  simp [hlen, hpk0, hpkTake, htailTake, hvalid]

/-- Templates 4 & 5 roundtrip: under `PubKeyCodec.Lawful`, compressing then decompressing
    any valid uncompressed P2PK script recovers it exactly. -/
theorem decompressScript_compressScript_p2pk_uncompressed (codec : PubKeyCodec)
    (hlaw : codec.Lawful) (pk : List UInt8)
    (hlen : pk.length = 65) (hhead : pk.getD 0 0 = 0x04)
    (hvalid : codec.isFullyValidUncompressed pk = true) :
    let script := [65] ++ pk ++ [OP_CHECKSIG]
    (compressScriptWith codec script >>= fun p => decompressScriptWith codec p.1 p.2) =
      some script := by
  dsimp only
  rw [compressScript_p2pk_uncompressed codec pk hlen hhead hvalid]
  have hdecomp := hlaw pk hlen hhead hvalid
  have hxLen : ((pk.drop 1).take 32).length = 32 := by simp [hlen]
  have hmod : (pk.getD 64 0).toNat % 2 = 0 ∨ (pk.getD 64 0).toNat % 2 = 1 := by omega
  rcases hmod with hpar | hpar
  · simp only [hpar, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hdecomp
    rw [hpar]
    simp only [Option.bind_eq_bind, Option.bind_some, Nat.add_zero, decompressScriptWith,
      hxLen, beq_self_eq_true, ↓reduceIte, hdecomp, hlen]
  · simp only [hpar, show ((1 : Nat) == 1) = true from rfl, ↓reduceIte] at hdecomp
    rw [hpar]
    simp only [Option.bind_eq_bind, Option.bind_some, decompressScriptWith,
      hxLen, beq_self_eq_true, ↓reduceIte, hdecomp, hlen]

/-- Templates 4 & 5 exact reconstruction from `isToUncompressedPubKey` under `PubKeyCodec.Lawful`. -/
theorem decompressScriptWith_of_isToUncompressedPubKey (codec : PubKeyCodec)
    (hlaw : codec.Lawful) (script : List UInt8) (nSize : Nat) (xBytes : List UInt8)
    (hm : isToUncompressedPubKey codec script = some (nSize, xBytes)) :
    script.length = 67 ∧
    (nSize = 4 ∨ nSize = 5) ∧
    xBytes.length = 32 ∧
    decompressScriptWith codec nSize xBytes = some script := by
  unfold isToUncompressedPubKey at hm
  split at hm
  · next hcond =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨hlen, h0⟩, h66⟩, h1⟩
    dsimp only at hm
    split at hm
    · next hvalid =>
      cases hm
      let pk := (script.drop 1).take 65
      have hpkLen : pk.length = 65 := by simp [pk, hlen]
      have hpkHead : pk.getD 0 0 = 0x04 := by
        have hlt1 : 0 < pk.length := by omega
        have hlt2 : 1 < script.length := by omega
        rw [getD_eq_getElem' pk 0 0 hlt1]
        have heq : pk[0] = script[1] := by simp [pk]
        rw [heq]
        exact getElem_eq_of_getD script 1 0 0x04 hlt2 h1
      have hpkLast : pk.getD 64 0 = script.getD 65 0 := by
        have hlt1 : 64 < pk.length := by omega
        have hlt2 : 65 < script.length := by omega
        rw [getD_eq_getElem' pk 64 0 hlt1, getD_eq_getElem' script 65 0 hlt2]
        simp [pk]
      have hxEq : (pk.drop 1).take 32 = (script.drop 2).take 32 := by
        apply List.ext_getElem
        · simp [pk, hlen]
        · intro i hi1 hi2
          simp [pk, Nat.add_comm, Nat.add_left_comm]
      have hscriptEq : [65] ++ pk ++ [OP_CHECKSIG] = script := by
        apply List.ext_getElem
        · simp [hpkLen, hlen]
        · intro i hi1 hi2
          have hi : i < 67 := by omega
          match i with
          | 0 => exact (getElem_eq_of_getD script 0 0 65 (by omega) h0).symm
          | j + 1 =>
            simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
            by_cases hj : j < 65
            · have hj' : j < pk.length := by omega
              rw [List.getElem_append_left hj']
              simp [pk]
            · have hge : pk.length ≤ j := by omega
              rw [List.getElem_append_right hge]
              have hj65 : j = 65 := by omega
              subst hj65
              simp only [hpkLen, Nat.sub_self, List.getElem_cons_zero]
              exact (getElem_eq_of_getD script 66 0 OP_CHECKSIG (by omega) h66).symm
      have hdecomp := hlaw pk hpkLen hpkHead hvalid
      rw [hpkLast, hxEq] at hdecomp
      have hxLen : ((script.drop 2).take 32).length = 32 := by simp [hlen]
      have hmod : (script.getD 65 0).toNat % 2 = 0 ∨ (script.getD 65 0).toNat % 2 = 1 := by omega
      rcases hmod with hpar | hpar
      · simp only [hpar, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hdecomp
        rw [hpar]
        refine ⟨hlen, Or.inl rfl, hxLen, ?_⟩
        simp only [Nat.add_zero, decompressScriptWith, hxLen, beq_self_eq_true, ↓reduceIte,
          hdecomp, hpkLen, hscriptEq]
      · simp only [hpar, show ((1 : Nat) == 1) = true from rfl, ↓reduceIte] at hdecomp
        rw [hpar]
        refine ⟨hlen, Or.inr rfl, hxLen, ?_⟩
        simp only [decompressScriptWith, hxLen, beq_self_eq_true, ↓reduceIte,
          hdecomp, hpkLen, hscriptEq]
    · cases hm
  · cases hm

/-- Templates 4 & 5 byte savings: valid uncompressed P2PK scripts shrink from 67 bytes to 33 bytes
    on wire (34-byte savings). -/
theorem p2pk_uncompressed_wire_size_savings (codec : PubKeyCodec) (pk : List UInt8)
    (hlen : pk.length = 65) (hhead : pk.getD 0 0 = 0x04)
    (hvalid : codec.isFullyValidUncompressed pk = true) :
    let script := [65] ++ pk ++ [OP_CHECKSIG]
    script.length = 67 ∧
    (serializeCompressedScriptWith codec script).length = 33 ∧
    (serializeCompressedScriptWith codec script).length + 34 = script.length := by
  dsimp only
  unfold serializeCompressedScriptWith
  rw [compressScript_p2pk_uncompressed codec pk hlen hhead hvalid]
  simp [hlen]

/-! ### Raw scripts (`nSize ≥ 6`, `script.length ≤ MAX_SCRIPT_SIZE`) -/

/-- `decompressScriptWith` only handles special templates (`nSize < 6`) and returns `none`
    for all raw script size tags (`nSize ≥ N_SPECIAL_SCRIPTS`). -/
theorem decompressScriptWith_ge_special_none (codec : PubKeyCodec) (nSize : Nat)
    (data : List UInt8) (hge : nSize ≥ N_SPECIAL_SCRIPTS) :
    decompressScriptWith codec nSize data = none := by
  unfold N_SPECIAL_SCRIPTS at hge
  match nSize with
  | 0 | 1 | 2 | 3 | 4 | 5 => omega
  | _ + 6 => rfl

/-- Raw script wire encoding: when `compressScriptWith codec script = none`,
    `serializeCompressedScriptWith` emits `VarInt(script.length + 6) ++ script`. -/
theorem serializeCompressedScriptWith_raw (codec : PubKeyCodec) (script : List UInt8)
    (hraw : compressScriptWith codec script = none) :
    serializeCompressedScriptWith codec script =
      writeVarIntU32 (UInt32.ofNat (script.length + N_SPECIAL_SCRIPTS)) ++ script := by
  unfold serializeCompressedScriptWith
  rw [hraw]

/-- Raw script roundtrip (`nSize ≥ 6`, `script.length ≤ MAX_SCRIPT_SIZE`):
    any script not matching a special template round-trips losslessly through
    `serializeCompressedScriptWith` / `unserializeCompressedScriptWith`. -/
theorem decompressScript_compressScript_raw (codec : PubKeyCodec) (script rest : List UInt8)
    (hraw : compressScriptWith codec script = none)
    (hlen : script.length ≤ MAX_SCRIPT_SIZE) :
    unserializeCompressedScriptWith codec (serializeCompressedScriptWith codec script ++ rest) =
      some (script, rest) := by
  rw [serializeCompressedScriptWith_raw codec script hraw, List.append_assoc]
  unfold unserializeCompressedScriptWith
  rw [varIntU32_roundtrip (UInt32.ofNat (script.length + N_SPECIAL_SCRIPTS)) (script ++ rest)]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have htoNat : (UInt32.ofNat (script.length + N_SPECIAL_SCRIPTS)).toNat =
      script.length + N_SPECIAL_SCRIPTS := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt]
    unfold MAX_SCRIPT_SIZE N_SPECIAL_SCRIPTS at *
    omega
  rw [htoNat]
  have hnotlt : ¬ (script.length + N_SPECIAL_SCRIPTS < N_SPECIAL_SCRIPTS) := by omega
  have hsub : script.length + N_SPECIAL_SCRIPTS - N_SPECIAL_SCRIPTS = script.length := by omega
  have hnotgt : ¬ (script.length > MAX_SCRIPT_SIZE) := by omega
  simp only [hnotlt, ↓reduceIte, hsub, hnotgt]
  exact readBytes_append script rest

/-- Any script longer than 67 bytes cannot match any of the 6 special templates. -/
theorem compressScriptWith_none_of_length_gt_67 (codec : PubKeyCodec) (script : List UInt8)
    (hlen : script.length > 67) :
    compressScriptWith codec script = none := by
  unfold compressScriptWith isToKeyID isToScriptID isToCompressedPubKey isToUncompressedPubKey
  have h25 : (script.length == 25) = false := by simp; omega
  have h23 : (script.length == 23) = false := by simp; omega
  have h35 : (script.length == 35) = false := by simp; omega
  have h67 : (script.length == 67) = false := by simp; omega
  simp [h25, h23, h35, h67]

/-! ### Unified bijection theorems across all 6 special templates and raw scripts -/

/-- Full specification of `compressScriptWith`: whenever a script matches a special template
    `(nSize, payload)`, we have `nSize < 6`, `payload.length = getSpecialScriptSize nSize`,
    `1 + payload.length < script.length`, and (under `PubKeyCodec.Lawful`)
    `decompressScriptWith codec nSize payload = some script`. -/
theorem compressScriptWith_spec (codec : PubKeyCodec) (hlaw : codec.Lawful)
    (script : List UInt8) (nSize : Nat) (payload : List UInt8)
    (hcomp : compressScriptWith codec script = some (nSize, payload)) :
    nSize < N_SPECIAL_SCRIPTS ∧
    payload.length = getSpecialScriptSize nSize ∧
    1 + payload.length < script.length ∧
    decompressScriptWith codec nSize payload = some script := by
  unfold compressScriptWith at hcomp
  cases h0 : isToKeyID script with
  | some p0 =>
    rw [h0] at hcomp
    cases hcomp
    rcases decompressScriptWith_of_isToKeyID codec script payload h0 with ⟨hslen, hlen, hdec⟩
    refine ⟨by unfold N_SPECIAL_SCRIPTS; omega, ?_, by omega, hdec⟩
    simp [getSpecialScriptSize, hlen]
  | none =>
    rw [h0] at hcomp
    cases h1 : isToScriptID script with
    | some p1 =>
      rw [h1] at hcomp
      cases hcomp
      rcases decompressScriptWith_of_isToScriptID codec script payload h1 with ⟨hslen, hlen, hdec⟩
      refine ⟨by unfold N_SPECIAL_SCRIPTS; omega, ?_, by omega, hdec⟩
      simp [getSpecialScriptSize, hlen]
    | none =>
      rw [h1] at hcomp
      cases h2 : isToCompressedPubKey script with
      | some p2 =>
        rw [h2] at hcomp
        cases hcomp
        rcases decompressScriptWith_of_isToCompressedPubKey codec script nSize payload h2 with
          ⟨hslen, hns, hlen, hdec⟩
        rcases hns with rfl | rfl
        · refine ⟨by unfold N_SPECIAL_SCRIPTS; omega, ?_, by omega, hdec⟩
          simp [getSpecialScriptSize, hlen]
        · refine ⟨by unfold N_SPECIAL_SCRIPTS; omega, ?_, by omega, hdec⟩
          simp [getSpecialScriptSize, hlen]
      | none =>
        rw [h2] at hcomp
        rcases decompressScriptWith_of_isToUncompressedPubKey codec hlaw script nSize payload hcomp with
          ⟨hslen, hns, hlen, hdec⟩
        rcases hns with rfl | rfl
        · refine ⟨by unfold N_SPECIAL_SCRIPTS; omega, ?_, by omega, hdec⟩
          simp [getSpecialScriptSize, hlen]
        · refine ⟨by unfold N_SPECIAL_SCRIPTS; omega, ?_, by omega, hdec⟩
          simp [getSpecialScriptSize, hlen]

/-- **Unified `CompressScript` / `DecompressScript` bijection (forward direction)**:
    for any lawful `PubKeyCodec` and any script compressing to `(nSize, payload)`,
    `decompressScriptWith` recovers `some script` exactly. -/
theorem decompressScriptWith_compressScriptWith (codec : PubKeyCodec) (hlaw : codec.Lawful)
    (script : List UInt8) (nSize : Nat) (payload : List UInt8)
    (hcomp : compressScriptWith codec script = some (nSize, payload)) :
    decompressScriptWith codec nSize payload = some script :=
  (compressScriptWith_spec codec hlaw script nSize payload hcomp).2.2.2

/-- **Unified roundtrip across all 6 special templates and raw scripts**:
    for any lawful `PubKeyCodec` and any `script` with `script.length ≤ MAX_SCRIPT_SIZE`,
    compressing into either a special template or raw representation and decompressing
    recovers `some script`. -/
theorem decompressScript_compressScript_unified (codec : PubKeyCodec) (hlaw : codec.Lawful)
    (script : List UInt8) (hlen : script.length ≤ MAX_SCRIPT_SIZE) :
    (match compressScriptWith codec script with
     | some (nSize, payload) => decompressScriptWith codec nSize payload
     | none => if script.length ≤ MAX_SCRIPT_SIZE then some script else none) =
      some script := by
  cases hcomp : compressScriptWith codec script with
  | some p =>
    rcases p with ⟨nSize, payload⟩
    exact decompressScriptWith_compressScriptWith codec hlaw script nSize payload hcomp
  | none =>
    simp [hlen]

/-- **Reverse bijection for templates 0–3** (P2PKH, P2SH, compressed P2PK):
    for any `nSize < 4`, decompressing `(nSize, data)` to `some script` implies
    `compressScriptWith codec script = some (nSize, data)`. -/
theorem compressScriptWith_decompressScriptWith_lt_4 (codec : PubKeyCodec)
    (nSize : Nat) (data script : List UInt8) (hn : nSize < 4)
    (hdec : decompressScriptWith codec nSize data = some script) :
    compressScriptWith codec script = some (nSize, data) := by
  match nSize with
  | 0 =>
    simp only [decompressScriptWith] at hdec
    split at hdec
    · next hlen =>
      cases hdec
      exact compressScript_p2pkh codec data (by simpa using hlen)
    · cases hdec
  | 1 =>
    simp only [decompressScriptWith] at hdec
    split at hdec
    · next hlen =>
      cases hdec
      exact compressScript_p2sh codec data (by simpa using hlen)
    · cases hdec
  | 2 =>
    simp only [decompressScriptWith] at hdec
    split at hdec
    · next hlen =>
      cases hdec
      exact compressScript_p2pk_compressed codec 0x02 (Or.inl rfl) data (by simpa using hlen)
    · cases hdec
  | 3 =>
    simp only [decompressScriptWith] at hdec
    split at hdec
    · next hlen =>
      cases hdec
      exact compressScript_p2pk_compressed codec 0x03 (Or.inr rfl) data (by simpa using hlen)
    · cases hdec
  | _ + 4 => omega

/-- **Reverse bijection for templates 4 & 5** (uncompressed P2PK):
    when `codec.decompress` produces a valid 65-byte uncompressed key whose X-coordinate
    and Y-parity match `(nSize, data)`, re-compressing recovers `(nSize, data)`. -/
theorem compressScriptWith_decompressScriptWith_uncompressed (codec : PubKeyCodec)
    (nSize : Nat) (data script : List UInt8) (hn : nSize = 4 ∨ nSize = 5)
    (hdec : decompressScriptWith codec nSize data = some script)
    (hsound : ∀ (tag : UInt8) (pk : List UInt8),
      (tag = 0x02 ∨ tag = 0x03) →
      data.length = 32 →
      codec.decompress tag data = some pk →
      pk.length = 65 ∧
      pk.getD 0 0 = 0x04 ∧
      codec.isFullyValidUncompressed pk = true ∧
      (pk.drop 1).take 32 = data ∧
      (pk.getD 64 0).toNat % 2 = (if tag == 0x03 then 1 else 0)) :
    compressScriptWith codec script = some (nSize, data) := by
  rcases hn with rfl | rfl
  · simp only [decompressScriptWith] at hdec
    split at hdec
    · next hlen =>
      have hlen' : data.length = 32 := by simpa using hlen
      cases hcd : codec.decompress 0x02 data with
      | none => rw [hcd] at hdec; cases hdec
      | some pk =>
        rw [hcd] at hdec
        dsimp only at hdec
        split at hdec
        · cases hdec
          rcases hsound 0x02 pk (Or.inl rfl) hlen' hcd with
            ⟨hpkLen, hhead, hvalid, hx, hpar⟩
          rw [compressScript_p2pk_uncompressed codec pk hpkLen hhead hvalid, hx, hpar]
          rfl
        · cases hdec
    · cases hdec
  · simp only [decompressScriptWith] at hdec
    split at hdec
    · next hlen =>
      have hlen' : data.length = 32 := by simpa using hlen
      cases hcd : codec.decompress 0x03 data with
      | none => rw [hcd] at hdec; cases hdec
      | some pk =>
        rw [hcd] at hdec
        dsimp only at hdec
        split at hdec
        · cases hdec
          rcases hsound 0x03 pk (Or.inr rfl) hlen' hcd with
            ⟨hpkLen, hhead, hvalid, hx, hpar⟩
          rw [compressScript_p2pk_uncompressed codec pk hpkLen hhead hvalid, hx, hpar]
          rfl
        · cases hdec
    · cases hdec

/-! ### Wire serialization roundtrip, oversize handling, and wire size bounds -/

/-- **Wire serialization roundtrip (`ScriptCompression::Ser` / `ScriptCompression::Unser`)**:
    for any lawful `PubKeyCodec`, any `script` with `script.length ≤ MAX_SCRIPT_SIZE`,
    and any trailing bytes `rest`, serializing and unserializing recovers `(script, rest)`. -/
theorem compressedScript_wire_roundtrip (codec : PubKeyCodec) (hlaw : codec.Lawful)
    (script rest : List UInt8) (hlen : script.length ≤ MAX_SCRIPT_SIZE) :
    unserializeCompressedScriptWith codec (serializeCompressedScriptWith codec script ++ rest) =
      some (script, rest) := by
  cases hcomp : compressScriptWith codec script with
  | none =>
    exact decompressScript_compressScript_raw codec script rest hcomp hlen
  | some p =>
    rcases p with ⟨nSize, payload⟩
    rcases compressScriptWith_spec codec hlaw script nSize payload hcomp with
      ⟨hnlt, hplen, _, hdec⟩
    unfold serializeCompressedScriptWith
    rw [hcomp]
    have hlt128 : nSize < 128 := by unfold N_SPECIAL_SCRIPTS at hnlt; omega
    have hvar : (UInt8.ofNat nSize :: payload) ++ rest =
        writeVarIntU32 (UInt32.ofNat nSize) ++ (payload ++ rest) := by
      rw [writeVarIntU32_of_lt_128 nSize hlt128]
      simp
    rw [hvar]
    unfold unserializeCompressedScriptWith
    rw [varIntU32_roundtrip (UInt32.ofNat nSize) (payload ++ rest)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    have htoNat : (UInt32.ofNat nSize).toNat = nSize := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [htoNat]
    simp only [hnlt, ↓reduceIte, ← hplen, readBytes_append, Option.bind_some, hdec]

/-- **Oversize script wire behavior (`ScriptCompression::Unser`)**:
    when the wire tag satisfies `nSize ≥ 6` and `nSize - 6 > MAX_SCRIPT_SIZE` and the
    stream has at least `nSize - 6` payload bytes, `unserializeCompressedScriptWith`
    skips `nSize - 6` bytes and returns `some ([OP_RETURN], rest)`. -/
theorem compressedScript_oversize_returns_op_return (codec : PubKeyCodec)
    (nSize : UInt32) (payload rest : List UInt8)
    (hge : nSize.toNat ≥ N_SPECIAL_SCRIPTS)
    (hover : nSize.toNat - N_SPECIAL_SCRIPTS > MAX_SCRIPT_SIZE)
    (hplen : payload.length = nSize.toNat - N_SPECIAL_SCRIPTS) :
    unserializeCompressedScriptWith codec (writeVarIntU32 nSize ++ payload ++ rest) =
      some ([OP_RETURN], rest) := by
  rw [List.append_assoc]
  unfold unserializeCompressedScriptWith
  rw [varIntU32_roundtrip nSize (payload ++ rest)]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hnotlt : ¬ (nSize.toNat < N_SPECIAL_SCRIPTS) := by omega
  have hover' : payload.length > MAX_SCRIPT_SIZE := by omega
  simp only [hnotlt, ↓reduceIte, ← hplen, hover', readBytes_append, Option.bind_some]

/-- Corollary: serializing and unserializing any oversized script (`MAX_SCRIPT_SIZE < script.length`,
    fitting in `uint32_t`) skips the script bytes and returns `some ([OP_RETURN], rest)`. -/
theorem compressedScript_oversize_script_returns_op_return (codec : PubKeyCodec)
    (script rest : List UInt8)
    (hover : MAX_SCRIPT_SIZE < script.length)
    (hu32 : script.length + N_SPECIAL_SCRIPTS < 2 ^ 32) :
    unserializeCompressedScriptWith codec (serializeCompressedScriptWith codec script ++ rest) =
      some ([OP_RETURN], rest) := by
  have hgt67 : script.length > 67 := by unfold MAX_SCRIPT_SIZE at hover; omega
  have hraw := compressScriptWith_none_of_length_gt_67 codec script hgt67
  rw [serializeCompressedScriptWith_raw codec script hraw]
  have htoNat : (UInt32.ofNat (script.length + N_SPECIAL_SCRIPTS)).toNat =
      script.length + N_SPECIAL_SCRIPTS := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hu32]
  exact compressedScript_oversize_returns_op_return codec
    (UInt32.ofNat (script.length + N_SPECIAL_SCRIPTS)) script rest
    (by rw [htoNat]; omega)
    (by rw [htoNat]; omega)
    (by rw [htoNat]; omega)

/-- Non-throwing failure behavior for invalid special templates (`nSize ∈ {4, 5}` with
    invalid compressed pubkey): `unserializeCompressedScriptWith` consumes the payload
    and returns `some ([], rest)`. -/
theorem compressedScript_invalid_special_returns_empty (codec : PubKeyCodec)
    (nSize : Nat) (payload rest : List UInt8)
    (hnlt : nSize < N_SPECIAL_SCRIPTS)
    (hplen : payload.length = getSpecialScriptSize nSize)
    (hfail : decompressScriptWith codec nSize payload = none) :
    unserializeCompressedScriptWith codec (UInt8.ofNat nSize :: payload ++ rest) =
      some ([], rest) := by
  have hlt128 : nSize < 128 := by unfold N_SPECIAL_SCRIPTS at hnlt; omega
  have hvar : UInt8.ofNat nSize :: payload ++ rest =
      writeVarIntU32 (UInt32.ofNat nSize) ++ (payload ++ rest) := by
    rw [writeVarIntU32_of_lt_128 nSize hlt128]
    simp
  rw [hvar]
  unfold unserializeCompressedScriptWith
  rw [varIntU32_roundtrip (UInt32.ofNat nSize) (payload ++ rest)]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have htoNat : (UInt32.ofNat nSize).toNat = nSize := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [htoNat]
  simp only [hnlt, ↓reduceIte, ← hplen, readBytes_append, Option.bind_some, hfail]

private theorem isToUncompressedPubKey_len (codec : PubKeyCodec) (script : List UInt8)
    (nSize : Nat) (xBytes : List UInt8)
    (hm : isToUncompressedPubKey codec script = some (nSize, xBytes)) :
    script.length = 67 ∧ xBytes.length = 32 := by
  unfold isToUncompressedPubKey at hm
  split at hm
  · next hcond =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hlen : script.length = 67 := hcond.1.1.1
    dsimp only at hm
    split at hm
    · cases hm
      exact ⟨hlen, by simp [hlen]⟩
    · cases hm
  · cases hm

/-- Strict compression guarantee: every script matching one of the 6 special templates
    (P2PKH, P2SH, compressed P2PK, uncompressed P2PK) serializes to strictly fewer
    bytes than its uncompressed script length (independently of `PubKeyCodec.Lawful`). -/
theorem compressedScript_special_strictly_shorter (codec : PubKeyCodec)
    (script : List UInt8) (nSize : Nat) (payload : List UInt8)
    (hcomp : compressScriptWith codec script = some (nSize, payload)) :
    (serializeCompressedScriptWith codec script).length < script.length := by
  unfold serializeCompressedScriptWith
  rw [hcomp]
  simp only [List.length_cons]
  unfold compressScriptWith at hcomp
  cases h0 : isToKeyID script with
  | some p0 =>
    rw [h0] at hcomp; cases hcomp
    rcases decompressScriptWith_of_isToKeyID codec script payload h0 with ⟨hslen, hlen, _⟩
    omega
  | none =>
    rw [h0] at hcomp
    cases h1 : isToScriptID script with
    | some p1 =>
      rw [h1] at hcomp; cases hcomp
      rcases decompressScriptWith_of_isToScriptID codec script payload h1 with ⟨hslen, hlen, _⟩
      omega
    | none =>
      rw [h1] at hcomp
      cases h2 : isToCompressedPubKey script with
      | some p2 =>
        rw [h2] at hcomp; cases hcomp
        rcases decompressScriptWith_of_isToCompressedPubKey codec script nSize payload h2 with
          ⟨hslen, _, hlen, _⟩
        omega
      | none =>
        rw [h2] at hcomp
        rcases isToUncompressedPubKey_len codec script nSize payload hcomp with ⟨hslen, hlen⟩
        omega

/-- Tight wire-size bound: for any script with `script.length ≤ MAX_SCRIPT_SIZE`,
    compressed serialization uses at most `2 + script.length` bytes (since
    `VarInt(10006)` is 2 bytes, and special templates are strictly shorter). -/
theorem compressedScript_wire_size_bound_tight (codec : PubKeyCodec)
    (script : List UInt8) (hlen : script.length ≤ MAX_SCRIPT_SIZE) :
    (serializeCompressedScriptWith codec script).length ≤ 2 + script.length := by
  cases hcomp : compressScriptWith codec script with
  | some p =>
    rcases p with ⟨nSize, payload⟩
    have hlt := compressedScript_special_strictly_shorter codec script nSize payload hcomp
    omega
  | none =>
    rw [serializeCompressedScriptWith_raw codec script hcomp, List.length_append]
    have htoNat : (UInt32.ofNat (script.length + N_SPECIAL_SCRIPTS)).toNat ≤ 16511 := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt]
      · unfold MAX_SCRIPT_SIZE N_SPECIAL_SCRIPTS at *; omega
      · unfold MAX_SCRIPT_SIZE N_SPECIAL_SCRIPTS at *; omega
    have hvarLen := writeVarIntU32_length_le_two
      (UInt32.ofNat (script.length + N_SPECIAL_SCRIPTS)) htoNat
    omega

/-- **Wire-size upper bound**: for any script with `script.length ≤ MAX_SCRIPT_SIZE`,
    `(serializeCompressedScriptWith codec script).length ≤ 3 + script.length`. -/
theorem compressedScript_wire_size_bound (codec : PubKeyCodec)
    (script : List UInt8) (hlen : script.length ≤ MAX_SCRIPT_SIZE) :
    (serializeCompressedScriptWith codec script).length ≤ 3 + script.length := by
  have htight := compressedScript_wire_size_bound_tight codec script hlen
  omega

end UtxoSer
