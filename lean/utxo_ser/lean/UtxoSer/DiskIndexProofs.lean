import UtxoSer.Types
import UtxoSer.DiskIndex
import UtxoSer.CostBounds
import ConsensusSer.VarInt
import ConsensusSer.BlockSer

namespace UtxoSer

/-! ### Auxiliary bitflag and header well-formedness lemmas -/

private theorem uint32_or_eq_zero_iff (a b : UInt32) :
    (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hbv : (a.toBitVec ||| b.toBitVec) = 0#32 := congrArg UInt32.toBitVec h
    constructor
    · apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbit := congrArg (fun v => v.getLsbD i) hbv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hbit
      simp [hbit.1]
    · apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbit := congrArg (fun v => v.getLsbD i) hbv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hbit
      simp [hbit.2]
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem status_have_or_eq_mask (s : UInt32) :
    ((s &&& BLOCK_HAVE_DATA) != 0 || (s &&& BLOCK_HAVE_UNDO) != 0) =
      ((s &&& BLOCK_HAVE_MASK) != 0) := by
  have hdist : s &&& BLOCK_HAVE_MASK = (s &&& BLOCK_HAVE_DATA) ||| (s &&& BLOCK_HAVE_UNDO) := by
    unfold BLOCK_HAVE_MASK
    apply UInt32.eq_of_toBitVec_eq
    simp [BitVec.and_or_distrib_left]
  rw [hdist]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, uint32_or_eq_zero_iff]
  by_cases hd : s &&& BLOCK_HAVE_DATA = 0 <;> by_cases hu : s &&& BLOCK_HAVE_UNDO = 0 <;>
    simp [hd, hu]

private theorem dummyVersion_nonneg : 0 ≤ DISK_BLOCK_INDEX_DUMMY_VERSION.toInt := by
  decide

/-! ### `FlatFilePos` serialization theorems -/

/-- Every well-formed `FlatFilePos` (`0 ≤ p.nFile.toInt`) round-trips losslessly through
    `serializeFlatFilePos` / `unserializeFlatFilePos`. -/
theorem flatFilePos_roundtrip (p : FlatFilePos) (rest : List UInt8)
    (hwf : p.WellFormed) :
    unserializeFlatFilePos (serializeFlatFilePos p ++ rest) = some (p, rest) := by
  unfold serializeFlatFilePos unserializeFlatFilePos
  rw [List.append_assoc]
  rw [varIntInt32NonNeg_roundtrip p.nFile _ hwf]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [ConsensusSer.varIntDefault_roundtrip p.nPos rest]
  simp

/-- Canonical encoding uniqueness and well-formedness for `unserializeFlatFilePos`:
    any decodable stream yields a non-negative `nFile` and has exact prefix
    `serializeFlatFilePos p`. -/
theorem flatFilePos_canonical (bs : List UInt8) (p : FlatFilePos) (rest : List UInt8)
    (h : unserializeFlatFilePos bs = some (p, rest)) :
    0 ≤ p.nFile.toInt ∧ bs = serializeFlatFilePos p ++ rest := by
  unfold unserializeFlatFilePos at h
  cases h1 : readVarIntInt32NonNeg bs with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨nFile, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
    cases h2 : ConsensusSer.readVarIntDefault bs1 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨nPos, bs2⟩
      simp only [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hnn := varIntInt32NonNeg_nonneg bs nFile bs1 h1
      have hc1 := varIntInt32NonNeg_canonical bs nFile bs1 h1
      have hc2 := ConsensusSer.varIntDefault_canonical bs1 nPos bs2 h2
      refine ⟨hnn, ?_⟩
      unfold serializeFlatFilePos
      rw [hc1, hc2, List.append_assoc]

/-! ### `CDiskBlockIndex` serialization theorems -/

/-- Every well-formed `DiskBlockIndex` round-trips losslessly through `serializeDiskBlockIndex` /
    `unserializeDiskBlockIndex` across all four combinations of `BLOCK_HAVE_DATA` × `BLOCK_HAVE_UNDO`. -/
theorem diskBlockIndex_roundtrip (idx : DiskBlockIndex) (rest : List UInt8)
    (hwf : idx.WellFormed) :
    unserializeDiskBlockIndex (serializeDiskBlockIndex idx ++ rest) = some (idx, rest) := by
  rcases hwf with ⟨hHeight, hFileNonneg, hFileZero, hDataZero, hUndoZero, hHdrWf⟩
  unfold serializeDiskBlockIndex unserializeDiskBlockIndex
  simp only [List.append_assoc]
  rw [varIntInt32NonNeg_roundtrip DISK_BLOCK_INDEX_DUMMY_VERSION _ dummyVersion_nonneg]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [varIntInt32NonNeg_roundtrip idx.nHeight _ hHeight]
  simp only [Option.bind_some]
  rw [varIntU32_roundtrip idx.nStatus]
  simp only [Option.bind_some]
  rw [varIntU32_roundtrip idx.nTx]
  simp only [Option.bind_some]
  have hmask := status_have_or_eq_mask idx.nStatus
  cases hData : ((idx.nStatus &&& BLOCK_HAVE_DATA) != 0) <;>
    cases hUndo : ((idx.nStatus &&& BLOCK_HAVE_UNDO) != 0)
  · -- Neither BLOCK_HAVE_DATA nor BLOCK_HAVE_UNDO
    have hMaskFalse : ((idx.nStatus &&& BLOCK_HAVE_MASK) != 0) = false := by
      rw [← hmask, hData, hUndo]; rfl
    have hMaskEq : ((idx.nStatus &&& BLOCK_HAVE_MASK) == 0) = true := by
      simpa [bne] using hMaskFalse
    have hDataEq : ((idx.nStatus &&& BLOCK_HAVE_DATA) == 0) = true := by
      simpa [bne] using hData
    have hUndoEq : ((idx.nStatus &&& BLOCK_HAVE_UNDO) == 0) = true := by
      simpa [bne] using hUndo
    have hf0 : idx.nFile = 0 := hFileZero hMaskEq
    have hd0 : idx.nDataPos = 0 := hDataZero hDataEq
    have hu0 : idx.nUndoPos = 0 := hUndoZero hUndoEq
    simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    rw [ConsensusSer.blockHeader_roundtrip idx.header rest hHdrWf.1 hHdrWf.2]
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, and_true]
    cases idx; simp_all
  · -- Only BLOCK_HAVE_UNDO
    have hMaskTrue : ((idx.nStatus &&& BLOCK_HAVE_MASK) != 0) = true := by
      rw [← hmask, hData, hUndo]; rfl
    have hDataEq : ((idx.nStatus &&& BLOCK_HAVE_DATA) == 0) = true := by
      simpa [bne] using hData
    have hfnn : 0 ≤ idx.nFile.toInt := hFileNonneg hMaskTrue
    have hd0 : idx.nDataPos = 0 := hDataZero hDataEq
    simp only [Bool.false_or, ↓reduceIte, Bool.false_eq_true, List.nil_append]
    rw [varIntInt32NonNeg_roundtrip idx.nFile _ hfnn]
    simp only [Option.bind_some]
    rw [ConsensusSer.varIntDefault_roundtrip idx.nUndoPos]
    simp only [Option.bind_some]
    rw [ConsensusSer.blockHeader_roundtrip idx.header rest hHdrWf.1 hHdrWf.2]
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, and_true]
    cases idx; simp_all
  · -- Only BLOCK_HAVE_DATA
    have hMaskTrue : ((idx.nStatus &&& BLOCK_HAVE_MASK) != 0) = true := by
      rw [← hmask, hData, hUndo]; rfl
    have hUndoEq : ((idx.nStatus &&& BLOCK_HAVE_UNDO) == 0) = true := by
      simpa [bne] using hUndo
    have hfnn : 0 ≤ idx.nFile.toInt := hFileNonneg hMaskTrue
    have hu0 : idx.nUndoPos = 0 := hUndoZero hUndoEq
    simp only [Bool.true_or, ↓reduceIte, Bool.false_eq_true, List.nil_append]
    rw [varIntInt32NonNeg_roundtrip idx.nFile _ hfnn]
    simp only [Option.bind_some]
    rw [ConsensusSer.varIntDefault_roundtrip idx.nDataPos]
    simp only [Option.bind_some]
    rw [ConsensusSer.blockHeader_roundtrip idx.header rest hHdrWf.1 hHdrWf.2]
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, and_true]
    cases idx; simp_all
  · -- Both BLOCK_HAVE_DATA and BLOCK_HAVE_UNDO
    have hMaskTrue : ((idx.nStatus &&& BLOCK_HAVE_MASK) != 0) = true := by
      rw [← hmask, hData, hUndo]; rfl
    have hfnn : 0 ≤ idx.nFile.toInt := hFileNonneg hMaskTrue
    simp only [Bool.true_or, ↓reduceIte]
    rw [varIntInt32NonNeg_roundtrip idx.nFile _ hfnn]
    simp only [Option.bind_some]
    rw [ConsensusSer.varIntDefault_roundtrip idx.nDataPos]
    simp only [Option.bind_some]
    rw [ConsensusSer.varIntDefault_roundtrip idx.nUndoPos]
    simp only [Option.bind_some]
    rw [ConsensusSer.blockHeader_roundtrip idx.header rest hHdrWf.1 hHdrWf.2]
    simp only [Option.bind_some]

/-- The embedded `BlockHeader` of any well-formed `DiskBlockIndex` serializes to exactly 80 bytes. -/
theorem diskBlockIndex_header_80 (idx : DiskBlockIndex) (hwf : idx.WellFormed) :
    (ConsensusSer.serializeBlockHeader idx.header).length = 80 :=
  ConsensusSer.blockHeader_len_80 idx.header hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2

/-- Every `DiskBlockIndex` produced by `unserializeDiskBlockIndex` satisfies full `WellFormed`:
    non-negative height, non-negative `nFile` when present, zeroed omitted fields, and a
    well-formed 80-byte `BlockHeader`. -/
theorem diskBlockIndex_unserialize_wellFormed
    (bs : List UInt8) (idx : DiskBlockIndex) (rest : List UInt8)
    (h : unserializeDiskBlockIndex bs = some (idx, rest)) :
    idx.WellFormed := by
  unfold unserializeDiskBlockIndex at h
  cases h0 : readVarIntInt32NonNeg bs with
  | none => simp [h0] at h
  | some p0 =>
    rcases p0 with ⟨dummyVer, bs0⟩
    simp only [h0, Option.bind_eq_bind, Option.bind_some] at h
    cases h1 : readVarIntInt32NonNeg bs0 with
    | none => simp [h1] at h
    | some p1 =>
      rcases p1 with ⟨nHeight, bs1⟩
      simp only [h1, Option.bind_some] at h
      cases h2 : readVarIntU32 bs1 with
      | none => simp [h2] at h
      | some p2 =>
        rcases p2 with ⟨nStatus, bs2⟩
        simp only [h2, Option.bind_some] at h
        cases h3 : readVarIntU32 bs2 with
        | none => simp [h3] at h
        | some p3 =>
          rcases p3 with ⟨nTx, bs3⟩
          simp only [h3, Option.bind_some] at h
          have hHeightNn := varIntInt32NonNeg_nonneg bs0 nHeight bs1 h1
          have hmask := status_have_or_eq_mask nStatus
          cases hData : ((nStatus &&& BLOCK_HAVE_DATA) != 0) <;>
            cases hUndo : ((nStatus &&& BLOCK_HAVE_UNDO) != 0)
          · -- Neither BLOCK_HAVE_DATA nor BLOCK_HAVE_UNDO
            have hMaskFalse : ((nStatus &&& BLOCK_HAVE_MASK) != 0) = false := by
              rw [← hmask, hData, hUndo]; rfl
            simp only [hData, hUndo, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
            cases hHdrStep : ConsensusSer.unserializeBlockHeader bs3 with
            | none => simp [hHdrStep] at h
            | some p7 =>
              rcases p7 with ⟨header, bs7⟩
              simp only [hHdrStep, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              refine ⟨hHeightNn, ?_, ?_, ?_, ?_,
                ConsensusSer.unserializeBlockHeader_wellFormed hHdrStep⟩
              · intro hne; rw [hMaskFalse] at hne; exact Bool.noConfusion hne
              · intro _; rfl
              · intro _; rfl
              · intro _; rfl
          · -- Only BLOCK_HAVE_UNDO
            have hMaskTrue : ((nStatus &&& BLOCK_HAVE_MASK) != 0) = true := by
              rw [← hmask, hData, hUndo]; rfl
            simp only [hData, hUndo, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
            cases hFileStep : readVarIntInt32NonNeg bs3 with
            | none => simp [hFileStep] at h
            | some p4 =>
              rcases p4 with ⟨nFile, bs4⟩
              simp only [hFileStep, Option.bind_some] at h
              cases hUndoStep : ConsensusSer.readVarIntDefault bs4 with
              | none => simp [hUndoStep] at h
              | some p6 =>
                rcases p6 with ⟨nUndoPos, bs6⟩
                simp only [hUndoStep, Option.bind_some] at h
                cases hHdrStep : ConsensusSer.unserializeBlockHeader bs6 with
                | none => simp [hHdrStep] at h
                | some p7 =>
                  rcases p7 with ⟨header, bs7⟩
                  simp only [hHdrStep, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  refine ⟨hHeightNn, ?_, ?_, ?_, ?_,
                    ConsensusSer.unserializeBlockHeader_wellFormed hHdrStep⟩
                  · intro _; exact varIntInt32NonNeg_nonneg bs3 nFile bs4 hFileStep
                  · intro heq; simp [bne, heq] at hMaskTrue
                  · intro _; rfl
                  · intro heq; simp [bne, heq] at hUndo
          · -- Only BLOCK_HAVE_DATA
            have hMaskTrue : ((nStatus &&& BLOCK_HAVE_MASK) != 0) = true := by
              rw [← hmask, hData, hUndo]; rfl
            simp only [hData, hUndo, Bool.true_or, Bool.false_eq_true, ↓reduceIte] at h
            cases hFileStep : readVarIntInt32NonNeg bs3 with
            | none => simp [hFileStep] at h
            | some p4 =>
              rcases p4 with ⟨nFile, bs4⟩
              simp only [hFileStep, Option.bind_some] at h
              cases hDataStep : ConsensusSer.readVarIntDefault bs4 with
              | none => simp [hDataStep] at h
              | some p5 =>
                rcases p5 with ⟨nDataPos, bs5⟩
                simp only [hDataStep, Option.bind_some] at h
                cases hHdrStep : ConsensusSer.unserializeBlockHeader bs5 with
                | none => simp [hHdrStep] at h
                | some p7 =>
                  rcases p7 with ⟨header, bs7⟩
                  simp only [hHdrStep, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  refine ⟨hHeightNn, ?_, ?_, ?_, ?_,
                    ConsensusSer.unserializeBlockHeader_wellFormed hHdrStep⟩
                  · intro _; exact varIntInt32NonNeg_nonneg bs3 nFile bs4 hFileStep
                  · intro heq; simp [bne, heq] at hMaskTrue
                  · intro heq; simp [bne, heq] at hData
                  · intro _; rfl
          · -- Both BLOCK_HAVE_DATA and BLOCK_HAVE_UNDO
            have hMaskTrue : ((nStatus &&& BLOCK_HAVE_MASK) != 0) = true := by
              rw [← hmask, hData, hUndo]; rfl
            simp only [hData, hUndo, Bool.true_or, ↓reduceIte] at h
            cases hFileStep : readVarIntInt32NonNeg bs3 with
            | none => simp [hFileStep] at h
            | some p4 =>
              rcases p4 with ⟨nFile, bs4⟩
              simp only [hFileStep, Option.bind_some] at h
              cases hDataStep : ConsensusSer.readVarIntDefault bs4 with
              | none => simp [hDataStep] at h
              | some p5 =>
                rcases p5 with ⟨nDataPos, bs5⟩
                simp only [hDataStep, Option.bind_some] at h
                cases hUndoStep : ConsensusSer.readVarIntDefault bs5 with
                | none => simp [hUndoStep] at h
                | some p6 =>
                  rcases p6 with ⟨nUndoPos, bs6⟩
                  simp only [hUndoStep, Option.bind_some] at h
                  cases hHdrStep : ConsensusSer.unserializeBlockHeader bs6 with
                  | none => simp [hHdrStep] at h
                  | some p7 =>
                    rcases p7 with ⟨header, bs7⟩
                    simp only [hHdrStep, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    refine ⟨hHeightNn, ?_, ?_, ?_, ?_,
                      ConsensusSer.unserializeBlockHeader_wellFormed hHdrStep⟩
                    · intro _; exact varIntInt32NonNeg_nonneg bs3 nFile bs4 hFileStep
                    · intro heq; simp [bne, heq] at hMaskTrue
                    · intro heq; simp [bne, heq] at hData
                    · intro heq; simp [bne, heq] at hUndo

/-- `unserializeDiskBlockIndex` always produces a well-formed 80-byte `BlockHeader`
    (`prevBlock.length = 32 ∧ merkleRoot.length = 32`). -/
theorem diskBlockIndex_unserialize_preserves_header_wf
    (bs : List UInt8) (idx : DiskBlockIndex) (rest : List UInt8)
    (h : unserializeDiskBlockIndex bs = some (idx, rest)) :
    idx.header.WellFormed :=
  (diskBlockIndex_unserialize_wellFormed bs idx rest h).2.2.2.2.2

/-- Omitted conditional fields of `CDiskBlockIndex` are always zeroed on unserialization:
    - when `BLOCK_HAVE_DATA` is clear, `nDataPos = 0`;
    - when `BLOCK_HAVE_UNDO` is clear, `nUndoPos = 0`;
    - when both `BLOCK_HAVE_DATA` and `BLOCK_HAVE_UNDO` are clear (`BLOCK_HAVE_MASK`), `nFile = 0`. -/
theorem diskBlockIndex_omitted_fields_zero
    (bs : List UInt8) (idx : DiskBlockIndex) (rest : List UInt8)
    (h : unserializeDiskBlockIndex bs = some (idx, rest)) :
    ((idx.nStatus &&& BLOCK_HAVE_DATA) == 0 → idx.nDataPos = 0) ∧
    ((idx.nStatus &&& BLOCK_HAVE_UNDO) == 0 → idx.nUndoPos = 0) ∧
    ((idx.nStatus &&& BLOCK_HAVE_MASK) == 0 → idx.nFile = 0) := by
  have hwf := diskBlockIndex_unserialize_wellFormed bs idx rest h
  exact ⟨hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.1⟩

/-- Alignment with `components/blockstorage/specs/BlockStorage_If.tla`'s `AbsUndoSubsetData`
    (`absHaveUndo ⊆ absHaveData`) 3-state invariant:
    under `hasUndo = true → hasData = true`:
    1. `serializeDiskBlockIndex` / `unserializeDiskBlockIndex` round-trip losslessly;
    2. `hasFile` (`BLOCK_HAVE_DATA || BLOCK_HAVE_UNDO`, i.e., `BLOCK_HAVE_MASK`) is equivalent
       to `hasData`;
    3. every well-formed `DiskBlockIndex` falls into one of the three reachable states:
       - `(F, F)` pruned / headers-only: `nFile`, `nDataPos`, and `nUndoPos` are all omitted
         on disk and unserialize as `0`;
       - `(T, F)` block-only: `nFile` and `nDataPos` are serialized & preserved while
         `nUndoPos` is omitted on disk and unserializes as `0`;
       - `(T, T)` block+undo: `nFile`, `nDataPos`, and `nUndoPos` are all serialized &
         preserved. -/
theorem diskBlockIndex_undo_subset_data_roundtrip
    (idx : DiskBlockIndex) (rest : List UInt8)
    (hwf : idx.WellFormed)
    (hSub : ((idx.nStatus &&& BLOCK_HAVE_UNDO) != 0) = true →
            ((idx.nStatus &&& BLOCK_HAVE_DATA) != 0) = true) :
    let hasData := (idx.nStatus &&& BLOCK_HAVE_DATA) != 0
    let hasUndo := (idx.nStatus &&& BLOCK_HAVE_UNDO) != 0
    let prefixBytes :=
      writeVarIntInt32NonNeg DISK_BLOCK_INDEX_DUMMY_VERSION ++
        writeVarIntInt32NonNeg idx.nHeight ++
        writeVarIntU32 idx.nStatus ++
        writeVarIntU32 idx.nTx
    let hdrBytes := ConsensusSer.serializeBlockHeader idx.header
    unserializeDiskBlockIndex (serializeDiskBlockIndex idx ++ rest) = some (idx, rest) ∧
    ((hasData || hasUndo) = hasData) ∧
    (((idx.nStatus &&& BLOCK_HAVE_MASK) != 0) = hasData) ∧
    ((hasData = false ∧ hasUndo = false ∧
        serializeDiskBlockIndex idx = prefixBytes ++ hdrBytes ∧
        idx.nFile = 0 ∧ idx.nDataPos = 0 ∧ idx.nUndoPos = 0) ∨
     (hasData = true ∧ hasUndo = false ∧
        serializeDiskBlockIndex idx =
          prefixBytes ++ writeVarIntInt32NonNeg idx.nFile ++
            ConsensusSer.writeVarIntDefault idx.nDataPos ++ hdrBytes ∧
        0 ≤ idx.nFile.toInt ∧ idx.nUndoPos = 0) ∨
     (hasData = true ∧ hasUndo = true ∧
        serializeDiskBlockIndex idx =
          prefixBytes ++ writeVarIntInt32NonNeg idx.nFile ++
            ConsensusSer.writeVarIntDefault idx.nDataPos ++
            ConsensusSer.writeVarIntDefault idx.nUndoPos ++ hdrBytes ∧
        0 ≤ idx.nFile.toInt)) := by
  intro hasData hasUndo prefixBytes hdrBytes
  have hrt := diskBlockIndex_roundtrip idx rest hwf
  have hmask := status_have_or_eq_mask idx.nStatus
  rcases hwf with ⟨_hHeight, hFileNonneg, hFileZero, hDataZero, hUndoZero, _hHdrWf⟩
  cases hData : ((idx.nStatus &&& BLOCK_HAVE_DATA) != 0) <;>
    cases hUndo : ((idx.nStatus &&& BLOCK_HAVE_UNDO) != 0)
  · -- (F, F): pruned / headers-only
    have hMaskFalse : ((idx.nStatus &&& BLOCK_HAVE_MASK) != 0) = false := by
      rw [← hmask, hData, hUndo]; rfl
    have hMaskEq : ((idx.nStatus &&& BLOCK_HAVE_MASK) == 0) = true := by
      simpa [bne] using hMaskFalse
    have hDataEq : ((idx.nStatus &&& BLOCK_HAVE_DATA) == 0) = true := by
      simpa [bne] using hData
    have hUndoEq : ((idx.nStatus &&& BLOCK_HAVE_UNDO) == 0) = true := by
      simpa [bne] using hUndo
    refine ⟨hrt, ?_, ?_, Or.inl ⟨hData, hUndo, ?_, hFileZero hMaskEq, hDataZero hDataEq, hUndoZero hUndoEq⟩⟩
    · simp only [hasData, hasUndo, hData, hUndo, Bool.or_false]
    · simp only [hasData, hData, hMaskFalse]
    · simp only [serializeDiskBlockIndex, prefixBytes, hdrBytes, hData, hUndo,
        Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.append_assoc]
  · -- (F, T): unreachable under AbsUndoSubsetData
    exact absurd (hSub hUndo) (by rw [hData]; decide)
  · -- (T, F): block data only
    have hMaskTrue : ((idx.nStatus &&& BLOCK_HAVE_MASK) != 0) = true := by
      rw [← hmask, hData, hUndo]; rfl
    have hUndoEq : ((idx.nStatus &&& BLOCK_HAVE_UNDO) == 0) = true := by
      simpa [bne] using hUndo
    refine ⟨hrt, ?_, ?_, Or.inr (Or.inl ⟨hData, hUndo, ?_, hFileNonneg hMaskTrue, hUndoZero hUndoEq⟩)⟩
    · simp only [hasData, hasUndo, hData, hUndo, Bool.true_or]
    · simp only [hasData, hData, hMaskTrue]
    · simp only [serializeDiskBlockIndex, prefixBytes, hdrBytes, hData, hUndo,
        Bool.true_or, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.append_assoc]
  · -- (T, T): block data + undo
    have hMaskTrue : ((idx.nStatus &&& BLOCK_HAVE_MASK) != 0) = true := by
      rw [← hmask, hData, hUndo]; rfl
    refine ⟨hrt, ?_, ?_, Or.inr (Or.inr ⟨hData, hUndo, ?_, hFileNonneg hMaskTrue⟩)⟩
    · simp only [hasData, hasUndo, hData, hUndo, Bool.true_or]
    · simp only [hasData, hData, hMaskTrue]
    · simp only [serializeDiskBlockIndex, prefixBytes, hdrBytes, hData, hUndo,
        Bool.true_or, ↓reduceIte, List.append_assoc]

/-- Tighter wire-byte ceiling for any well-formed pruned/headers-only `DiskBlockIndex`
    (`¬BLOCK_HAVE_DATA ∧ ¬BLOCK_HAVE_UNDO`): omitting the three optional VarInt fields
    (`nFile ≤ 5`, `nDataPos ≤ 10`, `nUndoPos ≤ 10`, totaling `FLAT_FILE_POS_MAX_BYTES + 10 = 25`
    bytes) bounds the serialized wire length by `DISK_BLOCK_INDEX_PRUNED_MAX_BYTES = 100`, with
    `DISK_BLOCK_INDEX_PRUNED_MAX_BYTES + (FLAT_FILE_POS_MAX_BYTES + 10) = DISK_BLOCK_INDEX_MAX_BYTES`. -/
theorem diskBlockIndex_pruned_max_wire_bytes
    (idx : DiskBlockIndex)
    (hwf : idx.WellFormed)
    (hNoData : ((idx.nStatus &&& BLOCK_HAVE_DATA) != 0) = false)
    (hNoUndo : ((idx.nStatus &&& BLOCK_HAVE_UNDO) != 0) = false) :
    (serializeDiskBlockIndex idx).length ≤ DISK_BLOCK_INDEX_PRUNED_MAX_BYTES ∧
    DISK_BLOCK_INDEX_PRUNED_MAX_BYTES + (FLAT_FILE_POS_MAX_BYTES + 10) =
      DISK_BLOCK_INDEX_MAX_BYTES := by
  refine ⟨?_, diskBlockIndex_pruned_lt_full.2⟩
  unfold serializeDiskBlockIndex DISK_BLOCK_INDEX_PRUNED_MAX_BYTES
  simp only [hNoData, hNoUndo, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    List.append_nil, List.length_append]
  have hver := writeVarIntInt32NonNeg_length_le_5 DISK_BLOCK_INDEX_DUMMY_VERSION
  have hht := writeVarIntInt32NonNeg_length_le_5 idx.nHeight
  have hst := writeVarIntU32_length_le_5 idx.nStatus
  have htx := writeVarIntU32_length_le_5 idx.nTx
  have hhdr := diskBlockIndex_header_80 idx hwf
  omega

theorem diskBlockIndex_pruned_max_wire_bytes_le
    (idx : DiskBlockIndex)
    (h : idx.WellFormed ∧
         ((idx.nStatus &&& BLOCK_HAVE_DATA) != 0) = false ∧
         ((idx.nStatus &&& BLOCK_HAVE_UNDO) != 0) = false) :
    (serializeDiskBlockIndex idx).length ≤ DISK_BLOCK_INDEX_PRUNED_MAX_BYTES :=
  (diskBlockIndex_pruned_max_wire_bytes idx h.1 h.2.1 h.2.2).1

end UtxoSer
