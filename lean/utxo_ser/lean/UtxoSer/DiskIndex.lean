import UtxoSer.Types
import ConsensusSer.VarInt
import ConsensusSer.BlockSer

namespace UtxoSer

/-! ### `FlatFilePos` serialization (`src/flatfile.h:14-35`) -/

/-- Serialize a `FlatFilePos` (`VARINT_MODE(nFile, NONNEGATIVE_SIGNED)`, `VARINT(nPos)`). -/
def serializeFlatFilePos (pos : FlatFilePos) : List UInt8 :=
  writeVarIntInt32NonNeg pos.nFile ++ ConsensusSer.writeVarIntDefault pos.nPos

/-- Unserialize a `FlatFilePos` (`src/flatfile.h:19`). -/
def unserializeFlatFilePos (bs : List UInt8) : Option (FlatFilePos × List UInt8) := do
  let (nFile, bs) ← readVarIntInt32NonNeg bs
  let (nPos, bs) ← ConsensusSer.readVarIntDefault bs
  some ({ nFile, nPos }, bs)

/-! ### `CDiskBlockIndex` serialization (`src/chain.h:321-380`) -/

/-- Extract block data file position (`CBlockIndex::GetBlockPos`, `src/chain.h:167-176`). -/
def DiskBlockIndex.getBlockPos (idx : DiskBlockIndex) : FlatFilePos :=
  if (idx.nStatus &&& BLOCK_HAVE_DATA) != 0 then
    { nFile := idx.nFile, nPos := idx.nDataPos }
  else
    { nFile := -1, nPos := 0 }

/-- Extract block undo file position (`CBlockIndex::GetUndoPos`, `src/chain.h:178-187`). -/
def DiskBlockIndex.getUndoPos (idx : DiskBlockIndex) : FlatFilePos :=
  if (idx.nStatus &&& BLOCK_HAVE_UNDO) != 0 then
    { nFile := idx.nFile, nPos := idx.nUndoPos }
  else
    { nFile := -1, nPos := 0 }

/-- Serialize a `DiskBlockIndex` (`CDiskBlockIndex::Serialize` in `src/chain.h:344-364`):
    1. `_nVersion = DUMMY_VERSION (259900)` (`VarIntMode::NONNEGATIVE_SIGNED`, `int32_t`)
    2. `nHeight` (`VarIntMode::NONNEGATIVE_SIGNED`, `int32_t`)
    3. `nStatus` (`VarIntMode::DEFAULT`, `uint32_t`)
    4. `nTx` (`VarIntMode::DEFAULT`, `uint32_t`, unconditional)
    5. `nFile` if `nStatus & (BLOCK_HAVE_DATA | BLOCK_HAVE_UNDO)` (`VarIntMode::NONNEGATIVE_SIGNED`, `int32_t`)
    6. `nDataPos` if `nStatus & BLOCK_HAVE_DATA` (`VarIntMode::DEFAULT`, `uint64_t`)
    7. `nUndoPos` if `nStatus & BLOCK_HAVE_UNDO` (`VarIntMode::DEFAULT`, `uint64_t`)
    8. 80-byte `BlockHeader` (`nVersion`, `hashPrev`, `hashMerkleRoot`, `nTime`, `nBits`, `nNonce`) -/
def serializeDiskBlockIndex (idx : DiskBlockIndex) : List UInt8 :=
  let hasData := (idx.nStatus &&& BLOCK_HAVE_DATA) != 0
  let hasUndo := (idx.nStatus &&& BLOCK_HAVE_UNDO) != 0
  writeVarIntInt32NonNeg DISK_BLOCK_INDEX_DUMMY_VERSION ++
    writeVarIntInt32NonNeg idx.nHeight ++
    writeVarIntU32 idx.nStatus ++
    writeVarIntU32 idx.nTx ++
    (if hasData || hasUndo then writeVarIntInt32NonNeg idx.nFile else []) ++
    (if hasData then ConsensusSer.writeVarIntDefault idx.nDataPos else []) ++
    (if hasUndo then ConsensusSer.writeVarIntDefault idx.nUndoPos else []) ++
    ConsensusSer.serializeBlockHeader idx.header

/-- Unserialize a `DiskBlockIndex` (`CDiskBlockIndex::Unserialize` in `src/chain.h:344-364`).
    Omitted conditional fields default to `0` matching `CBlockIndex` member initializers. -/
def unserializeDiskBlockIndex (bs : List UInt8) : Option (DiskBlockIndex × List UInt8) := do
  let (_dummyVersion, bs) ← readVarIntInt32NonNeg bs
  let (nHeight, bs) ← readVarIntInt32NonNeg bs
  let (nStatus, bs) ← readVarIntU32 bs
  let (nTx, bs) ← readVarIntU32 bs
  let hasData := (nStatus &&& BLOCK_HAVE_DATA) != 0
  let hasUndo := (nStatus &&& BLOCK_HAVE_UNDO) != 0
  let (nFile, bs) ← if hasData || hasUndo then readVarIntInt32NonNeg bs else some (0, bs)
  let (nDataPos, bs) ← if hasData then ConsensusSer.readVarIntDefault bs else some (0, bs)
  let (nUndoPos, bs) ← if hasUndo then ConsensusSer.readVarIntDefault bs else some (0, bs)
  let (header, bs) ← ConsensusSer.unserializeBlockHeader bs
  some ({ nHeight, nStatus, nTx, nFile, nDataPos, nUndoPos, header }, bs)

end UtxoSer
