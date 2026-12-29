import ConsensusSer
import CmpctBlock

namespace CmpctBlock

/-!
# BIP152 Compact Block Relay Wire Serialization Codecs

Bit-for-bit wire serialization and deserialization matching Bitcoin Core `90895b370b`
(`src/blockencodings.h` and `src/serialize.h`):
- 6-byte little-endian `ShortID` (`CustomUintFormatter<SHORTTXIDS_LENGTH>`)
- `DifferenceFormatter` differential `uint16_t` index encoding/decoding
  (for `List UInt16` in `BlockTransactionsRequest` and for `List WirePrefilledTx`)
- `PrefilledTransaction` (`COMPACTSIZE(index)` + `TX_WITH_WITNESS_P2P(tx)`)
- `BlockTransactionsRequest` (`blockhash` + `VectorFormatter<DifferenceFormatter>(indexes)`)
- `BlockTransactions` (`blockhash` + `TX_WITH_WITNESS_P2P` vector of transactions)
- `CBlockHeaderAndShortTxIDs` (`header` + `nonce` + 6-byte `shorttxids` + `prefilledtxn`,
  enforcing `BlockTxCount() ≤ MAX_UINT16` on deserialization)
-/

/-! ### 6-byte ShortID Codec (`CustomUintFormatter<6, false>`) -/

/-- Serialize a 48-bit BIP152 short transaction ID as 6 little-endian bytes
    (`CustomUintFormatter<SHORTTXIDS_LENGTH>::Ser` in `src/serialize.h:491-507`). -/
def serializeShortID (sid : UInt64) : List UInt8 :=
  [ sid.toUInt8,
    (sid >>> 8).toUInt8,
    (sid >>> 16).toUInt8,
    (sid >>> 24).toUInt8,
    (sid >>> 32).toUInt8,
    (sid >>> 40).toUInt8 ]

/-- Checked 6-byte short ID serialization enforcing `CustomUintFormatter<6>::MAX`
    (`sid ≤ SHORTTXID_MASK`, i.e., `sid.toNat < 2 ^ 48`). -/
def serializeShortIDChecked (sid : UInt64) : Option (List UInt8) :=
  if sid > SHORTTXID_MASK then none else some (serializeShortID sid)

/-- Deserialize a 6-byte little-endian BIP152 short transaction ID into a `UInt64`
    (`CustomUintFormatter<SHORTTXIDS_LENGTH>::Unser` in `src/serialize.h:509-521`).
    The returned value always has upper 16 bits zero (`≤ SHORTTXID_MASK`). -/
def unserializeShortID (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest =>
    some (Bytes.le64 [b0, b1, b2, b3, b4, b5], rest)
  | _ => none

/-! ### BIP152 Wire Message Data Structures -/

/-- Wire-level `PrefilledTransaction` (`src/blockencodings.h:74-81`).
    In `CBlockHeaderAndShortTxIDs` wire messages, `index` stores the differential
    offset since the previous prefilled transaction (`COMPACTSIZE(obj.index)`). -/
structure WirePrefilledTx where
  index : UInt16
  tx : ConsensusSer.Transaction
  deriving DecidableEq, Repr

/-- Wire-level `CBlockHeaderAndShortTxIDs` (`src/blockencodings.h:90-131`). -/
structure WireCmpctBlock where
  header : ConsensusSer.BlockHeader
  nonce : UInt64
  shorttxids : List UInt64
  prefilledtxn : List WirePrefilledTx
  deriving DecidableEq, Repr

/-- Total transaction count (`shorttxids.length + prefilledtxn.length`), matching
    `CBlockHeaderAndShortTxIDs::BlockTxCount()` (`src/blockencodings.h:119`). -/
def WireCmpctBlock.blockTxCount (c : WireCmpctBlock) : Nat :=
  c.shorttxids.length + c.prefilledtxn.length

/-- Wire-level `BlockTransactionsRequest` (`src/blockencodings.h:45-55`). -/
structure WireBlockTxReq where
  blockhash : List UInt8
  indexes : List UInt16
  deriving DecidableEq, Repr

/-- Wire-level `BlockTransactions` (`src/blockencodings.h:57-71`). -/
structure WireBlockTx where
  blockhash : List UInt8
  txn : List ConsensusSer.Transaction
  deriving DecidableEq, Repr

/-! ### P2P Transaction & CompactSize `uint16_t` Helpers -/

/-- Serialize a transaction with SegWit witness encoding (`TX_WITH_WITNESS_P2P`). -/
def serializeWireTx (tx : ConsensusSer.Transaction) : List UInt8 :=
  ConsensusSer.serializeTransaction tx true

/-- Deserialize a transaction with `TX_WITH_WITNESS_P2P` (`allow_witness = true`,
    `reject_empty = true`, matching `src/blockencodings.h:69,80` and
    `src/primitives/transaction.h:190`). -/
def unserializeWireTx (bs : List UInt8) : Option (ConsensusSer.Transaction × List UInt8) :=
  ConsensusSer.unserializeTransactionWithParams bs true true

/-- Serialize a `uint16_t` using `COMPACTSIZE(v)` (`CompactSizeFormatter<true>::Ser`
    in `src/serialize.h:540-547`). -/
def serializeCompactUInt16 (v : UInt16) : List UInt8 :=
  ConsensusSer.writeCompactSize v.toUInt64

/-- Deserialize a `uint16_t` using `COMPACTSIZE(v)` (`CompactSizeFormatter<true>::Unser`
    in `src/serialize.h:530-538`), rejecting non-canonical CompactSize encodings and
    values exceeding `MAX_UINT16` (`65535`). -/
def unserializeCompactUInt16 (bs : List UInt8) : Option (UInt16 × List UInt8) := do
  let (n, rest) ← ConsensusSer.readCompactSize bs true
  if n > UInt64.ofNat MAX_UINT16 then
    none
  else
    some (n.toUInt16, rest)

/-- Serialize a `WirePrefilledTx` (`PrefilledTransaction::SERIALIZE_METHODS` in
    `src/blockencodings.h:80`): `COMPACTSIZE(index)` followed by `TX_WITH_WITNESS_P2P(tx)`. -/
def serializePrefilledTx (p : WirePrefilledTx) : List UInt8 :=
  serializeCompactUInt16 p.index ++ serializeWireTx p.tx

/-- Deserialize a `WirePrefilledTx` (`PrefilledTransaction::SERIALIZE_METHODS` in
    `src/blockencodings.h:80`). -/
def unserializePrefilledTx (bs : List UInt8) : Option (WirePrefilledTx × List UInt8) := do
  let (index, bs1) ← unserializeCompactUInt16 bs
  let (tx, bs2) ← unserializeWireTx bs1
  some ({ index, tx }, bs2)

/-! ### `DifferenceFormatter` Wire Encoding & Decoding (`src/blockencodings.h:23-43`) -/

/-- Single-element wire `DifferenceFormatter::Ser` for `uint16_t`
    (`src/blockencodings.h:29-34`). Enforces `v ≥ shift` and `v < UINT64_MAX`,
    writing `CompactSize(v - shift)` and advancing `shift` to `v + 1`. -/
def diffSerUInt16 (shift : UInt64) (v : UInt16) : Option (List UInt8 × UInt64) :=
  let v64 := v.toUInt64
  if v64 < shift || v64 == UInt64.ofNat MAX_UINT64 then
    none
  else
    some (ConsensusSer.writeCompactSize (v64 - shift), v64 + 1)

/-- Single-element wire `DifferenceFormatter::Unser` for `uint16_t`
    (`src/blockencodings.h:36-42`). Reads a range-checked canonical `CompactSize` delta `n`,
    accumulates `mShift := shift + n` in `UInt64`, and rejects uint64 wraparound
    (`mShift < n`), `mShift == UINT64_MAX`, and `uint16_t` overflow (`mShift > 65535`). -/
def diffUnserUInt16 (shift : UInt64) (bs : List UInt8) : Option (UInt16 × UInt64 × List UInt8) := do
  let (n, rest) ← ConsensusSer.readCompactSize bs true
  let mShift := shift + n
  if mShift < n || mShift == UInt64.ofNat MAX_UINT64 || mShift > UInt64.ofNat MAX_UINT16 then
    none
  else
    some (mShift.toUInt16, mShift + 1, rest)

/-- Serialize the element stream of `VectorFormatter<DifferenceFormatter>` for `List UInt16`
    starting from `shift` (without the leading `CompactSize` count). -/
def serializeDiffIndexesAux (shift : UInt64) : List UInt16 → Option (List UInt8)
  | [] => some []
  | v :: rest => do
    let (bs1, shift') ← diffSerUInt16 shift v
    let bs2 ← serializeDiffIndexesAux shift' rest
    some (bs1 ++ bs2)

/-- Deserialize `count` differentially-encoded `uint16_t` values starting from `shift`,
    matching `VectorFormatter<DifferenceFormatter>::Unser`. -/
def unserializeDiffIndexesAux : Nat → UInt64 → List UInt8 → Option (List UInt16 × List UInt8)
  | 0, _, bs => some ([], bs)
  | n + 1, shift, bs => do
    let (v, shift', bs1) ← diffUnserUInt16 shift bs
    let (vs, bs2) ← unserializeDiffIndexesAux n shift' bs1
    some (v :: vs, bs2)

/-- Serialize a `List UInt16` using `VectorFormatter<DifferenceFormatter>`:
    `CompactSize(idxs.length)` followed by differentially-encoded `uint16_t` deltas.
    Returns `none` if `idxs` is not strictly increasing. -/
def serializeDiffIndexes (idxs : List UInt16) : Option (List UInt8) := do
  let body ← serializeDiffIndexesAux 0 idxs
  some (ConsensusSer.writeCompactSize (UInt64.ofNat idxs.length) ++ body)

/-- Deserialize a `List UInt16` using `VectorFormatter<DifferenceFormatter>`:
    `CompactSize(count)` followed by `count` differentially-encoded `uint16_t` values.
    Enforces canonical `CompactSize`, `count ≤ MAX_SIZE`, uint64 wraparound checks,
    and `mShift ≤ MAX_UINT16` at every element. -/
def unserializeDiffIndexes (bs : List UInt8) : Option (List UInt16 × List UInt8) := do
  let (count, bs1) ← ConsensusSer.readCompactSize bs true
  unserializeDiffIndexesAux count.toNat 0 bs1

/-- Serialize the element stream of differentially-indexed `WirePrefilledTx` entries
    starting from `shift`, where each `p.index` is an absolute block transaction index
    encoded on the wire as `CompactSize(p.index - shift)` + `TX_WITH_WITNESS_P2P(p.tx)`. -/
def serializeDiffPrefilledAux (shift : UInt64) : List WirePrefilledTx → Option (List UInt8)
  | [] => some []
  | p :: rest => do
    let (idxBytes, shift') ← diffSerUInt16 shift p.index
    let tailBytes ← serializeDiffPrefilledAux shift' rest
    some (idxBytes ++ serializeWireTx p.tx ++ tailBytes)

/-- Deserialize `count` BIP152 `PrefilledTransaction` wire entries starting from `shift`,
    decoding differential wire offsets into strictly increasing absolute `uint16_t` indices
    with strict `DifferenceFormatter` overflow/wraparound bounds. -/
def unserializeDiffPrefilledAux :
    Nat → UInt64 → List UInt8 → Option (List WirePrefilledTx × List UInt8)
  | 0, _, bs => some ([], bs)
  | n + 1, shift, bs => do
    let (absIdx, shift', bs1) ← diffUnserUInt16 shift bs
    let (tx, bs2) ← unserializeWireTx bs1
    let (rest, bs3) ← unserializeDiffPrefilledAux n shift' bs2
    some ({ index := absIdx, tx } :: rest, bs3)

/-- Serialize absolute-indexed `List WirePrefilledTx` into the BIP152 `prefilledtxn` wire
    format (`CompactSize(ps.length)` + differentially-encoded `(delta_i, tx_i)` entries). -/
def serializeDiffPrefilled (ps : List WirePrefilledTx) : Option (List UInt8) := do
  let body ← serializeDiffPrefilledAux 0 ps
  some (ConsensusSer.writeCompactSize (UInt64.ofNat ps.length) ++ body)

/-- Deserialize the BIP152 `prefilledtxn` wire format into strictly increasing
    absolute-indexed `List WirePrefilledTx` entries, enforcing `DifferenceFormatter`
    overflow and `uint16_t` bounds. -/
def unserializeDiffPrefilled (bs : List UInt8) : Option (List WirePrefilledTx × List UInt8) := do
  let (count, bs1) ← ConsensusSer.readCompactSize bs true
  unserializeDiffPrefilledAux count.toNat 0 bs1

/-- Pure structural conversion from absolute-indexed `WirePrefilledTx` entries to
    wire differential-offset `WirePrefilledTx` entries. -/
def prefilledAbsToDiffAux (shift : UInt64) : List WirePrefilledTx → Option (List WirePrefilledTx)
  | [] => some []
  | p :: rest =>
    let v64 := p.index.toUInt64
    if v64 < shift || v64 == UInt64.ofNat MAX_UINT64 then
      none
    else do
      let tail ← prefilledAbsToDiffAux (v64 + 1) rest
      some ({ p with index := (v64 - shift).toUInt16 } :: tail)

def prefilledAbsToDiff (ps : List WirePrefilledTx) : Option (List WirePrefilledTx) :=
  prefilledAbsToDiffAux 0 ps

/-- Pure structural conversion from wire differential-offset `WirePrefilledTx` entries
    to strictly increasing absolute-indexed `WirePrefilledTx` entries, enforcing
    uint64 wraparound and `uint16_t` (`≤ MAX_UINT16`) bounds. -/
def prefilledDiffToAbsAux (shift : UInt64) : List WirePrefilledTx → Option (List WirePrefilledTx)
  | [] => some []
  | p :: rest =>
    let n := p.index.toUInt64
    let mShift := shift + n
    if mShift < n || mShift == UInt64.ofNat MAX_UINT64 || mShift > UInt64.ofNat MAX_UINT16 then
      none
    else do
      let tail ← prefilledDiffToAbsAux (mShift + 1) rest
      some ({ p with index := mShift.toUInt16 } :: tail)

def prefilledDiffToAbs (ps : List WirePrefilledTx) : Option (List WirePrefilledTx) :=
  prefilledDiffToAbsAux 0 ps

/-! ### Top-Level BIP152 Message Codecs (`src/blockencodings.h:45-131`) -/

/-- Serialize `BlockTransactionsRequest` (`src/blockencodings.h:45-55`):
    32-byte `blockhash` + `VectorFormatter<DifferenceFormatter>(indexes)`.
    Returns `none` if `req.indexes` is not strictly increasing. -/
def serializeBlockTxReq (req : WireBlockTxReq) : Option (List UInt8) := do
  let idxBytes ← serializeDiffIndexes req.indexes
  some (req.blockhash ++ idxBytes)

/-- Deserialize `BlockTransactionsRequest` (`src/blockencodings.h:45-55`):
    32-byte `blockhash` + `VectorFormatter<DifferenceFormatter>(indexes)`. -/
def unserializeBlockTxReq (bs : List UInt8) : Option (WireBlockTxReq × List UInt8) := do
  let (blockhash, bs1) ← Common.CompactSize.readBytes bs 32
  let (indexes, bs2) ← unserializeDiffIndexes bs1
  some ({ blockhash, indexes }, bs2)

/-- Serialize `BlockTransactions` (`src/blockencodings.h:57-71`):
    32-byte `blockhash` + `CompactSize(txn.length)` + `TX_WITH_WITNESS_P2P` transactions. -/
def serializeBlockTx (btx : WireBlockTx) : List UInt8 :=
  btx.blockhash ++
    ConsensusSer.writeCompactSize (UInt64.ofNat btx.txn.length) ++
    ConsensusSer.serializeList serializeWireTx btx.txn

/-- Deserialize `BlockTransactions` (`src/blockencodings.h:57-71`):
    32-byte `blockhash` + `CompactSize(count)` + `count` `TX_WITH_WITNESS_P2P` transactions. -/
def unserializeBlockTx (bs : List UInt8) : Option (WireBlockTx × List UInt8) := do
  let (blockhash, bs1) ← Common.CompactSize.readBytes bs 32
  let (count, bs2) ← ConsensusSer.readCompactSize bs1 true
  let (txn, bs3) ← ConsensusSer.readList count.toNat unserializeWireTx bs2
  some ({ blockhash, txn }, bs3)

/-- Serialize `CBlockHeaderAndShortTxIDs` (`src/blockencodings.h:90-131`):
    80-byte `header` + LE `uint64_t` `nonce` + `CompactSize(shorttxids.length)` +
    6-byte LE `shorttxids` + `CompactSize(prefilledtxn.length)` + `PrefilledTransaction`s. -/
def serializeWireCmpctBlock (c : WireCmpctBlock) : List UInt8 :=
  ConsensusSer.serializeBlockHeader c.header ++
    Bytes.le64bytes c.nonce ++
    ConsensusSer.writeCompactSize (UInt64.ofNat c.shorttxids.length) ++
    ConsensusSer.serializeList serializeShortID c.shorttxids ++
    ConsensusSer.writeCompactSize (UInt64.ofNat c.prefilledtxn.length) ++
    ConsensusSer.serializeList serializePrefilledTx c.prefilledtxn

/-- Deserialize `CBlockHeaderAndShortTxIDs` (`src/blockencodings.h:90-131`):
    80-byte `header` + LE `uint64_t` `nonce` + `CompactSize` + 6-byte LE `shorttxids` +
    `CompactSize` + `PrefilledTransaction`s, rejecting messages whose
    `BlockTxCount() = shorttxids.length + prefilledtxn.length > MAX_UINT16` (`65535`). -/
def unserializeWireCmpctBlock (bs : List UInt8) : Option (WireCmpctBlock × List UInt8) := do
  let (header, bs1) ← ConsensusSer.unserializeBlockHeader bs
  let (nonce, bs2) ← ConsensusSer.readUInt64LE bs1
  let (nShort, bs3) ← ConsensusSer.readCompactSize bs2 true
  let (shorttxids, bs4) ← ConsensusSer.readList nShort.toNat unserializeShortID bs3
  let (nPre, bs5) ← ConsensusSer.readCompactSize bs4 true
  let (prefilledtxn, bs6) ← ConsensusSer.readList nPre.toNat unserializePrefilledTx bs5
  if shorttxids.length + prefilledtxn.length > MAX_UINT16 then
    none
  else
    some ({ header, nonce, shorttxids, prefilledtxn }, bs6)

/-! ### Wire Well-Formedness Predicates -/

/-- A transaction well-formed for BIP152 P2P serialization (`TX_WITH_WITNESS_P2P`):
    satisfies `ConsensusSer.Transaction.WellFormed` (including `vin.length > 0`) and
    has at least one output (`vout.length > 0`). -/
def WireTxWellFormed (tx : ConsensusSer.Transaction) : Prop :=
  tx.WellFormed ∧ tx.vout.length > 0

def WirePrefilledTx.WellFormed (p : WirePrefilledTx) : Prop :=
  WireTxWellFormed p.tx

def WireBlockTxReq.WellFormed (req : WireBlockTxReq) : Prop :=
  req.blockhash.length = 32 ∧ List.Pairwise (· < ·) req.indexes

def WireBlockTx.WellFormed (btx : WireBlockTx) : Prop :=
  btx.blockhash.length = 32 ∧
  btx.txn.length ≤ ConsensusSer.MAX_SIZE ∧
  ∀ tx ∈ btx.txn, WireTxWellFormed tx

def WireCmpctBlock.WellFormed (c : WireCmpctBlock) : Prop :=
  c.header.WellFormed ∧
  c.blockTxCount ≤ MAX_UINT16 ∧
  (∀ sid ∈ c.shorttxids, sid ≤ SHORTTXID_MASK) ∧
  (∀ p ∈ c.prefilledtxn, p.WellFormed)

end CmpctBlock
