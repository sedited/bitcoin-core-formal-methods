import ConsensusSer.Types
import ConsensusSer.CompactSize
import ConsensusSer.VarInt
import ConsensusSer.TxSer
import ConsensusSer.BlockSer
import Common.Wire

open Wire
open ConsensusSer

namespace ConsensusSer.Ffi

private def readTxIn (r : Rd) : TxIn × Rd := Id.run do
  let (h, r) := r.rawList 32
  let (n, r) := r.u32
  let (scriptSig, r) := r.lenList
  let (nSequence, r) := r.u32
  let (wit, r) := r.list Rd.lenList
  return ({ prevout := { hash := h, n }, scriptSig, nSequence, witness := wit }, r)

private def readTxOut (r : Rd) : TxOut × Rd :=
  let (nValue, r) := r.i64
  let (scriptPubKey, r) := r.lenList
  ({ nValue, scriptPubKey }, r)

private def readTx (r : Rd) : Transaction × Rd :=
  let (version, r) := r.u32
  let (lockTime, r) := r.u32
  let (vin, r) := r.list readTxIn
  let (vout, r) := r.list readTxOut
  ({ version, vin, vout, lockTime }, r)

private def readBlockHeader (r : Rd) : BlockHeader × Rd :=
  let (verU32, r) := r.u32
  let (prevBlock, r) := r.rawList 32
  let (merkleRoot, r) := r.rawList 32
  let (time, r) := r.u32
  let (bits, r) := r.u32
  let (nonce, r) := r.u32
  ({ version := verU32.toInt32, prevBlock, merkleRoot, time, bits, nonce }, r)

private def readBlock (r : Rd) : Block × Rd :=
  let (header, r) := readBlockHeader r
  let (vtx, r) := r.list readTx
  ({ header, vtx }, r)

private def doCompactSize (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (val, r) := r0.u64
  let (rangeCheck, r) := r.bool
  let (stream, _) := r.lenList
  let enc := ConsensusSer.writeCompactSize val
  let mut w := Wr.mk ByteArray.empty
  w := w.lenList enc
  match ConsensusSer.readCompactSize stream rangeCheck with
  | none =>
    w := w.u8 0
  | some (n, rest) =>
    w := w.u8 1
    w := w.u64 n
    w := w.u32 rest.length.toUInt32
  return w

private def doVarInt (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (valDef, r) := r0.u64
  let (valNonNeg, r) := r.u64
  let (stream, _) := r.lenList
  let encDef := ConsensusSer.writeVarIntDefault valDef
  let encNonNeg := ConsensusSer.writeVarIntNonNeg valNonNeg
  let mut w := Wr.mk ByteArray.empty
  w := w.lenList encDef
  w := w.lenList encNonNeg
  match ConsensusSer.readVarIntDefault stream with
  | none =>
    w := w.u8 0
  | some (n, rest) =>
    w := w.u8 1
    w := w.u64 n
    w := w.u32 rest.length.toUInt32
  match ConsensusSer.readVarIntNonNeg stream with
  | none =>
    w := w.u8 0
  | some (n, rest) =>
    w := w.u8 1
    w := w.u64 n
    w := w.u32 rest.length.toUInt32
  return w

private def doTxSer (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (op, r) := r0.u8
  let mut w := Wr.mk ByteArray.empty
  if op == 0 then
    let (allowWitness, r) := r.bool
    let (rejectEmpty, r) := r.bool
    let (wire, _) := r.lenList
    match ConsensusSer.unserializeTransactionWithParams wire allowWitness rejectEmpty with
    | none =>
      w := w.u8 0
    | some (tx, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := w.bool tx.hasWitness
      w := w.lenList (ConsensusSer.serializeTransaction tx false)
      w := w.lenList (ConsensusSer.serializeTransaction tx true)
  else
    let (tx, _) := readTx r
    w := w.bool tx.hasWitness
    w := w.lenList (ConsensusSer.serializeTransaction tx false)
    w := w.lenList (ConsensusSer.serializeTransaction tx true)
  return w

private def doBlockSer (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (op, r) := r0.u8
  let mut w := Wr.mk ByteArray.empty
  if op == 0 then
    let (wire, _) := r.lenList
    match ConsensusSer.unserializeBlockHeader wire with
    | none =>
      w := w.u8 0
    | some (hdr, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := w.lenList (ConsensusSer.serializeBlockHeader hdr)
  else if op == 1 then
    let (hdr, _) := readBlockHeader r
    w := w.lenList (ConsensusSer.serializeBlockHeader hdr)
  else if op == 2 then
    let (allowWitness, r) := r.bool
    let (wire, _) := r.lenList
    match ConsensusSer.unserializeBlock wire allowWitness with
    | none =>
      w := w.u8 0
    | some (blk, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := w.lenList (ConsensusSer.serializeBlock blk false)
      w := w.lenList (ConsensusSer.serializeBlock blk true)
  else
    let (blk, _) := readBlock r
    w := w.lenList (ConsensusSer.serializeBlock blk false)
    w := w.lenList (ConsensusSer.serializeBlock blk true)
  return w

private def doWeight (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (op, r) := r0.u8
  let mut w := Wr.mk ByteArray.empty
  if op == 0 then
    let (tx, _) := readTx r
    w := w.u64 (ConsensusSer.getTransactionWeight tx).toUInt64
    w := w.u64 (ConsensusSer.serializeTransaction tx false).length.toUInt64
    w := w.u64 (ConsensusSer.serializeTransaction tx true).length.toUInt64
  else
    let (blk, _) := readBlock r
    w := w.u64 (ConsensusSer.getBlockWeight blk).toUInt64
    w := w.u64 (ConsensusSer.serializeBlock blk false).length.toUInt64
    w := w.u64 (ConsensusSer.serializeBlock blk true).length.toUInt64
  return w

@[export lean_consensus_ser_compact_size]
def leanConsensusSerCompactSize (rec : ByteArray) : ByteArray :=
  (doCompactSize rec).b

@[export lean_consensus_ser_varint]
def leanConsensusSerVarInt (rec : ByteArray) : ByteArray :=
  (doVarInt rec).b

@[export lean_consensus_ser_tx_ser]
def leanConsensusSerTxSer (rec : ByteArray) : ByteArray :=
  (doTxSer rec).b

@[export lean_consensus_ser_block_ser]
def leanConsensusSerBlockSer (rec : ByteArray) : ByteArray :=
  (doBlockSer rec).b

@[export lean_consensus_ser_weight]
def leanConsensusSerWeight (rec : ByteArray) : ByteArray :=
  (doWeight rec).b

end ConsensusSer.Ffi
