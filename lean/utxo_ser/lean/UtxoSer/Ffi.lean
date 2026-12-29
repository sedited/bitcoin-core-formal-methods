import UtxoSer.Types
import UtxoSer.Amount
import UtxoSer.Script
import UtxoSer.Undo
import UtxoSer.DiskIndex
import Common.Wire

open Wire
open UtxoSer

namespace UtxoSer.Ffi

private def readTxOut (r : Rd) : ConsensusSer.TxOut × Rd :=
  let (nValue, r) := r.i64
  let (scriptPubKey, r) := r.lenList
  ({ nValue, scriptPubKey }, r)

private def readCoin (r : Rd) : Coin × Rd :=
  let (out, r) := readTxOut r
  let (nHeight, r) := r.u32
  let (fCoinBase, r) := r.bool
  ({ out, nHeight, fCoinBase }, r)

private def writeCoinFields (w : Wr) (c : Coin) : Wr :=
  let w := w.i64 c.out.nValue
  let w := w.lenList c.out.scriptPubKey
  let w := w.u32 c.nHeight
  let w := w.bool c.fCoinBase
  w.bool c.isSpent

private def readTxUndo (r : Rd) : TxUndo × Rd :=
  let (coins, r) := r.list readCoin
  ({ vprevout := coins }, r)

private def doAmountComp (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (op, r) := r0.u8
  let mut w := Wr.mk ByteArray.empty
  if op == 0 then
    let (n, _) := r.u64
    let comp := compressAmountU64 n
    let decomp := decompressAmountU64 comp
    w := w.u64 comp
    w := w.u64 decomp
    w := w.lenList (serializeCompressedAmount (Int64.ofUInt64 n).toInt)
  else if op == 1 then
    let (x, _) := r.u64
    let decomp := decompressAmountU64 x
    let recomp := compressAmountU64 decomp
    w := w.u64 decomp
    w := w.u64 recomp
  else
    let (wire, _) := r.lenList
    match unserializeCompressedAmount wire with
    | none =>
      w := w.u8 0
    | some (val, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := w.i64 val
      w := w.lenList (serializeCompressedAmount val)
  return w

private def doScriptComp (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (op, r) := r0.u8
  let mut w := Wr.mk ByteArray.empty
  if op == 0 then
    let (script, _) := r.lenList
    match compressScript script with
    | none =>
      w := w.u8 0
    | some (nSize, payload) =>
      w := w.u8 1
      w := w.u8 (UInt8.ofNat nSize)
      w := w.lenList payload
    w := w.lenList (serializeCompressedScript script)
  else if op == 1 then
    let (nSize, r) := r.u32
    let (data, _) := r.lenList
    w := w.u32 (getSpecialScriptSize nSize.toNat).toUInt32
    match decompressScript nSize.toNat data with
    | none =>
      w := w.u8 0
    | some script =>
      w := w.u8 1
      w := w.lenList script
  else
    let (wire, _) := r.lenList
    match unserializeCompressedScript wire with
    | none =>
      w := w.u8 0
    | some (script, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := w.lenList script
      w := w.lenList (serializeCompressedScript script)
  return w

private def doCoinUndo (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (op, r) := r0.u8
  let mut w := Wr.mk ByteArray.empty
  if op == 0 then
    let (out, _) := readTxOut r
    w := w.lenList (serializeTxOutCompression out)
  else if op == 1 then
    let (wire, _) := r.lenList
    match unserializeTxOutCompression wire with
    | none =>
      w := w.u8 0
    | some (out, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := w.i64 out.nValue
      w := w.lenList out.scriptPubKey
      w := w.lenList (serializeTxOutCompression out)
  else if op == 2 then
    let (c, _) := readCoin r
    w := w.bool c.isSpent
    if !c.isSpent then
      w := w.lenList (serializeCoin c)
    else
      w := w.lenList []
    w := w.lenList (serializeTxInUndo c)
  else if op == 3 then
    let (wire, _) := r.lenList
    match unserializeCoin wire with
    | none =>
      w := w.u8 0
    | some (c, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := writeCoinFields w c
  else if op == 4 then
    let (wire, _) := r.lenList
    match unserializeTxInUndo wire with
    | none =>
      w := w.u8 0
    | some (c, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := writeCoinFields w c
  else if op == 5 then
    let (u, _) := readTxUndo r
    w := w.lenList (serializeTxUndo u)
  else if op == 6 then
    let (wire, _) := r.lenList
    match unserializeTxUndo wire with
    | none =>
      w := w.u8 0
    | some (u, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := w.u32 u.vprevout.length.toUInt32
      for c in u.vprevout do
        w := writeCoinFields w c
      w := w.lenList (serializeTxUndo u)
  else if op == 7 then
    let (txus, _) := r.list readTxUndo
    let bu : BlockUndo := { vtxundo := txus }
    w := w.lenList (serializeBlockUndo bu)
  else
    let (wire, _) := r.lenList
    match unserializeBlockUndo wire with
    | none =>
      w := w.u8 0
    | some (bu, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := w.u32 bu.vtxundo.length.toUInt32
      for u in bu.vtxundo do
        w := w.u32 u.vprevout.length.toUInt32
        for c in u.vprevout do
          w := writeCoinFields w c
      w := w.lenList (serializeBlockUndo bu)
  return w

private def doDiskIndex (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (op, r) := r0.u8
  let mut w := Wr.mk ByteArray.empty
  if op == 0 then
    let (nFileI, r) := r.i32
    let (nPos, _) := r.u64
    let pos : FlatFilePos := { nFile := Int32.ofInt nFileI, nPos }
    w := w.bool pos.isNull
    w := w.lenList (serializeFlatFilePos pos)
  else if op == 1 then
    let (wire, _) := r.lenList
    match unserializeFlatFilePos wire with
    | none =>
      w := w.u8 0
    | some (pos, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := w.i32 pos.nFile.toInt
      w := w.u64 pos.nPos
      w := w.bool pos.isNull
      w := w.lenList (serializeFlatFilePos pos)
  else if op == 2 then
    let (nHeightI, r) := r.i32
    let (nStatus, r) := r.u32
    let (nTx, r) := r.u32
    let (nFileI, r) := r.i32
    let (nDataPos, r) := r.u64
    let (nUndoPos, r) := r.u64
    let (versionI, r) := r.i32
    let (prevBlock, r) := r.rawList 32
    let (merkleRoot, r) := r.rawList 32
    let (time, r) := r.u32
    let (bits, r) := r.u32
    let (nonce, _) := r.u32
    let idx : DiskBlockIndex := {
      nHeight := Int32.ofInt nHeightI
      nStatus
      nTx
      nFile := Int32.ofInt nFileI
      nDataPos
      nUndoPos
      header := {
        version := Int32.ofInt versionI
        prevBlock
        merkleRoot
        time
        bits
        nonce
      }
    }
    w := w.lenList (serializeDiskBlockIndex idx)
    let bp := idx.getBlockPos
    w := w.i32 bp.nFile.toInt
    w := w.u64 bp.nPos
    w := w.bool bp.isNull
    let up := idx.getUndoPos
    w := w.i32 up.nFile.toInt
    w := w.u64 up.nPos
    w := w.bool up.isNull
  else
    let (wire, _) := r.lenList
    match unserializeDiskBlockIndex wire with
    | none =>
      w := w.u8 0
    | some (idx, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := w.i32 idx.nHeight.toInt
      w := w.u32 idx.nStatus
      w := w.u32 idx.nTx
      w := w.i32 idx.nFile.toInt
      w := w.u64 idx.nDataPos
      w := w.u64 idx.nUndoPos
      w := w.i32 idx.header.version.toInt
      w := w.rawList idx.header.prevBlock
      w := w.rawList idx.header.merkleRoot
      w := w.u32 idx.header.time
      w := w.u32 idx.header.bits
      w := w.u32 idx.header.nonce
      let bp := idx.getBlockPos
      w := w.i32 bp.nFile.toInt
      w := w.u64 bp.nPos
      let up := idx.getUndoPos
      w := w.i32 up.nFile.toInt
      w := w.u64 up.nPos
      w := w.lenList (serializeDiskBlockIndex idx)
  return w

@[export lean_utxo_ser_amount_comp]
def leanUtxoSerAmountComp (rec : ByteArray) : ByteArray :=
  (doAmountComp rec).b

@[export lean_utxo_ser_script_comp]
def leanUtxoSerScriptComp (rec : ByteArray) : ByteArray :=
  (doScriptComp rec).b

@[export lean_utxo_ser_coin_undo]
def leanUtxoSerCoinUndo (rec : ByteArray) : ByteArray :=
  (doCoinUndo rec).b

@[export lean_utxo_ser_disk_index]
def leanUtxoSerDiskIndex (rec : ByteArray) : ByteArray :=
  (doDiskIndex rec).b

end UtxoSer.Ffi
