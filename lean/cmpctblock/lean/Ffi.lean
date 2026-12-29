import CmpctBlock
import WireSer
import Common.Wire

open Wire
open CmpctBlock

namespace CmpctFfi

def _root_.Wire.Rd.hash32 (r : Rd) : List UInt8 × Rd :=
  r.rawList 32

def readHeader (r : Rd) : BlockHeader × Rd :=
  let (ver, r) := r.u32
  let (prev, r) := r.hash32
  let (merkle, r) := r.hash32
  let (time, r) := r.u32
  let (bits, r) := r.u32
  let (nonce, r) := r.u32
  ({ nVersion := ver, hashPrevBlock := prev, hashMerkleRoot := merkle,
     nTime := time, nBits := bits, nNonce := nonce }, r)

def readTxRef (r : Rd) : TxRef × Rd :=
  let (id, r) := r.u32
  let (wtxid, r) := r.hash32
  let (isNullB, r) := r.u8
  ({ id := id, wtxid := wtxid, isNull := isNullB != 0 }, r)

def encodeStatus (s : ReadStatus) : UInt8 :=
  match s with
  | .ok => 0
  | .invalid => 1
  | .failed => 2
  | .diverges => 3

def doShortId (rec : ByteArray) : Wr := Id.run do
  let (hdr, r) := readHeader (Rd.mk rec 0)
  let (nonce, r) := r.u64
  let (cnt, r0) := r.u32
  let cmpct : CmpctBlock := { header := hdr, nonce := nonce, shorttxids := [], prefilledtxn := [] }
  let mut rCur := r0
  let mut w := Wr.mk ByteArray.empty
  for _ in [0:cnt.toNat] do
    let (wtxid, r1) := rCur.hash32
    rCur := r1
    w := w.u64 (cmpct.shortIDFor wtxid)
  return w

def doMakeCmpct (rec : ByteArray) : Wr := Id.run do
  let (hdr, r) := readHeader (Rd.mk rec 0)
  let (nonce, r) := r.u64
  let (cnt, r0) := r.u32
  let mut rCur := r0
  let mut txs : Array TxRef := #[]
  for _ in [0:cnt.toNat] do
    let (tx, r1) := readTxRef rCur
    txs := txs.push tx
    rCur := r1
  let mut w := Wr.mk ByteArray.empty
  match makeCmpctBlock hdr nonce txs.toList with
  | none =>
    w := w.u8 0
  | some c =>
    w := w.u8 1
    w := w.u32 (UInt32.ofNat c.blockTxCount)
    w := w.u32 (UInt32.ofNat c.shorttxids.length)
    for sid in c.shorttxids do
      w := w.u64 sid
    w := w.u32 (UInt32.ofNat c.prefilledtxn.length)
    for p in c.prefilledtxn do
      w := w.u16 p.index
      w := w.u32 p.tx.id
  return w

def doDiff (rec : ByteArray) : Wr := Id.run do
  let (mode, r) := (Rd.mk rec 0).u8
  let (cnt, r0) := r.u32
  let mut rCur := r0
  let mut w := Wr.mk ByteArray.empty
  if mode == 0 then
    let mut vals : Array UInt16 := #[]
    for _ in [0:cnt.toNat] do
      let (v, r1) := rCur.u16
      vals := vals.push v
      rCur := r1
    match diffEncode vals.toList with
    | none => w := w.u8 0
    | some ds =>
      w := w.u8 1
      w := w.u32 (UInt32.ofNat ds.length)
      for d in ds do
        w := w.u64 (UInt64.ofNat d)
  else if mode == 1 then
    let mut deltas : Array Nat := #[]
    for _ in [0:cnt.toNat] do
      let (d, r1) := rCur.u64
      deltas := deltas.push d.toNat
      rCur := r1
    match diffDecode deltas.toList with
    | none => w := w.u8 0
    | some vs =>
      w := w.u8 1
      w := w.u32 (UInt32.ofNat vs.length)
      for v in vs do
        w := w.u16 v
  else
    let mut shift : UInt64 := 0
    let mut outs : Array UInt64 := #[]
    let mut ok : Bool := true
    for _ in [0:cnt.toNat] do
      let (op, r1) := rCur.u8
      let (val, r2) := r1.u64
      rCur := r2
      if ok then
        if op == 0 then
          match DifferenceFormatter.ser shift val with
          | none => ok := false
          | some (d, ns) =>
            outs := outs.push d
            shift := ns
        else
          match DifferenceFormatter.unser shift val with
          | none => ok := false
          | some (v, ns) =>
            outs := outs.push v
            shift := ns
    if !ok then
      w := w.u8 0
    else
      w := w.u8 1
      w := w.u32 (UInt32.ofNat outs.size)
      for x in outs do
        w := w.u64 x
  return w

def doInitFill (rec : ByteArray) : Wr := Id.run do
  let (hdr, r) := readHeader (Rd.mk rec 0)
  let (nonce, r) := r.u64
  let (shortCnt, r0) := r.u32
  let mut rCur := r0
  let mut sids : Array UInt64 := #[]
  for _ in [0:shortCnt.toNat] do
    let (sid, r1) := rCur.u64
    sids := sids.push sid
    rCur := r1
  let (shortPadCnt, rPad) := rCur.u32
  rCur := rPad
  let (preCnt, r1) := rCur.u32
  rCur := r1
  let mut pres : Array PrefilledTx := #[]
  for _ in [0:preCnt.toNat] do
    let (idx, r2) := rCur.u16
    let (tx, r3) := readTxRef r2
    pres := pres.push { index := idx, tx := tx }
    rCur := r3
  let (mpCnt, r2) := rCur.u32
  rCur := r2
  let mut mempool : Array MempoolEntry := #[]
  for _ in [0:mpCnt.toNat] do
    let (kw, r3) := rCur.hash32
    let (tx, r4) := readTxRef r3
    mempool := mempool.push { wtxid := kw, tx := tx }
    rCur := r4
  let (exCnt, r3) := rCur.u32
  rCur := r3
  let mut extra : Array ExtraTxnEntry := #[]
  for _ in [0:exCnt.toNat] do
    let (kw, r4) := rCur.hash32
    let (tx, r5) := readTxRef r4
    extra := extra.push { wtxid := kw, tx := tx }
    rCur := r5
  let (missCnt, r4) := rCur.u32
  rCur := r4
  let mut missing : Array TxRef := #[]
  for _ in [0:missCnt.toNat] do
    let (tx, r5) := readTxRef rCur
    missing := missing.push tx
    rCur := r5
  let (segwitB, rA) := rCur.u8
  let (mutatedB, rB) := rA.u8
  let (secondInitMode, rC) := rB.u8
  let (callSecondFillB, rD) := rC.u8
  let (bucketCnt, _) := rD.u32
  let fullSids := if shortPadCnt == 0 then sids.toList else sids.toList ++ List.replicate shortPadCnt.toNat 0
  let cmpct : CmpctBlock := {
    header := hdr
    nonce := nonce
    shorttxids := fullSids
    prefilledtxn := pres.toList
  }
  let (st1, pdb1) := initData PartiallyDownloadedBlock.empty cmpct mempool.toList extra.toList bucketCnt.toNat
  let mut w := Wr.mk ByteArray.empty
  w := w.u8 (encodeStatus st1)
  w := w.u32 (UInt32.ofNat pdb1.txnAvailable.size)
  for i in [0:pdb1.txnAvailable.size] do
    let av := isTxAvailable pdb1 i
    w := w.bool av
    if av then
      match pdb1.txnAvailable[i]? with
      | some (some tx) => w := w.u32 tx.id
      | _ => w := w.u32 0
  if secondInitMode == 1 then
    let (st1b, _) := initData pdb1 cmpct mempool.toList extra.toList bucketCnt.toNat
    w := w.u8 (encodeStatus st1b)
  else if secondInitMode == 2 then
    let (st1b, _) := initData { pdb1 with header := BlockHeader.null } cmpct mempool.toList extra.toList bucketCnt.toNat
    w := w.u8 (encodeStatus st1b)
  else if secondInitMode == 3 then
    let pdbHdrOnly : PartiallyDownloadedBlock := { header := hdr, txnAvailable := #[] }
    let (st1b, _) := initData pdbHdrOnly cmpct mempool.toList extra.toList bucketCnt.toNat
    w := w.u8 (encodeStatus st1b)
  let segwitActive := segwitB != 0
  let mutated := mutatedB != 0
  let (stFill, pdb2, blkOpt) := fillBlock pdb1 missing.toList segwitActive (fun _ _ => mutated)
  w := w.u8 (encodeStatus stFill)
  match blkOpt with
  | none => pure ()
  | some blk =>
    w := w.u32 (UInt32.ofNat blk.vtx.length)
    for tx in blk.vtx do
      w := w.u32 tx.id
  w := w.bool (isTxAvailable pdb2 0)
  if callSecondFillB != 0 then
    let (stFill2, _, _) := fillBlock pdb2 missing.toList segwitActive (fun _ _ => mutated)
    w := w.u8 (encodeStatus stFill2)
  return w

@[export lean_cmpctblock_shortid]
def leanCmpctblockShortId (rec : ByteArray) : ByteArray :=
  (doShortId rec).b

@[export lean_cmpctblock_make]
def leanCmpctblockMake (rec : ByteArray) : ByteArray :=
  (doMakeCmpct rec).b

@[export lean_cmpctblock_diff]
def leanCmpctblockDiff (rec : ByteArray) : ByteArray :=
  (doDiff rec).b

def doWire (rec : ByteArray) : Wr := Id.run do
  let (kind, r) := (Rd.mk rec 0).u8
  let (raw, _) := r.lenList
  let mut w := Wr.mk ByteArray.empty
  if kind == 0 then
    match unserializeBlockTxReq raw with
    | none => w := w.u8 0
    | some (req, rem) =>
      w := w.u8 1
      w := w.u32 (UInt32.ofNat rem.length)
      match serializeBlockTxReq req with
      | none => w := w.u8 0
      | some enc =>
        w := w.u8 1
        w := w.u32 (UInt32.ofNat enc.length)
        for b in enc do
          w := w.u8 b
  else if kind == 1 then
    match unserializeBlockTx raw with
    | none => w := w.u8 0
    | some (btx, rem) =>
      w := w.u8 1
      w := w.u32 (UInt32.ofNat rem.length)
      let enc := serializeBlockTx btx
      w := w.u32 (UInt32.ofNat enc.length)
      for b in enc do
        w := w.u8 b
  else
    match unserializeWireCmpctBlock raw with
    | none => w := w.u8 0
    | some (c, rem) =>
      w := w.u8 1
      w := w.u32 (UInt32.ofNat rem.length)
      w := w.u32 (UInt32.ofNat c.blockTxCount)
      let enc := serializeWireCmpctBlock c
      w := w.u32 (UInt32.ofNat enc.length)
      for b in enc do
        w := w.u8 b
  return w

@[export lean_cmpctblock_init_fill]
def leanCmpctblockInitFill (rec : ByteArray) : ByteArray :=
  (doInitFill rec).b

@[export lean_cmpctblock_wire]
def leanCmpctblockWire (rec : ByteArray) : ByteArray :=
  (doWire rec).b

end CmpctFfi
