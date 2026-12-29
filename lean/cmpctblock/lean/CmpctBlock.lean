import Common.Bytes
import Common.Sha256
import Common.SipHash

namespace CmpctBlock

def SHORTTXIDS_LENGTH : Nat := 6
def SHORTTXID_MASK : UInt64 := 0xffffffffffff
def MAX_BLOCK_WEIGHT : Nat := 4000000
def WITNESS_SCALE_FACTOR : Nat := 4
def MIN_SERIALIZABLE_TRANSACTION_WEIGHT : Nat := WITNESS_SCALE_FACTOR * 10
def MAX_BLOCK_TX_COUNT : Nat := MAX_BLOCK_WEIGHT / MIN_SERIALIZABLE_TRANSACTION_WEIGHT
def MAX_UINT16 : Nat := 65535
def MAX_UINT64 : Nat := 18446744073709551615
def MAX_COMPACT_SIZE : Nat := 33554432
def MAX_SHORTTXID_BUCKET_SIZE : Nat := 12

def fixBytes32 (bs : List UInt8) : List UInt8 :=
  (bs ++ List.replicate 32 0).take 32

structure BlockHeader where
  nVersion : UInt32
  hashPrevBlock : List UInt8
  hashMerkleRoot : List UInt8
  nTime : UInt32
  nBits : UInt32
  nNonce : UInt32
  deriving DecidableEq, Repr

def BlockHeader.null : BlockHeader :=
  { nVersion := 0
    hashPrevBlock := List.replicate 32 0
    hashMerkleRoot := List.replicate 32 0
    nTime := 0
    nBits := 0
    nNonce := 0 }

def BlockHeader.isNull (h : BlockHeader) : Bool :=
  h.nBits == 0

def BlockHeader.serialize (h : BlockHeader) : List UInt8 :=
  Bytes.le32bytes h.nVersion ++
  fixBytes32 h.hashPrevBlock ++
  fixBytes32 h.hashMerkleRoot ++
  Bytes.le32bytes h.nTime ++
  Bytes.le32bytes h.nBits ++
  Bytes.le32bytes h.nNonce

def fillShortTxIDSelector (header : BlockHeader) (nonce : UInt64) : UInt64 × UInt64 :=
  let digest := Sha256.sha256 (header.serialize ++ Bytes.le64bytes nonce)
  (Common.SipHash.getUint64LE digest 0, Common.SipHash.getUint64LE digest 1)

def getShortID (k0 k1 : UInt64) (wtxid : List UInt8) : UInt64 :=
  Common.SipHash.presaltedSipHash24 k0 k1 wtxid &&& SHORTTXID_MASK

structure TxRef where
  id : UInt32
  wtxid : List UInt8
  isNull : Bool
  deriving DecidableEq, Repr

structure PrefilledTx where
  index : UInt16
  tx : TxRef
  deriving DecidableEq, Repr

structure CmpctBlock where
  header : BlockHeader
  nonce : UInt64
  shorttxids : List UInt64
  prefilledtxn : List PrefilledTx
  deriving DecidableEq, Repr

def CmpctBlock.blockTxCount (c : CmpctBlock) : Nat :=
  c.shorttxids.length + c.prefilledtxn.length

def CmpctBlock.shortIDFor (c : CmpctBlock) (wtxid : List UInt8) : UInt64 :=
  let (k0, k1) := fillShortTxIDSelector c.header c.nonce
  getShortID k0 k1 wtxid

def makeCmpctBlock (header : BlockHeader) (nonce : UInt64) (vtx : List TxRef) : Option CmpctBlock :=
  match vtx with
  | [] => none
  | cb :: rest =>
    let (k0, k1) := fillShortTxIDSelector header nonce
    let sids := rest.map (fun tx => getShortID k0 k1 tx.wtxid)
    some {
      header := header
      nonce := nonce
      shorttxids := sids
      prefilledtxn := [{ index := 0, tx := cb }]
    }

def diffEncodeAux (shift : Nat) : List UInt16 → Option (List Nat)
  | [] => some []
  | v :: rest =>
    if v.toNat < shift then
      none
    else
      match diffEncodeAux (v.toNat + 1) rest with
      | none => none
      | some ds => some ((v.toNat - shift) :: ds)

def diffEncode (vals : List UInt16) : Option (List Nat) :=
  diffEncodeAux 0 vals

def diffDecodeAux (shift : Nat) : List Nat → Option (List UInt16)
  | [] => some []
  | n :: rest =>
    let s := shift + n
    if s > MAX_UINT16 then
      none
    else
      match diffDecodeAux (s + 1) rest with
      | none => none
      | some vs => some (UInt16.ofNat s :: vs)

def diffDecode (deltas : List Nat) : Option (List UInt16) :=
  diffDecodeAux 0 deltas

def DifferenceFormatter.ser (shift v : UInt64) : Option (UInt64 × UInt64) :=
  if v < shift || v == UInt64.ofNat MAX_UINT64 then
    none
  else
    some (v - shift, v + 1)

def DifferenceFormatter.unser (shift n : UInt64) : Option (UInt64 × UInt64) :=
  if n.toNat > MAX_COMPACT_SIZE then
    none
  else
    let mShift := shift + n
    if mShift < n || mShift == UInt64.ofNat MAX_UINT64 then
      none
    else
      some (mShift, mShift + 1)

inductive ReadStatus where
  | ok
  | invalid
  | failed
  | diverges
  deriving DecidableEq, Repr

inductive TxSource where
  | none
  | mempool
  | extra
  | collided
  deriving DecidableEq, Repr

structure PartiallyDownloadedBlock where
  header : BlockHeader
  txnAvailable : Array (Option TxRef)
  deriving DecidableEq, Repr

def PartiallyDownloadedBlock.empty : PartiallyDownloadedBlock :=
  { header := BlockHeader.null, txnAvailable := #[] }

structure MempoolEntry where
  wtxid : List UInt8
  tx : TxRef
  deriving DecidableEq, Repr

structure ExtraTxnEntry where
  wtxid : List UInt8
  tx : TxRef
  deriving DecidableEq, Repr

structure Block where
  header : BlockHeader
  vtx : List TxRef
  deriving DecidableEq, Repr

def decodePrefilledIndicesAux (shortCount : Nat) (nextMin : Nat) (i : Nat) :
    List PrefilledTx → Option (List Nat)
  | [] => some []
  | p :: rest =>
    if p.tx.isNull then
      none
    else
      let pos := nextMin + p.index.toNat
      if pos > MAX_UINT16 then
        none
      else if pos > shortCount + i then
        none
      else
        match decodePrefilledIndicesAux shortCount (pos + 1) (i + 1) rest with
        | none => none
        | some tail => some (pos :: tail)

def decodePrefilledIndices (prefilled : List PrefilledTx) (shortCount : Nat) : Option (List Nat) :=
  decodePrefilledIndicesAux shortCount 0 0 prefilled

def placePrefilledAux (shortCount : Nat) (nextMin : Nat) (i : Nat)
    (avail : Array (Option TxRef)) : List PrefilledTx → Bool × Array (Option TxRef)
  | [] => (true, avail)
  | p :: rest =>
    if p.tx.isNull then
      (false, avail)
    else
      let pos := nextMin + p.index.toNat
      if pos > MAX_UINT16 then
        (false, avail)
      else if pos > shortCount + i then
        (false, avail)
      else
        placePrefilledAux shortCount (pos + 1) (i + 1) (avail.set! pos (some p.tx)) rest

def nextEmptySlot (avail : Array (Option TxRef)) (pos : Nat) : Nat :=
  if h : pos < avail.size then
    match avail[pos] with
    | some _ => nextEmptySlot avail (pos + 1)
    | none => pos
  else
    pos
termination_by avail.size - pos

def lookupShortId : List (UInt64 × Nat) → UInt64 → Option Nat
  | [], _ => none
  | (k, v) :: rest, sid => if k == sid then some v else lookupShortId rest sid

def bucketOf (bucketCount : Nat) (sid : UInt64) : Nat :=
  if bucketCount == 0 then sid.toNat else sid.toNat % bucketCount

def bucketSize (bucketCount : Nat) (acc : List (UInt64 × Nat)) (b : Nat) : Nat :=
  (acc.filter (fun p => bucketOf bucketCount p.1 == b)).length

def UINT16_RANGE : Nat := 65536

inductive ShortIdMapResult where
  | ok (m : List (UInt64 × Nat))
  | failed
  | diverges
  deriving DecidableEq, Repr

def scanIndexOffset (avail : Array (Option TxRef)) (i off : Nat) : Option Nat :=
  let p := nextEmptySlot avail (i + off)
  if p < i + UINT16_RANGE then
    some (p - i)
  else
    let q := nextEmptySlot avail i
    if q < i + off then some (q - i) else none

def assignShortId (acc : List (UInt64 × Nat)) (sid : UInt64) (slot : Nat) :
    List (UInt64 × Nat) × Bool :=
  match lookupShortId acc sid with
  | some _ => (acc.map (fun p => if p.1 == sid then (sid, slot) else p), true)
  | none => ((sid, slot) :: acc, false)

def buildShortIdMapAux (avail : Array (Option TxRef)) (i off : Nat)
    (acc : List (UInt64 × Nat)) (dup : Bool) (bucketCount : Nat := 0) :
    List UInt64 → ShortIdMapResult
  | [] => if dup then .failed else .ok acc
  | sid :: rest =>
    match scanIndexOffset avail i off with
    | none => .diverges
    | some off' =>
      let (acc', isDup) := assignShortId acc sid ((i + off') % UINT16_RANGE)
      if bucketSize bucketCount acc' (bucketOf bucketCount sid) > MAX_SHORTTXID_BUCKET_SIZE then
        .failed
      else
        buildShortIdMapAux avail (i + 1) off' acc' (dup || isDup) bucketCount rest

def buildShortIdMap (avail : Array (Option TxRef)) (sids : List UInt64)
    (bucketCount : Nat := 0) : ShortIdMapResult :=
  buildShortIdMapAux avail 0 0 [] false bucketCount sids

def scanMempoolStep (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat))
    (avail : Array (Option TxRef)) (src : Array TxSource) (availCount : Nat)
    (entry : MempoolEntry) : Array (Option TxRef) × Array TxSource × Nat :=
  let sid := getShortID k0 k1 entry.wtxid
  match lookupShortId shortMap sid with
  | none => (avail, src, availCount)
  | some idx =>
    match src.getD idx .none with
    | .none =>
      (avail.set! idx (some entry.tx), src.set! idx .mempool, availCount + 1)
    | .collided =>
      (avail, src, availCount)
    | _ =>
      (avail.set! idx none, src.set! idx .collided, availCount - 1)

def scanMempoolAux (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat)) (shortCount : Nat)
    (avail : Array (Option TxRef)) (src : Array TxSource) (availCount : Nat) :
    List MempoolEntry → Array (Option TxRef) × Array TxSource × Nat
  | [] => (avail, src, availCount)
  | entry :: rest =>
    let (avail', src', cnt') := scanMempoolStep k0 k1 shortMap avail src availCount entry
    if cnt' == shortCount then
      (avail', src', cnt')
    else
      scanMempoolAux k0 k1 shortMap shortCount avail' src' cnt' rest

def scanExtraStep (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat))
    (avail : Array (Option TxRef)) (src : Array TxSource) (availCount : Nat)
    (entry : ExtraTxnEntry) : Array (Option TxRef) × Array TxSource × Nat :=
  let sid := getShortID k0 k1 entry.wtxid
  match lookupShortId shortMap sid with
  | none => (avail, src, availCount)
  | some idx =>
    match src.getD idx .none with
    | .none =>
      (avail.set! idx (some entry.tx), src.set! idx .extra, availCount + 1)
    | .collided =>
      (avail, src, availCount)
    | _ =>
      let existingWtxid := (avail.getD idx none).map (·.wtxid)
      if existingWtxid != some entry.tx.wtxid then
        (avail.set! idx none, src.set! idx .collided, availCount - 1)
      else
        (avail, src, availCount)

def scanExtraAux (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat)) (shortCount : Nat)
    (avail : Array (Option TxRef)) (src : Array TxSource) (availCount : Nat) :
    List ExtraTxnEntry → Array (Option TxRef) × Array TxSource × Nat
  | [] => (avail, src, availCount)
  | entry :: rest =>
    let (avail', src', cnt') := scanExtraStep k0 k1 shortMap avail src availCount entry
    if cnt' == shortCount then
      (avail', src', cnt')
    else
      scanExtraAux k0 k1 shortMap shortCount avail' src' cnt' rest

def initData (pdb : PartiallyDownloadedBlock) (cmpct : CmpctBlock)
    (mempool : List MempoolEntry) (extra : List ExtraTxnEntry) (bucketCount : Nat := 0) :
    ReadStatus × PartiallyDownloadedBlock :=
  if cmpct.header.isNull || (cmpct.shorttxids.isEmpty && cmpct.prefilledtxn.isEmpty) then
    (.invalid, pdb)
  else if cmpct.blockTxCount > MAX_BLOCK_TX_COUNT then
    (.invalid, pdb)
  else if !pdb.header.isNull || !pdb.txnAvailable.isEmpty then
    (.invalid, pdb)
  else
    let txCount := cmpct.blockTxCount
    let avail0 : Array (Option TxRef) := Array.replicate txCount none
    let (preOk, avail1) := placePrefilledAux cmpct.shorttxids.length 0 0 avail0 cmpct.prefilledtxn
    if !preOk then
      (.invalid, { header := cmpct.header, txnAvailable := avail1 })
    else
      match buildShortIdMap avail1 cmpct.shorttxids bucketCount with
      | .diverges =>
        (.diverges, { header := cmpct.header, txnAvailable := avail1 })
      | .failed =>
        (.failed, { header := cmpct.header, txnAvailable := avail1 })
      | .ok shortMap =>
        let (k0, k1) := fillShortTxIDSelector cmpct.header cmpct.nonce
        let src0 : Array TxSource := Array.replicate txCount .none
        let shortCount := cmpct.shorttxids.length
        let (avail2, src2, cnt2) :=
          scanMempoolAux k0 k1 shortMap shortCount avail1 src0 0 mempool
        let (avail3, _, _) :=
          scanExtraAux k0 k1 shortMap shortCount avail2 src2 cnt2 extra
        (.ok, { header := cmpct.header, txnAvailable := avail3 })

def isTxAvailable (pdb : PartiallyDownloadedBlock) (index : Nat) : Bool :=
  if pdb.header.isNull then
    false
  else
    match pdb.txnAvailable[index]? with
    | some (some _) => true
    | _ => false

def countMissingList : List (Option TxRef) → Nat
  | [] => 0
  | none :: rest => 1 + countMissingList rest
  | some _ :: rest => countMissingList rest

def countMissing (avail : Array (Option TxRef)) : Nat :=
  countMissingList avail.toList

def fillSlotsAux (avail : Array (Option TxRef)) (i : Nat) (missing : List TxRef)
    (movedAvail : Array (Option TxRef)) (accRev : List TxRef) :
    Option (List TxRef × List TxRef) × Array (Option TxRef) :=
  if h : i < avail.size then
    match avail[i] with
    | none =>
      match missing with
      | [] => (none, movedAvail)
      | tx :: rest =>
        fillSlotsAux avail (i + 1) rest movedAvail (tx :: accRev)
    | some tx =>
      fillSlotsAux avail (i + 1) missing (movedAvail.set! i none) (tx :: accRev)
  else
    (some (accRev.reverse, missing), movedAvail)
termination_by avail.size - i

def fillBlock (pdb : PartiallyDownloadedBlock) (vtxMissing : List TxRef)
    (segwitActive : Bool) (isMutated : Block → Bool → Bool) :
    ReadStatus × PartiallyDownloadedBlock × Option Block :=
  if pdb.header.isNull then
    (.invalid, pdb, none)
  else
    match fillSlotsAux pdb.txnAvailable 0 vtxMissing pdb.txnAvailable [] with
    | (none, movedAvail) =>
      (.invalid, { pdb with txnAvailable := movedAvail }, none)
    | (some (vtx, remMissing), _) =>
      let cleared : PartiallyDownloadedBlock := PartiallyDownloadedBlock.empty
      if !remMissing.isEmpty then
        (.invalid, cleared, none)
      else
        let blk : Block := { header := pdb.header, vtx := vtx }
        if isMutated blk segwitActive then
          (.failed, cleared, none)
        else
          (.ok, cleared, some blk)

end CmpctBlock
