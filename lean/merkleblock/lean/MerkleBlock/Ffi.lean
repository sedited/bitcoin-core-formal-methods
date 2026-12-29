import MerkleBlock.Types
import MerkleBlock.Bits
import MerkleBlock.Tree
import Common.Wire

open Wire
open MerkleBlock

namespace MerkleBlock.Ffi

private def writeHashList (w : Wr) (hs : List Hash256) : Wr :=
  w.list Wr.rawList hs

private def writeBoolList (w : Wr) (bs : List Bool) : Wr :=
  w.list Wr.bool bs

/-- Run `extractMatches` together with the exact traversal state `(bad, matched, indices)`
    matching Bitcoin Core's `CPartialMerkleTree::ExtractMatches` side effects. -/
private def writeExtractResult (w : Wr) (pmt : PartialMerkleTree) : Wr :=
  let ext := extractMatches pmt
  let extRoot := match ext with
    | none => zeroHash
    | some (r, _, _) => r
  let nTx := pmt.nTransactions.toNat
  let st : ExtractState Hash256 :=
    if nTx == 0 || nTx > MAX_PMT_TXS || pmt.vHash.length > nTx || pmt.vBits.length < pmt.vHash.length then
      ⟨0, 0, [], [], false⟩
    else
      let nHeight := calcTreeHeight nTx
      (traverseAndExtractGeneric merkleCompress zeroHash nTx pmt.vHash pmt.vBits nHeight 0 ⟨0, 0, [], [], false⟩).2
  let w := w.rawList extRoot
  let w := w.bool st.bad
  let w := writeHashList w st.matched
  w.natList st.indices

private def doPmtBuildExtract (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (n, r1) := r0.u32
  let mut rCur := r1
  let mut txids : Array Hash256 := #[]
  for _ in [0:n.toNat] do
    let (h, rNext) := rCur.rawList 32
    txids := txids.push h
    rCur := rNext
  let mut vMatch : Array Bool := #[]
  for _ in [0:n.toNat] do
    let (b, rNext) := rCur.bool
    vMatch := vMatch.push b
    rCur := rNext
  let pmt := buildPartialMerkleTree txids.toList vMatch.toList
  let ser := serializePartialMerkleTree pmt
  let mut w := Wr.mk ByteArray.empty
  w := w.u32 pmt.nTransactions
  w := writeHashList w pmt.vHash
  w := writeBoolList w pmt.vBits
  w := w.lenList ser
  w := writeExtractResult w pmt
  return w

private def doPmtWire (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (op, r) := r0.u8
  let mut w := Wr.mk ByteArray.empty
  if op == 0 then
    let (wire, _) := r.lenList
    match unserializePartialMerkleTree wire with
    | none =>
      w := w.u8 0
    | some (pmt, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := w.u32 pmt.nTransactions
      w := writeHashList w pmt.vHash
      w := writeBoolList w pmt.vBits
      w := w.lenList (serializePartialMerkleTree pmt)
      w := writeExtractResult w pmt
  else
    let (bits, r1) := r.list Rd.bool
    let (rawBytes, _) := r1.lenList
    w := w.lenList (packBits bits)
    w := writeBoolList w (unpackBits rawBytes)
  return w

private def doMerkleBlockWire (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (wire, _) := r0.lenList
  let mut w := Wr.mk ByteArray.empty
  match unserializeMerkleBlock wire with
  | none =>
    w := w.u8 0
  | some (mb, rest) =>
    w := w.u8 1
    w := w.u32 rest.length.toUInt32
    w := w.lenList (serializeMerkleBlock mb)
    w := w.u32 mb.header.version.toUInt32
    w := w.rawList mb.header.prevBlock
    w := w.rawList mb.header.merkleRoot
    w := w.u32 mb.header.time
    w := w.u32 mb.header.bits
    w := w.u32 mb.header.nonce
    w := w.u32 mb.txn.nTransactions
    w := writeExtractResult w mb.txn
  return w

@[export lean_merkleblock_pmt_build_extract]
def leanMerkleBlockPmtBuildExtract (rec : ByteArray) : ByteArray :=
  (doPmtBuildExtract rec).b

@[export lean_merkleblock_pmt_wire]
def leanMerkleBlockPmtWire (rec : ByteArray) : ByteArray :=
  (doPmtWire rec).b

@[export lean_merkleblock_merkleblock_wire]
def leanMerkleBlockWire (rec : ByteArray) : ByteArray :=
  (doMerkleBlockWire rec).b

end MerkleBlock.Ffi
