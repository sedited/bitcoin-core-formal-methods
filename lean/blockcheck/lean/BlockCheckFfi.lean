import BlockTypes
import Subsidy
import Mtp
import Merkle
import WitnessCommit
import HeaderCheck
import BlockCheck
import Common.Wire

open Wire
open BlockCheck

namespace Ffi

def _root_.Wire.Rd.hash256 (r : Rd) : Hash256 × Rd :=
  r.rawList 32

def doSubsidy (rec : ByteArray) : Wr :=
  let r := Rd.mk rec 0
  let (height, r) := r.u32
  let (interval, _) := r.u32
  let sub := getBlockSubsidy height.toNat interval.toNat
  (Wr.mk ByteArray.empty).u64 (UInt64.ofNat sub)

def doMtp (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (count, r0) := r.u32
  let mut rCur := r0
  let mut times : Array Int := #[]
  for _ in [0:count.toNat] do
    let (t, r1) := rCur.i64
    times := times.push t
    rCur := r1
  let mtp := getMedianTimePast times.toList
  return (Wr.mk ByteArray.empty).i64 mtp

def doMerkle (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (count, r0) := r.u32
  let mut rCur := r0
  let mut txids : Array Hash256 := #[]
  for _ in [0:count.toNat] do
    let (h, r1) := rCur.hash256
    txids := txids.push h
    rCur := r1
  let mut wtxids : Array Hash256 := #[]
  for _ in [0:count.toNat] do
    let (h, r1) := rCur.hash256
    wtxids := wtxids.push h
    rCur := r1
  let (cmRoot, cmMut) := computeMerkleRoot txids.toList
  let (bmRoot, bmMut) := blockMerkleRoot txids.toList
  let wmRoot := blockWitnessMerkleRoot wtxids.toList
  let mut w := Wr.mk ByteArray.empty
  w := w.rawList cmRoot
  w := w.bool cmMut
  w := w.rawList bmRoot
  w := w.bool bmMut
  w := w.rawList wmRoot
  return w

def doWitnessCommit (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (scriptList, _) := r.list Rd.lenList
  let idx := getWitnessCommitmentIndex scriptList
  let commitHash :=
    if idx ≥ 0 then extractCommitmentHash (scriptList[idx.toNat]!)
    else zeroHash
  let mut w := Wr.mk ByteArray.empty
  w := w.i32 idx
  w := w.rawList commitHash
  return w

def doHeaderCheck (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (fCheckPow, r) := r.bool
  let (version, r) := r.i32
  let (time, r) := r.i64
  let (bits, r) := r.u32
  let (powValid, r) := r.bool
  let (height, r) := r.u32
  let (prevBits, r) := r.u32
  let (expectedBits, r) := r.u32
  let (prevMtp, r) := r.i64
  let (adjustedTime, r) := r.i64
  let (flags, r) := r.u8
  let (periodFirstTime, _) := r.i64
  let hdr : BlockHeaderInfo := {
    version := version
    time := time
    bits := bits
    powValid := powValid
  }
  let ctx : HeaderCtx := {
    height := height.toNat
    prevBits := prevBits
    expectedBits := expectedBits
    prevMtp := prevMtp
    adjustedTime := adjustedTime
    bip34Active := (flags &&& 1) != 0
    bip66Active := (flags &&& 2) != 0
    bip65Active := (flags &&& 4) != 0
    enforceBip94 := (flags &&& 8) != 0
    periodFirstTime := periodFirstTime
    isRetargetBoundary := (flags &&& 16) != 0
  }
  let cbhOk := checkBlockHeader hdr fCheckPow
  let ctxHdrOk := contextualCheckBlockHeader hdr ctx
  let combinedOk := cbhOk && ctxHdrOk
  let mut w := Wr.mk ByteArray.empty
  w := w.bool cbhOk
  w := w.bool ctxHdrOk
  w := w.bool combinedOk
  return w

def doContextualBlock (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (extraBip34Height, r) := r.u32
  let (height, r) := r.u32
  let (prevMtp, r) := r.i64
  let (blockTime, r) := r.i64
  let (flags, r) := r.u8
  let (blockWeight, r) := r.u64
  let (witnessMerkleRoot, r) := r.hash256
  let (scriptSig, r) := r.lenList
  let (voutScripts, r) := r.list Rd.lenList
  let (witnessStack, _) := r.list Rd.lenList
  let ctx : ContextualBlockCtx := {
    height := height.toNat
    prevMtp := prevMtp
    blockTime := blockTime
    bip34Active := (flags &&& 1) != 0
    bip113Active := (flags &&& 2) != 0
    segwitActive := (flags &&& 4) != 0
    allTxsFinal := (flags &&& 8) != 0
    anyTxHasWitness := (flags &&& 16) != 0
    blockWeight := blockWeight.toNat
    witnessMerkleRoot := witnessMerkleRoot
    coinbase := {
      scriptSig := scriptSig
      voutScripts := voutScripts
      hasWitness := (flags &&& 32) != 0
      witnessStack := witnessStack
    }
  }
  let bip34Enc := encodeBip34Height extraBip34Height.toNat
  let witCommitOk := checkWitnessCommitment ctx
  let ctxBlockOk := contextualCheckBlock ctx
  let mut w := Wr.mk ByteArray.empty
  w := w.lenList bip34Enc
  w := w.bool witCommitOk
  w := w.bool ctxBlockOk
  return w

@[export lean_blockcheck_subsidy]
def leanBlockcheckSubsidy (rec : ByteArray) : ByteArray :=
  (doSubsidy rec).b

@[export lean_blockcheck_mtp]
def leanBlockcheckMtp (rec : ByteArray) : ByteArray :=
  (doMtp rec).b

@[export lean_blockcheck_merkle]
def leanBlockcheckMerkle (rec : ByteArray) : ByteArray :=
  (doMerkle rec).b

@[export lean_blockcheck_witness_commit]
def leanBlockcheckWitnessCommit (rec : ByteArray) : ByteArray :=
  (doWitnessCommit rec).b

@[export lean_blockcheck_header_check]
def leanBlockcheckHeaderCheck (rec : ByteArray) : ByteArray :=
  (doHeaderCheck rec).b

@[export lean_blockcheck_contextual_block]
def leanBlockcheckContextualBlock (rec : ByteArray) : ByteArray :=
  (doContextualBlock rec).b

end Ffi
