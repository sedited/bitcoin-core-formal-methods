import Common.FeeFrac
import Linearize
import Stateful
import Common.Wire

open Wire
open Common TxGraph

namespace Ffi

def _root_.Wire.Rd.slotLins (r : Rd) : List (Nat × List Nat) × Rd :=
  r.list fun rCur =>
    let (id, r1) := rCur.u32
    let (lin, r2) := r1.natList
    ((id.toNat, lin), r2)

def _root_.Wire.Rd.levelLins (r : Rd) : List (Bool × Nat × List Nat) × Rd :=
  r.list fun rCur =>
    let (isTop, r1) := rCur.bool
    let (id, r2) := r1.u32
    let (lin, r3) := r2.natList
    ((isTop, id.toNat, lin), r3)

def u8ToOrd : UInt8 → Ordering
  | 0 => .lt
  | 1 => .eq
  | _ => .gt

def wrOk (ok : Bool) (code : UInt8) : Wr :=
  ((Wr.mk ByteArray.empty).bool ok).u8 (if ok then 0 else code)

def doStateQuery (st : OracleState) (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (q, r) := r.u8
  let mut w := Wr.mk ByteArray.empty
  match q with
  | 0 =>
    let haveStg := st.graph.haveStaging
    let overMain := st.graph.isOversized false
    let overTop := if haveStg then st.graph.isOversized true else overMain
    let cntMain := st.graph.txCount false
    let cntTop := if haveStg then st.graph.txCount true else cntMain
    w := w.bool haveStg
    w := w.bool overMain
    w := w.bool overTop
    w := w.u32 (UInt32.ofNat cntMain)
    w := w.u32 (UInt32.ofNat cntTop)
    return w
  | 1 =>
    let (p, r) := r.u32
    let (c, _) := r.u32
    return w.bool (st.graph.topLevel.canAddDep p.toNat c.toNat)
  | 2 =>
    let (id, r) := r.u32
    let (isDesc, r) := r.bool
    let (bothLevels, _) := r.bool
    let ids := st.graph.removalClosure id.toNat isDesc bothLevels
    w := w.u32 (UInt32.ofNat ids.length)
    for x in ids do
      w := w.u32 (UInt32.ofNat x)
    return w
  | 3 =>
    let (id, _) := r.u32
    w := w.bool (st.graph.existsTx false id.toNat)
    w := w.bool (st.graph.existsTx true id.toNat)
    return w
  | _ =>
    return w

def doStateStep (st : OracleState) (rec : ByteArray) : OracleState × Wr := Id.run do
  let r := Rd.mk rec 0
  let (op, r) := r.u8
  match op with
  | 0 =>
    let (id, r) := r.u32
    let (fr, r) := r.feefrac
    let (txid, _) := r.u64
    (st.addTransaction id.toNat fr txid.toNat, wrOk true 0)
  | 1 =>
    let (p, r) := r.u32
    let (c, _) := r.u32
    (st.addDependency p.toNat c.toNat, wrOk true 0)
  | 2 =>
    let (id, _) := r.u32
    (st.removeTransaction id.toNat, wrOk true 0)
  | 3 =>
    let (id, _) := r.u32
    (st.destroyRef id.toNat, wrOk true 0)
  | 4 =>
    let (id, r) := r.u32
    let (fee, _) := r.i64
    (st.setTransactionFee id.toNat fee, wrOk true 0)
  | 5 =>
    (st.startStaging, wrOk true 0)
  | 6 =>
    (st.commitStaging, wrOk true 0)
  | 7 =>
    (st.abortStaging, wrOk true 0)
  | 8 =>
    let (removed, _) := r.natList
    match st.applyTrim removed with
    | some st' => (st', wrOk true 0)
    | none => (st, wrOk false 8)
  | 9 =>
    let (haveStg, r) := r.bool
    let (overMain, r) := r.bool
    let (overTop, r) := r.bool
    let (cntMain, r) := r.u32
    let (cntTop, r) := r.u32
    let (checkMem, r) := r.bool
    let (memZero, r) := r.bool
    let (nChecks, r) := r.u32
    let modelHaveStg := st.graph.haveStaging
    let modelOverMain := st.graph.isOversized false
    let modelOverTop := if modelHaveStg then st.graph.isOversized true else modelOverMain
    let modelCntMain := st.graph.txCount false
    let modelCntTop := if modelHaveStg then st.graph.txCount true else modelCntMain
    let mut ok :=
      (haveStg == modelHaveStg) &&
      (overMain == modelOverMain) &&
      (overTop == modelOverTop) &&
      (cntMain.toNat == modelCntMain) &&
      (cntTop.toNat == modelCntTop) &&
      (!checkMem || (memZero == (modelCntMain == 0)))
    let mut rCur := r
    for _ in [0:nChecks.toNat] do
      let (id, r1) := rCur.u32
      let (exM, r2) := r1.bool
      let (exT, r3) := r2.bool
      let (indFr, r4) := r3.feefrac
      rCur := r4
      if exM != st.graph.existsTx false id.toNat ||
         exT != st.graph.existsTx true id.toNat ||
         indFr != st.graph.individualFeerate id.toNat then
        ok := false
    (st, wrOk ok 9)
  | 10 =>
    let (isTop, r) := r.bool
    let (id, r) := r.u32
    let (got, _) := r.natList
    (st, wrOk (verifyAncestors st.graph isTop id.toNat got) 10)
  | 11 =>
    let (isTop, r) := r.bool
    let (id, r) := r.u32
    let (got, _) := r.natList
    (st, wrOk (verifyDescendants st.graph isTop id.toNat got) 11)
  | 12 =>
    let (isTop, r) := r.bool
    let (args, r) := r.natList
    let (got, _) := r.natList
    (st, wrOk (verifyAncestorsUnion st.graph isTop args got) 12)
  | 13 =>
    let (isTop, r) := r.bool
    let (args, r) := r.natList
    let (got, _) := r.natList
    (st, wrOk (verifyDescendantsUnion st.graph isTop args got) 13)
  | 14 =>
    let (isTop, r) := r.bool
    let (args, r) := r.natList
    let (got, _) := r.u32
    (st, wrOk (verifyCountDistinctClusters st.graph isTop args got.toNat) 14)
  | 15 =>
    let (isTop, r) := r.bool
    let (id, r) := r.u32
    let (got, r) := r.natList
    let (hasCfr, r) := r.bool
    let ok1 := verifyCluster st.graph isTop id.toNat got (st.levelOptimal isTop)
    if !ok1 then
      (st, wrOk false 15)
    else if hasCfr then
      let (cfrs, _) := r.feeFracList
      (st, wrOk (verifyClusterChunkFeerates st.graph got cfrs) 15)
    else
      (st, wrOk true 0)
  | 16 =>
    let (id, r) := r.u32
    let (got, r) := r.feefrac
    let (lin, _) := r.natList
    (st, wrOk (st.verifyMainChunkFeerate id.toNat got lin) 16)
  | 17 =>
    let (a, r) := r.u32
    let (b, r) := r.u32
    let (ordU, r) := r.u8
    let (linA, r) := r.natList
    let (linB, _) := r.natList
    (st, wrOk (st.verifyCompareMainOrder a.toNat b.toNat (u8ToOrd ordU) linA linB) 17)
  | 18 =>
    let (txs, r) := r.natList
    let (fr, r) := r.feefrac
    let (pairs, _) := r.slotLins
    (st, wrOk (st.verifyWorstMainChunk txs fr pairs) 18)
  | 19 =>
    let (mDiag, r) := r.feeFracList
    let (sDiag, _) := r.feeFracList
    (st, wrOk (verifyMainStagingDiagrams st.graph mDiag sDiag) 19)
  | 20 =>
    let (mDiag, r) := r.feeFracList
    let (sDiag, r) := r.feeFracList
    let (mPairs, r) := r.slotLins
    let (tPairs, _) := r.slotLins
    (st, wrOk (st.verifyFullDiagrams mDiag sDiag mPairs tPairs) 20)
  | 21 =>
    let (bid, _) := r.u32
    if st.graph.isOversized false then
      (st, wrOk false 21)
    else
      ({ st with builders := (bid.toNat, BlockBuilderState.empty) :: st.builders }, wrOk true 0)
  | 22 =>
    let (bid, r) := r.u32
    let (action, r) := r.u8
    let (hasChunk, r) := r.bool
    let chunkOpt :=
      if hasChunk then
        let (txs, r1) := r.natList
        let (fr, _) := r1.feefrac
        some (txs, fr)
      else none
    match st.builders.find? (fun p => p.1 == bid.toNat) with
    | none => (st, wrOk false 22)
    | some (_, bb) =>
      match verifyBlockBuilderStep st.graph bb chunkOpt action with
      | none => (st, wrOk false 22)
      | some bb' =>
        let bs' := st.builders.map (fun p => if p.1 == bid.toNat then (p.1, bb') else p)
        ({ st with builders := bs' }, wrOk true 0)
  | 23 =>
    let (bid, _) := r.u32
    ({ st with builders := st.builders.filter (fun p => p.1 != bid.toNat) }, wrOk true 0)
  | 24 =>
    let (nChunks, r) := r.u32
    let mut rCur := r
    let mut chunks : Array (List Nat × FeeFrac) := #[]
    for _ in [0:nChunks.toNat] do
      let (txs, r1) := rCur.natList
      let (fr, r2) := r1.feefrac
      chunks := chunks.push (txs, fr)
      rCur := r2
    let (worstTxs, rW) := rCur.natList
    let (worstFr, _) := rW.feefrac
    (st, wrOk (verifyFullBlockBuilderDrain st.graph chunks.toList worstTxs worstFr) 24)
  | 25 =>
    let (ret, r) := r.bool
    let (maxCost, r) := r.u64
    let (pairs, _) := r.levelLins
    match st.doWork ret maxCost.toNat pairs with
    | some st' => (st', wrOk true 0)
    | none => (st, wrOk false 25)
  | 26 =>
    let (pairs, r) := r.slotLins
    let (cfrs, r) := r.feeFracList
    let (live, r) := r.natList
    let (nOrd, r) := r.u32
    let mut rCur := r
    let mut ords : Array Ordering := #[]
    for _ in [0:nOrd.toNat] do
      let (o, r1) := rCur.u8
      ords := ords.push (u8ToOrd o)
      rCur := r1
    (st, wrOk (st.verifyFullMainOrder pairs cfrs live ords.toList) 26)
  | 27 =>
    let (isTop, r) := r.bool
    let (pairs, _) := r.slotLins
    (st, wrOk (st.verifyLins isTop pairs true).isSome 27)
  | _ =>
    (st, wrOk false 99)

@[export lean_txgraph_state_init]
def leanTxgraphStateInit (maxCount : UInt32) (maxSize : UInt64) (acceptableCost : UInt64) : OracleState :=
  OracleState.init maxCount.toNat maxSize.toNat acceptableCost.toNat

@[export lean_txgraph_state_query]
def leanTxgraphStateQuery (st : OracleState) (rec : ByteArray) : ByteArray :=
  (doStateQuery st rec).b

@[export lean_txgraph_state_step]
def leanTxgraphStateStep (st : OracleState) (rec : ByteArray) : OracleState × ByteArray :=
  let (st', w) := doStateStep st rec
  (st', w.b)

end Ffi
