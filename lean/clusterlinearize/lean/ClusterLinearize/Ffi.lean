import Common.FeeFrac
import Common.FeeFracCore
import ClusterLinearize.Graph
import ClusterLinearize.Sfl
import Common.Wire

open Wire
open Common
open ClusterLinearize

namespace Ffi

def ordToU8 : Ordering → UInt8
  | .lt => 0
  | .eq => 1
  | .gt => 2

def readDepGraph (r : Rd) : DepGraph × Rd := Id.run do
  let (nU, r0) := r.u32
  let n := nU.toNat
  let mut rCur := r0
  let mut g := DepGraph.empty
  for _ in [0:n] do
    let (fr, r1) := rCur.feefrac
    g := (g.addTransaction fr).1
    rCur := r1
  let (mU, r2) := rCur.u32
  rCur := r2
  for _ in [0:mU.toNat] do
    let (pU, r3) := rCur.u32
    let (cU, r4) := r3.u32
    if pU.toNat < n && cU.toNat < n then
      g := g.addDependencies (1 <<< pU.toNat) cU.toNat
    rCur := r4
  let (delMask, r5) := rCur.u64
  if delMask != 0 then
    g := g.removeTransactions delMask.toNat
  return (g, r5)

def _root_.Wire.Rd.feefracC (r : Rd) : FeeFracC × Rd :=
  let (f, r1) := r.u64
  let (s, r2) := r1.u32
  (FeeFracC.make (Int64.ofUInt64 f) (Int32.ofUInt32 s), r2)

def _root_.Wire.Wr.feefracC (w : Wr) (f : FeeFracC) : Wr :=
  (w.u64 f.fee.toUInt64).u32 f.size.toUInt32

def doFeeFracCmp (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (a, r) := r.feefracC
  let (b, r) := r.feefracC
  let (c, r) := r.feefracC
  let (d, r) := r.feefracC
  let (p, r) := r.feefracC
  let (q, r) := r.feefracC
  let (ev, r) := r.feefracC
  let (atU, _) := r.u32
  let atSize := Int32.ofUInt32 atU
  let mut w := Wr.mk ByteArray.empty
  w := w.u8 (ordToU8 (FeeFracC.byRatioCmp a b))
  w := w.u8 (ordToU8 (FeeFracC.byRatioNegSizeCmp a b))
  w := w.bool a.isEmpty
  w := w.bool b.isEmpty
  w := w.bool FeeFracC.empty.isEmpty
  w := w.feefracC FeeFracC.empty
  w := w.bool (a.beq b)
  w := w.feefracC (FeeFracC.add c d)
  w := w.feefracC (FeeFracC.addAssign c d)
  w := w.feefracC (FeeFracC.sub p q)
  w := w.feefracC (FeeFracC.subAssign p q)
  w := w.u64 (ev.evaluateFeeDown atSize).toUInt64
  w := w.u64 (ev.evaluateFeeUp atSize).toUInt64
  return w

def doDepGraphOps (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (g, r) := readDepGraph r
  let (qMask, r) := r.u64
  let (qTx, r) := r.u32
  let (appLin, _) := r.natList
  let mut w := Wr.mk ByteArray.empty
  let sub := qMask.toNat &&& g.positions
  w := w.u64 (UInt64.ofNat g.positions)
  w := w.u32 (UInt32.ofNat g.positionRange)
  w := w.u32 (UInt32.ofNat g.txCount)
  w := w.bool g.isAcyclic
  w := w.bool g.isConnected
  w := w.bool (g.isConnectedSubset sub)
  w := w.u32 (UInt32.ofNat g.countDependencies)
  w := w.feefrac (g.feeRateMask sub)
  let cc := if maskHas sub qTx.toNat then g.getConnectedComponent sub qTx.toNat else 0
  w := w.u64 (UInt64.ofNat cc)
  let fcc := g.findConnectedComponent sub
  w := w.u64 (UInt64.ofNat fcc)
  let pos := g.positionsList
  w := w.u32 (UInt32.ofNat pos.length)
  for i in pos do
    w := w.u32 (UInt32.ofNat i)
    w := w.u64 (UInt64.ofNat (g.ancestors i))
    w := w.u64 (UInt64.ofNat (g.descendants i))
    w := w.u64 (UInt64.ofNat (g.getReducedParents i))
    w := w.u64 (UInt64.ofNat (g.getReducedChildren i))
  let appOut := g.appendTopo appLin sub
  w := w.u32 (UInt32.ofNat appOut.length)
  for x in appOut do
    w := w.u32 (UInt32.ofNat x)
  return w

def doCompareChunks (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (c0, r) := r.feeFracList
  let (c1, _) := r.feeFracList
  let ord := compareChunks c0 c1
  let mut w := Wr.mk ByteArray.empty
  w := w.u8 (partOrdToU8 ord)
  return w

def doChunkLinearize (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (g, r) := readDepGraph r
  let (lin, _) := r.natList
  let chunks := chunkLinearization g lin
  let infos := chunkLinearizationInfo g lin
  let mut w := Wr.mk ByteArray.empty
  w := w.u32 (UInt32.ofNat chunks.length)
  for c in chunks do
    w := w.feefrac c
  w := w.u32 (UInt32.ofNat infos.length)
  for info in infos do
    w := w.u64 (UInt64.ofNat info.transactions)
    w := w.feefrac info.feerate
  return w

def doPostLinearize (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (g, r) := readDepGraph r
  let (lin, _) := r.natList
  let outLin := postLinearize g lin
  let inChunks := chunkLinearization g lin
  let outChunks := chunkLinearization g outLin
  let cmp := compareChunks outChunks inChunks
  let mut w := Wr.mk ByteArray.empty
  w := w.bool g.isAcyclic
  w := w.bool (g.isTopoValid lin)
  w := w.bool (g.isTopoValid outLin)
  w := w.u32 (UInt32.ofNat outLin.length)
  for idx in outLin do
    w := w.u32 (UInt32.ofNat idx)
  w := w.u32 (UInt32.ofNat outChunks.length)
  for c in outChunks do
    w := w.feefrac c
  w := w.u8 (partOrdToU8 cmp)
  return w

def doMergeLinearizations (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (g, r) := readDepGraph r
  let (l1, r) := r.natList
  let (l2, _) := r.natList
  let merged := mergeLinearizations g l1 l2
  let c1 := chunkLinearization g l1
  let c2 := chunkLinearization g l2
  let cm := chunkLinearization g merged
  let cmp1 := compareChunks cm c1
  let cmp2 := compareChunks cm c2
  let mut w := Wr.mk ByteArray.empty
  w := w.bool (g.isTopoValid merged)
  w := w.u32 (UInt32.ofNat merged.length)
  for idx in merged do
    w := w.u32 (UInt32.ofNat idx)
  w := w.u32 (UInt32.ofNat cm.length)
  for c in cm do
    w := w.feefrac c
  w := w.u8 (partOrdToU8 cmp1)
  w := w.u8 (partOrdToU8 cmp2)
  return w

def doLinearize (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (g, r) := readDepGraph r
  let (maxCost, r) := r.u64
  let (rngSeed, r) := r.u64
  let (oldLin, r) := r.natList
  let (isTopo, r) := r.bool
  let (rank, _) := r.natList
  let ord : Nat → Nat → Ordering :=
    if rank.isEmpty then indexTxOrder else fun a b => compare (rank.getD a a) (rank.getD b b)
  let st0 := SpanningForestState.init g rngSeed
  let st1 :=
    if !oldLin.isEmpty then
      let stL := st0.loadLinearization oldLin
      if !isTopo then stL.makeTopological else stL
    else
      st0.makeTopological
  let (st2, _) := st1.optimize maxCost.toNat
  let (st3, optimal) := st2.minimize maxCost.toNat
  let (lin, opt2, cost2) := linearize g maxCost.toNat rngSeed ord oldLin isTopo
  let chunks := chunkLinearization g lin
  let diag := st3.getDiagram
  let diagCmp := compareChunks chunks diag
  let stOpt := st3.isOptimal
  let mut w := Wr.mk ByteArray.empty
  w := w.bool (g.isTopoValid lin)
  w := w.bool (optimal && opt2)
  w := w.bool stOpt
  w := w.u64 (UInt64.ofNat cost2)
  w := w.u8 (partOrdToU8 diagCmp)
  w := w.u32 (UInt32.ofNat lin.length)
  for idx in lin do
    w := w.u32 (UInt32.ofNat idx)
  w := w.u32 (UInt32.ofNat chunks.length)
  for c in chunks do
    w := w.feefrac c
  return w

@[export lean_clusterlin_feefrac_cmp]
def leanClusterlinFeefracCmp (rec : ByteArray) : ByteArray :=
  (doFeeFracCmp rec).b

@[export lean_clusterlin_depgraph_ops]
def leanClusterlinDepgraphOps (rec : ByteArray) : ByteArray :=
  (doDepGraphOps rec).b

@[export lean_clusterlin_compare_chunks]
def leanClusterlinCompareChunks (rec : ByteArray) : ByteArray :=
  (doCompareChunks rec).b

@[export lean_clusterlin_chunk_linearize]
def leanClusterlinChunkLinearize (rec : ByteArray) : ByteArray :=
  (doChunkLinearize rec).b

@[export lean_clusterlin_post_linearize]
def leanClusterlinPostLinearize (rec : ByteArray) : ByteArray :=
  (doPostLinearize rec).b

@[export lean_clusterlin_merge_linearizations]
def leanClusterlinMergeLinearizations (rec : ByteArray) : ByteArray :=
  (doMergeLinearizations rec).b

@[export lean_clusterlin_linearize]
def leanClusterlinLinearize (rec : ByteArray) : ByteArray :=
  (doLinearize rec).b

end Ffi
