import Common.FeeFrac
import Common.ChunkLinearize

open Common
open Common.ChunkLinearize (GraphOps)

namespace ClusterLinearize

def maskHas (m i : Nat) : Bool :=
  (m &&& (1 <<< i)) != 0

def maskSet (m i : Nat) : Nat :=
  m ||| (1 <<< i)

def maskSub (a b : Nat) : Nat :=
  a ^^^ (a &&& b)

def maskReset (m i : Nat) : Nat :=
  maskSub m (1 <<< i)

def maskIsSubset (a b : Nat) : Bool :=
  (a &&& b) == a

def maskOverlaps (a b : Nat) : Bool :=
  (a &&& b) != 0

def maskFill (n : Nat) : Nat :=
  (1 <<< n) - 1

def maskCount (m : Nat) : Nat :=
  if h : m = 0 then 0
  else (m % 2) + maskCount (m / 2)
termination_by m

def maskFirstAux (m idx : Nat) : Nat :=
  if h : m = 0 then idx
  else if m % 2 = 1 then idx
  else maskFirstAux (m / 2) (idx + 1)
termination_by m

def maskFirst (m : Nat) : Nat :=
  maskFirstAux m 0

def maskLowestZeroAux (m idx : Nat) : Nat :=
  if h : m = 0 then idx
  else if m % 2 = 0 then idx
  else maskLowestZeroAux (m / 2) (idx + 1)
termination_by m

def maskLowestZero (m : Nat) : Nat :=
  maskLowestZeroAux m 0

def maskToListAux (m idx : Nat) : List Nat :=
  if h : m = 0 then []
  else
    let rest := maskToListAux (m / 2) (idx + 1)
    if m % 2 = 1 then idx :: rest else rest
termination_by m

def maskToList (m : Nat) : List Nat :=
  maskToListAux m 0

def listToMask (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => maskSet acc x) 0

structure DepGraph where
  fees : Array FeeFrac
  anc : Array Nat
  desc : Array Nat
  used : Nat
  deriving Repr, BEq

def DepGraph.empty : DepGraph :=
  ⟨#[], #[], #[], 0⟩

def DepGraph.positions (g : DepGraph) : Nat :=
  g.used

def DepGraph.positionRange (g : DepGraph) : Nat :=
  g.fees.size

def DepGraph.txCount (g : DepGraph) : Nat :=
  maskCount g.used

def DepGraph.positionsList (g : DepGraph) : List Nat :=
  maskToList g.used

def DepGraph.feeRate (g : DepGraph) (i : Nat) : FeeFrac :=
  g.fees.getD i FeeFrac.empty

def DepGraph.ancestors (g : DepGraph) (i : Nat) : Nat :=
  g.anc.getD i 0

def DepGraph.descendants (g : DepGraph) (i : Nat) : Nat :=
  g.desc.getD i 0

def DepGraph.toGraphOps (g : DepGraph) : GraphOps :=
  ⟨g.feeRate, g.ancestors, g.descendants⟩

def DepGraph.addTransaction (g : DepGraph) (fr : FeeFrac) : DepGraph × Nat :=
  let idx := maskLowestZero g.used
  let bit := 1 <<< idx
  if idx == g.fees.size then
    ({ fees := g.fees.push fr
       anc := g.anc.push bit
       desc := g.desc.push bit
       used := maskSet g.used idx }, idx)
  else
    ({ fees := g.fees.set! idx fr
       anc := g.anc.set! idx bit
       desc := g.desc.set! idx bit
       used := maskSet g.used idx }, idx)

def DepGraph.trimTrailing (fees : Array FeeFrac) (anc desc : Array Nat) (used : Nat) :
    Array FeeFrac × Array Nat × Array Nat :=
  if h : fees.size = 0 then
    (fees, anc, desc)
  else if maskHas used (fees.size - 1) then
    (fees, anc, desc)
  else
    DepGraph.trimTrailing fees.pop anc.pop desc.pop used
termination_by fees.size

def DepGraph.removeTransactions (g : DepGraph) (del : Nat) : DepGraph := Id.run do
  let used' := maskSub g.used del
  let (fees', anc0, desc0) := DepGraph.trimTrailing g.fees g.anc g.desc used'
  let mut anc' := anc0
  let mut desc' := desc0
  for i in [0:fees'.size] do
    anc' := anc'.set! i ((anc'.getD i 0) &&& used')
    desc' := desc'.set! i ((desc'.getD i 0) &&& used')
  return { fees := fees', anc := anc', desc := desc', used := used' }

def DepGraph.addDependencies (g : DepGraph) (parentsMask child : Nat) : DepGraph := Id.run do
  if !maskHas g.used child then return g
  let childAnc := g.ancestors child
  let newPars := maskSub (parentsMask &&& g.used) childAnc
  let mut parAnc : Nat := 0
  for p in maskToList newPars do
    parAnc := parAnc ||| g.ancestors p
  parAnc := maskSub parAnc childAnc
  if parAnc == 0 then return g
  let chlDes := g.descendants child
  let mut newDesc := g.desc
  for a in maskToList parAnc do
    if a < newDesc.size then
      newDesc := newDesc.set! a ((newDesc.getD a 0) ||| chlDes)
  let mut newAnc := g.anc
  for d in maskToList chlDes do
    if d < newAnc.size then
      newAnc := newAnc.set! d ((newAnc.getD d 0) ||| parAnc)
  return { fees := g.fees, anc := newAnc, desc := newDesc, used := g.used }

def DepGraph.getReducedParents (g : DepGraph) (i : Nat) : Nat := Id.run do
  let mut parents := maskReset (g.ancestors i) i
  for p in maskToList parents do
    if maskHas parents p then
      parents := maskSet (maskSub parents (g.ancestors p)) p
  return parents

def DepGraph.getReducedChildren (g : DepGraph) (i : Nat) : Nat := Id.run do
  let mut children := maskReset (g.descendants i) i
  for c in maskToList children do
    if maskHas children c then
      children := maskSet (maskSub children (g.descendants c)) c
  return children

def DepGraph.feeRateMask (g : DepGraph) (elems : Nat) : FeeFrac :=
  (maskToList elems).foldl (fun acc pos => FeeFrac.add acc (g.feeRate pos)) FeeFrac.empty

def DepGraph.getConnectedComponentLoop (g : DepGraph) (todo : Nat) : Nat → Nat → Nat → Nat
  | 0, ret, _ => ret
  | fuel + 1, ret, toAdd =>
    if toAdd == 0 then ret
    else
      let ret' := (maskToList toAdd).foldl (fun acc a => acc ||| g.descendants a ||| g.ancestors a) ret
      let ret'' := ret' &&& todo
      let nextAdd := maskSub ret'' ret
      DepGraph.getConnectedComponentLoop g todo fuel ret'' nextAdd

def DepGraph.getConnectedComponent (g : DepGraph) (todo tx : Nat) : Nat :=
  if !maskHas todo tx then 0
  else DepGraph.getConnectedComponentLoop g todo (maskCount todo + 1) 0 (1 <<< tx)

def DepGraph.findConnectedComponent (g : DepGraph) (todo : Nat) : Nat :=
  if todo == 0 then 0
  else g.getConnectedComponent todo (maskFirst todo)

def DepGraph.isConnectedSubset (g : DepGraph) (subset : Nat) : Bool :=
  g.findConnectedComponent subset == subset

def DepGraph.isConnected (g : DepGraph) : Bool :=
  g.isConnectedSubset g.used

def DepGraph.appendTopo (g : DepGraph) (list : List Nat) (select : Nat) : List Nat :=
  let elems := maskToList select
  let sorted := elems.mergeSort (fun a b =>
    let ac := maskCount (g.ancestors a)
    let bc := maskCount (g.ancestors b)
    if ac != bc then ac < bc else a ≤ b)
  list ++ sorted

def DepGraph.isAcyclic (g : DepGraph) : Bool := Id.run do
  for i in maskToList g.used do
    if (g.ancestors i &&& g.descendants i) != (1 <<< i) then
      return false
  return true

def DepGraph.countDependencies (g : DepGraph) : Nat :=
  (maskToList g.used).foldl (fun acc i => acc + maskCount (g.getReducedParents i)) 0

def DepGraph.isTopoValidAux (g : DepGraph) (seen : Nat) : List Nat → Bool
  | [] => true
  | tx :: rest =>
    let nextSeen := maskSet seen tx
    if maskIsSubset (g.ancestors tx) nextSeen then
      g.isTopoValidAux nextSeen rest
    else
      false

def DepGraph.isTopoValid (g : DepGraph) (lin : List Nat) : Bool :=
  g.isTopoValidAux 0 lin

structure SetInfo where
  transactions : Nat
  feerate : FeeFrac
  deriving DecidableEq, Repr, BEq

def SetInfo.empty : SetInfo :=
  ⟨0, FeeFrac.empty⟩

def SetInfo.singleton (g : DepGraph) (pos : Nat) : SetInfo :=
  ⟨1 <<< pos, g.feeRate pos⟩

def SetInfo.add (a b : SetInfo) : SetInfo :=
  ⟨a.transactions ||| b.transactions, FeeFrac.add a.feerate b.feerate⟩

def SetInfo.sub (a b : SetInfo) : SetInfo :=
  ⟨maskSub a.transactions b.transactions, FeeFrac.sub a.feerate b.feerate⟩

def chunkLinearization (g : DepGraph) (lin : List Nat) : List FeeFrac :=
  Common.ChunkLinearize.chunkLinearization g.toGraphOps lin

def absorbChunkInfo (cur : SetInfo) : List SetInfo → List SetInfo
  | [] => [cur]
  | top :: rest =>
    if feeRateLt top.feerate cur.feerate then
      absorbChunkInfo (SetInfo.add top cur) rest
    else
      cur :: top :: rest

def chunkInfoRev (g : DepGraph) : List Nat → List SetInfo → List SetInfo
  | [], acc => acc
  | x :: rest, acc => chunkInfoRev g rest (absorbChunkInfo (SetInfo.singleton g x) acc)

def chunkLinearizationInfo (g : DepGraph) (lin : List Nat) : List SetInfo :=
  (chunkInfoRev g lin []).reverse

def absorbChunkTxs (curTxs : List Nat) (curFr : FeeFrac) :
    List (List Nat × FeeFrac) → List (List Nat × FeeFrac)
  | [] => [(curTxs, curFr)]
  | (topTxs, topFr) :: rest =>
    if feeRateLt topFr curFr then
      absorbChunkTxs (topTxs ++ curTxs) (FeeFrac.add topFr curFr) rest
    else
      (curTxs, curFr) :: (topTxs, topFr) :: rest

def chunkTxsRev (g : DepGraph) : List Nat → List (List Nat × FeeFrac) → List (List Nat × FeeFrac)
  | [], acc => acc
  | x :: rest, acc => chunkTxsRev g rest (absorbChunkTxs [x] (g.feeRate x) acc)

def chunkTxsList (g : DepGraph) (lin : List Nat) : List (List Nat × FeeFrac) :=
  (chunkTxsRev g lin []).reverse

def firstChunkOf (g : DepGraph) (lin : List Nat) : List Nat × FeeFrac :=
  match chunkTxsList g lin with
  | [] => ([], FeeFrac.empty)
  | p :: _ => p

def postLinearizePass (g : DepGraph) (rev : Bool) (lin : List Nat) : List Nat :=
  Common.ChunkLinearize.postLinearizePass g.toGraphOps rev lin

def postLinearize (g : DepGraph) (lin : List Nat) : List Nat :=
  Common.ChunkLinearize.postLinearize g.toGraphOps lin

def mergeLinearizations (g : DepGraph) (l1 l2 : List Nat) : List Nat :=
  if l1.isEmpty then []
  else
    let (p1, fr1) := firstChunkOf g l1
    let (p2, fr2) := firstChunkOf g l2
    let seg :=
      if feeRateLt fr1 fr2 then
        let p2Mask := listToMask p2
        let l1Sub := l1.filter (fun x => maskHas p2Mask x)
        (firstChunkOf g l1Sub).1
      else
        let p1Mask := listToMask p1
        let l2Sub := l2.filter (fun x => maskHas p1Mask x)
        (firstChunkOf g l2Sub).1
    let seg' := if seg.isEmpty then p1 else seg
    let segMask := listToMask seg'
    let l1' := l1.filter (fun x => !maskHas segMask x)
    let l2' := l2.filter (fun x => !maskHas segMask x)
    if _hlt : l1'.length < l1.length then
      seg' ++ mergeLinearizations g l1' l2'
    else
      l1
termination_by l1.length
decreasing_by exact _hlt

end ClusterLinearize
