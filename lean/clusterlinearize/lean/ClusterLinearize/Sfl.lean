import ClusterLinearize.Graph

open Common

namespace ClusterLinearize

structure RngState where
  s0 : UInt64
  s1 : UInt64
  bitbuf : UInt64
  bitbufSize : Nat
  deriving Repr

def splitMix64Step (seed : UInt64) : UInt64 × UInt64 :=
  let s' := seed + 0x9e3779b97f4a7c15
  let z1 := (s' ^^^ (s' >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  (z2 ^^^ (z2 >>> 31), s')

def initRng (seed : UInt64) : RngState :=
  let (s0, seed1) := splitMix64Step seed
  let (s1, _) := splitMix64Step seed1
  { s0 := s0, s1 := s1, bitbuf := 0, bitbufSize := 0 }

def rotl64 (x k : UInt64) : UInt64 :=
  (x <<< k) ||| (x >>> (64 - k))

def nextRand64 (r : RngState) : UInt64 × RngState :=
  let res := rotl64 (r.s0 + r.s1) 17 + r.s0
  let s1x := r.s1 ^^^ r.s0
  let s0' := rotl64 r.s0 49 ^^^ s1x ^^^ (s1x <<< 21)
  let s1' := rotl64 s1x 28
  (res, { r with s0 := s0', s1 := s1' })

def randBits (r : RngState) (bits : Nat) : UInt64 × RngState :=
  if bits == 0 then (0, r)
  else if bits == 64 then nextRand64 r
  else
    let mask : UInt64 := (1 <<< UInt64.ofNat bits) - 1
    if bits ≤ r.bitbufSize then
      let ret := r.bitbuf &&& mask
      let bb := r.bitbuf >>> UInt64.ofNat bits
      (ret, { r with bitbuf := bb, bitbufSize := r.bitbufSize - bits })
    else
      let (gen, r1) := nextRand64 r
      let ret := ((gen <<< UInt64.ofNat r.bitbufSize) ||| r.bitbuf) &&& mask
      let bb := gen >>> UInt64.ofNat (bits - r.bitbufSize)
      (ret, { r1 with bitbuf := bb, bitbufSize := 64 + r.bitbufSize - bits })

def natBitWidth : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.log2 (n + 1) + 1

def randRangeLoop (r : RngState) (maxval bits : Nat) : Nat → Nat × RngState
  | 0 => (0, r)
  | fuel + 1 =>
    let (v, r') := randBits r bits
    if v.toNat ≤ maxval then (v.toNat, r')
    else randRangeLoop r' maxval bits fuel

def randRange (r : RngState) (bound : Nat) : Nat × RngState :=
  if bound ≤ 1 then (0, r)
  else
    let maxval := bound - 1
    let bits := natBitWidth maxval
    randRangeLoop r maxval bits 1024

def randBool (r : RngState) : Bool × RngState :=
  let (b, r') := randBits r 1
  (b != 0, r')

structure SpanningForestState where
  txParents : Array Nat
  txChildren : Array Nat
  activeChildren : Array Nat
  depTopIdx : Array (Array Nat)
  txChunkIdx : Array Nat
  txIdxs : Nat
  chunkIdxs : Nat
  suboptimalIdxs : Nat
  setInfo : Array SetInfo
  reachableUp : Array Nat
  reachableDown : Array Nat
  suboptimalChunks : List Nat
  nonminimalChunks : List (Nat × Nat × Nat)
  cost : Nat
  optSteps : Nat
  minSteps : Nat
  rngState : RngState
  posRange : Nat
  numTx : Nat
  deriving Repr

def SpanningForestState.getCost (st : SpanningForestState) : Nat :=
  st.cost

def SpanningForestState.init (g : DepGraph) (rngSeed : UInt64) : SpanningForestState := Id.run do
  let txIdxs := g.positions
  let posRange := g.positionRange
  let txList := maskToList txIdxs
  let numTx := txList.length
  let mut txParents := Array.replicate posRange 0
  let mut txChildren := Array.replicate posRange 0
  let activeChildren := Array.replicate posRange 0
  let depTopIdx := Array.replicate posRange (Array.replicate posRange 0)
  let mut txChunkIdx := Array.replicate posRange 0
  let mut setInfo := Array.replicate numTx SetInfo.empty
  let mut numDeps : Nat := 0
  let mut cIdx : Nat := 0
  for txIdx in txList do
    let pars := g.getReducedParents txIdx
    txParents := txParents.set! txIdx pars
    for p in maskToList pars do
      if p < posRange then
        txChildren := txChildren.set! p (maskSet (txChildren.getD p 0) txIdx)
    numDeps := numDeps + maskCount pars
    txChunkIdx := txChunkIdx.set! txIdx cIdx
    setInfo := setInfo.set! cIdx (SetInfo.singleton g txIdx)
    cIdx := cIdx + 1
  let mut reachableUp := Array.replicate numTx 0
  let mut reachableDown := Array.replicate numTx 0
  for i in [0:numTx] do
    let txIdx := maskFirst (setInfo.getD i SetInfo.empty).transactions
    reachableUp := reachableUp.set! i (txParents.getD txIdx 0)
    reachableDown := reachableDown.set! i (txChildren.getD txIdx 0)
  let initCost := 39 * numTx + 48 * numTx + 4 * numDeps
  return {
    txParents := txParents
    txChildren := txChildren
    activeChildren := activeChildren
    depTopIdx := depTopIdx
    txChunkIdx := txChunkIdx
    txIdxs := txIdxs
    chunkIdxs := maskFill numTx
    suboptimalIdxs := 0
    setInfo := setInfo
    reachableUp := reachableUp
    reachableDown := reachableDown
    suboptimalChunks := []
    nonminimalChunks := []
    cost := initCost
    optSteps := 0
    minSteps := 0
    rngState := initRng rngSeed
    posRange := posRange
    numTx := numTx
  }

def SpanningForestState.pickRandomTx (st : SpanningForestState) (txMask : Nat) : Nat × SpanningForestState :=
  let txs := maskToList txMask
  let (pos, rng') := randRange st.rngState txs.length
  (txs.getD pos 0, { st with rngState := rng' })

def SpanningForestState.activate (st : SpanningForestState) (parentIdx childIdx : Nat) :
    SpanningForestState × Nat :=
  let (txChunkIdx, setInfo, reachableUp, reachableDown, depTopIdx, activeChildren, chunkIdxs, addCost, childChunkIdx) := Id.run do
    let parentChunkIdx := st.txChunkIdx.getD parentIdx 0
    let childChunkIdx := st.txChunkIdx.getD childIdx 0
    let topInfo := st.setInfo.getD parentChunkIdx SetInfo.empty
    let bottomInfo := st.setInfo.getD childChunkIdx SetInfo.empty
    let mut txChunkIdx := st.txChunkIdx
    let mut setInfo := st.setInfo
    for txIdx in maskToList topInfo.transactions do
      txChunkIdx := txChunkIdx.set! txIdx childChunkIdx
      let act := st.activeChildren.getD txIdx 0
      let row := st.depTopIdx.getD txIdx #[]
      for depChildIdx in maskToList act do
        let dIdx := row.getD depChildIdx 0
        let dInfo := setInfo.getD dIdx SetInfo.empty
        if maskHas dInfo.transactions parentIdx then
          setInfo := setInfo.set! dIdx (SetInfo.add dInfo bottomInfo)
    for txIdx in maskToList bottomInfo.transactions do
      let act := st.activeChildren.getD txIdx 0
      let row := st.depTopIdx.getD txIdx #[]
      for depChildIdx in maskToList act do
        let dIdx := row.getD depChildIdx 0
        let dInfo := setInfo.getD dIdx SetInfo.empty
        if maskHas dInfo.transactions childIdx then
          setInfo := setInfo.set! dIdx (SetInfo.add dInfo topInfo)
    let mergedBottom := SetInfo.add bottomInfo topInfo
    setInfo := setInfo.set! childChunkIdx mergedBottom
    let upMerged := maskSub ((st.reachableUp.getD childChunkIdx 0) ||| (st.reachableUp.getD parentChunkIdx 0)) mergedBottom.transactions
    let downMerged := maskSub ((st.reachableDown.getD childChunkIdx 0) ||| (st.reachableDown.getD parentChunkIdx 0)) mergedBottom.transactions
    let reachableUp := st.reachableUp.set! childChunkIdx upMerged
    let reachableDown := st.reachableDown.set! childChunkIdx downMerged
    let parentRow := (st.depTopIdx.getD parentIdx #[]).set! childIdx parentChunkIdx
    let depTopIdx := st.depTopIdx.set! parentIdx parentRow
    let activeChildren := st.activeChildren.set! parentIdx (maskSet (st.activeChildren.getD parentIdx 0) childIdx)
    let chunkIdxs := maskReset st.chunkIdxs parentChunkIdx
    let mergedCnt := maskCount mergedBottom.transactions
    let addCost := 10 * (mergedCnt - 1) + 1
    return (txChunkIdx, setInfo, reachableUp, reachableDown, depTopIdx, activeChildren, chunkIdxs, addCost, childChunkIdx)
  ({ st with
    txChunkIdx := txChunkIdx
    setInfo := setInfo
    reachableUp := reachableUp
    reachableDown := reachableDown
    depTopIdx := depTopIdx
    activeChildren := activeChildren
    chunkIdxs := chunkIdxs
    cost := st.cost + addCost
  }, childChunkIdx)

def SpanningForestState.deactivate (st : SpanningForestState) (parentIdx childIdx : Nat) :
    SpanningForestState × Nat × Nat :=
  let (activeChildren, chunkIdxs, setInfo, txChunkIdx, reachableUp, reachableDown, addCost, parentChunkIdx, childChunkIdx) := Id.run do
    let parentChunkIdx := (st.depTopIdx.getD parentIdx #[]).getD childIdx 0
    let childChunkIdx := st.txChunkIdx.getD parentIdx 0
    let topInfo := st.setInfo.getD parentChunkIdx SetInfo.empty
    let oldBottom := st.setInfo.getD childChunkIdx SetInfo.empty
    let ntx := maskCount oldBottom.transactions
    let activeChildren := st.activeChildren.set! parentIdx (maskReset (st.activeChildren.getD parentIdx 0) childIdx)
    let chunkIdxs := maskSet st.chunkIdxs parentChunkIdx
    let bottomInfo := SetInfo.sub oldBottom topInfo
    let mut setInfo := st.setInfo.set! childChunkIdx bottomInfo
    let mut txChunkIdx := st.txChunkIdx
    let mut topParents : Nat := 0
    let mut topChildren : Nat := 0
    for txIdx in maskToList topInfo.transactions do
      txChunkIdx := txChunkIdx.set! txIdx parentChunkIdx
      topParents := topParents ||| st.txParents.getD txIdx 0
      topChildren := topChildren ||| st.txChildren.getD txIdx 0
      let act := activeChildren.getD txIdx 0
      let row := st.depTopIdx.getD txIdx #[]
      for depChildIdx in maskToList act do
        let dIdx := row.getD depChildIdx 0
        let dInfo := setInfo.getD dIdx SetInfo.empty
        if maskHas dInfo.transactions parentIdx then
          setInfo := setInfo.set! dIdx (SetInfo.sub dInfo bottomInfo)
    let mut bottomParents : Nat := 0
    let mut bottomChildren : Nat := 0
    for txIdx in maskToList bottomInfo.transactions do
      bottomParents := bottomParents ||| st.txParents.getD txIdx 0
      bottomChildren := bottomChildren ||| st.txChildren.getD txIdx 0
      let act := activeChildren.getD txIdx 0
      let row := st.depTopIdx.getD txIdx #[]
      for depChildIdx in maskToList act do
        let dIdx := row.getD depChildIdx 0
        let dInfo := setInfo.getD dIdx SetInfo.empty
        if maskHas dInfo.transactions childIdx then
          setInfo := setInfo.set! dIdx (SetInfo.sub dInfo topInfo)
    let mut reachableUp := st.reachableUp
    let mut reachableDown := st.reachableDown
    reachableUp := reachableUp.set! parentChunkIdx (maskSub topParents topInfo.transactions)
    reachableDown := reachableDown.set! parentChunkIdx (maskSub topChildren topInfo.transactions)
    reachableUp := reachableUp.set! childChunkIdx (maskSub bottomParents bottomInfo.transactions)
    reachableDown := reachableDown.set! childChunkIdx (maskSub bottomChildren bottomInfo.transactions)
    let addCost := 11 * (ntx - 1) + 8
    return (activeChildren, chunkIdxs, setInfo, txChunkIdx, reachableUp, reachableDown, addCost, parentChunkIdx, childChunkIdx)
  ({ st with
    activeChildren := activeChildren
    chunkIdxs := chunkIdxs
    setInfo := setInfo
    txChunkIdx := txChunkIdx
    reachableUp := reachableUp
    reachableDown := reachableDown
    cost := st.cost + addCost
  }, parentChunkIdx, childChunkIdx)

def SpanningForestState.mergeChunks (st : SpanningForestState) (topIdx bottomIdx : Nat) :
    SpanningForestState × Nat :=
  let (rng', addCost, found, chosenPar, chosenChl) := Id.run do
    let topTx := (st.setInfo.getD topIdx SetInfo.empty).transactions
    let botTx := (st.setInfo.getD bottomIdx SetInfo.empty).transactions
    let topList := maskToList topTx
    let mut numDeps : Nat := 0
    let mut pairs : Array (Nat × Nat) := #[]
    for txIdx in topList do
      let inter := (st.txChildren.getD txIdx 0) &&& botTx
      let cnt := maskCount inter
      numDeps := numDeps + cnt
      pairs := pairs.push (txIdx, cnt)
    let midCost := 2 * topList.length
    let (pick0, rng') := randRange st.rngState numDeps
    let mut pick := pick0
    let mut steps : Nat := 0
    let mut chosenPar : Nat := 0
    let mut chosenChl : Nat := 0
    let mut found : Bool := false
    for (txIdx, cnt) in pairs do
      if !found then
        steps := steps + 1
        if pick < cnt then
          let inter := maskToList ((st.txChildren.getD txIdx 0) &&& botTx)
          chosenPar := txIdx
          chosenChl := inter.getD pick 0
          found := true
        else
          pick := pick - cnt
    return (rng', midCost + 3 * steps + 5, found, chosenPar, chosenChl)
  let st1 := { st with rngState := rng', cost := st.cost + addCost }
  if found then
    st1.activate chosenPar chosenChl
  else
    (st1, bottomIdx)

def SpanningForestState.mergeChunksDirected (st : SpanningForestState) (downward : Bool)
    (chunkIdx mergeChunkIdx : Nat) : SpanningForestState × Nat :=
  if downward then st.mergeChunks chunkIdx mergeChunkIdx
  else st.mergeChunks mergeChunkIdx chunkIdx

def SpanningForestState.pickMergeCandidate (st : SpanningForestState) (downward : Bool)
    (chunkIdx : Nat) : SpanningForestState × Option Nat :=
  let (rng, steps, bestIdx) := Id.run do
    let chunkInfo := st.setInfo.getD chunkIdx SetInfo.empty
    let mut bestFr := chunkInfo.feerate
    let mut bestIdx : Option Nat := none
    let mut bestTie : UInt64 := 0
    let mut todo := if downward then st.reachableDown.getD chunkIdx 0 else st.reachableUp.getD chunkIdx 0
    let mut rng := st.rngState
    let mut steps : Nat := 0
    for _ in [0:st.numTx + 1] do
      if todo != 0 then
        steps := steps + 1
        let reachedIdx := st.txChunkIdx.getD (maskFirst todo) 0
        let reachedInfo := st.setInfo.getD reachedIdx SetInfo.empty
        let nextTodo := maskSub todo reachedInfo.transactions
        if nextTodo == todo then
          todo := 0
        else
          todo := nextTodo
        let cmp := if downward then feeRateCompare bestFr reachedInfo.feerate
                   else feeRateCompare reachedInfo.feerate bestFr
        if cmp != .gt then
          let (tie, rng') := nextRand64 rng
          rng := rng'
          if cmp == .lt || tie ≥ bestTie then
            bestFr := reachedInfo.feerate
            bestIdx := some reachedIdx
            bestTie := tie
    return (rng, steps, bestIdx)
  ({ st with rngState := rng, cost := st.cost + 8 * steps }, bestIdx)

def SpanningForestState.mergeStep (st : SpanningForestState) (downward : Bool)
    (chunkIdx : Nat) : SpanningForestState × Option Nat :=
  let (st1, cand) := st.pickMergeCandidate downward chunkIdx
  match cand with
  | none => (st1, none)
  | some mIdx =>
    let (st2, merged) := st1.mergeChunksDirected downward chunkIdx mIdx
    (st2, some merged)

def SpanningForestState.mergeSequenceAux (st : SpanningForestState) (downward : Bool)
    (chunkIdx : Nat) : Nat → SpanningForestState × Nat
  | 0 => (st, chunkIdx)
  | fuel + 1 =>
    let (st1, res) := st.mergeStep downward chunkIdx
    match res with
    | none => (st1, chunkIdx)
    | some merged => st1.mergeSequenceAux downward merged fuel

def SpanningForestState.enqueueSuboptimal (st : SpanningForestState) (chunkIdx : Nat) :
    SpanningForestState :=
  if !maskHas st.suboptimalIdxs chunkIdx then
    { st with
      suboptimalIdxs := maskSet st.suboptimalIdxs chunkIdx
      suboptimalChunks := st.suboptimalChunks ++ [chunkIdx] }
  else
    st

def SpanningForestState.mergeSequence (st : SpanningForestState) (downward : Bool)
    (chunkIdx : Nat) : SpanningForestState :=
  let (st1, finalIdx) := st.mergeSequenceAux downward chunkIdx st.numTx
  st1.enqueueSuboptimal finalIdx

def SpanningForestState.improve (st : SpanningForestState) (parentIdx childIdx : Nat) :
    SpanningForestState :=
  let (st1, parChunkIdx, chlChunkIdx) := st.deactivate parentIdx childIdx
  let parReach := st1.reachableUp.getD parChunkIdx 0
  let chlTxs := (st1.setInfo.getD chlChunkIdx SetInfo.empty).transactions
  if maskOverlaps parReach chlTxs then
    let (st2, mergedIdx) := st1.mergeChunks chlChunkIdx parChunkIdx
    st2.enqueueSuboptimal mergedIdx
  else
    let st2 := st1.mergeSequence false parChunkIdx
    st2.mergeSequence true chlChunkIdx

def SpanningForestState.pickChunkToOptimizeLoop (st : SpanningForestState) :
    List Nat → Nat → Nat → SpanningForestState × Option Nat
  | [], subIdxs, steps =>
    ({ st with
       suboptimalIdxs := subIdxs
       suboptimalChunks := []
       cost := st.cost + steps + 4 }, none)
  | cIdx :: rest, subIdxs, steps =>
    let subIdxs' := maskReset subIdxs cIdx
    let steps' := steps + 1
    if maskHas st.chunkIdxs cIdx then
      ({ st with
         suboptimalIdxs := subIdxs'
         suboptimalChunks := rest
         cost := st.cost + steps' + 4 }, some cIdx)
    else
      st.pickChunkToOptimizeLoop rest subIdxs' steps'

def SpanningForestState.pickChunkToOptimize (st : SpanningForestState) :
    SpanningForestState × Option Nat :=
  st.pickChunkToOptimizeLoop st.suboptimalChunks st.suboptimalIdxs 0

def SpanningForestState.pickDependencyToSplit (st : SpanningForestState) (chunkIdx : Nat) :
    SpanningForestState × Option (Nat × Nat) :=
  let (rng, txLen, cand) := Id.run do
    let chunkInfo := st.setInfo.getD chunkIdx SetInfo.empty
    let txList := maskToList chunkInfo.transactions
    let mut cand : Option (Nat × Nat) := none
    let mut candTie : UInt64 := 0
    let mut rng := st.rngState
    for txIdx in txList do
      let act := st.activeChildren.getD txIdx 0
      let row := st.depTopIdx.getD txIdx #[]
      for childIdx in maskToList act do
        let dIdx := row.getD childIdx 0
        let depTopInfo := st.setInfo.getD dIdx SetInfo.empty
        if feeRateLt chunkInfo.feerate depTopInfo.feerate then
          let (tie, rng') := nextRand64 rng
          rng := rng'
          if cand.isNone || tie ≥ candTie then
            cand := some (txIdx, childIdx)
            candTie := tie
    return (rng, txList.length, cand)
  ({ st with rngState := rng, cost := st.cost + 8 * txLen + 9 }, cand)

def shuffleList [Inhabited α] (xs : List α) (rng : RngState) : List α × RngState := Id.run do
  let mut arr : Array α := #[]
  let mut r := rng
  for x in xs do
    arr := arr.push x
    let (j, r') := randRange r arr.size
    r := r'
    let last := arr.size - 1
    if j < last then
      let tmp := arr[last]!
      arr := arr.set! last arr[j]!
      arr := arr.set! j tmp
  return (arr.toList, r)

def SpanningForestState.loadLinearization (st : SpanningForestState) (oldLin : List Nat) :
    SpanningForestState :=
  oldLin.foldl (fun cur txIdx =>
    if maskHas cur.txIdxs txIdx then
      let cIdx := cur.txChunkIdx.getD txIdx 0
      (cur.mergeSequenceAux false cIdx cur.numTx).1
    else cur) st

def SpanningForestState.makeTopological (st : SpanningForestState) : SpanningForestState := Id.run do
  let (initDirBool, rng0) := randBool st.rngState
  let initDir : Nat := if initDirBool then 1 else 0
  let chunkList := maskToList st.chunkIdxs
  let (queue0, rng1) := shuffleList chunkList rng0
  let mut cur := { st with
    rngState := rng1
    suboptimalIdxs := st.chunkIdxs
    suboptimalChunks := queue0 }
  let numChunks := chunkList.length
  let mut mergedChunks : Nat := 0
  let mut steps : Nat := 0
  let maxIter := 4 * cur.numTx * cur.numTx + 2 * cur.numTx + 2
  for _ in [0:maxIter] do
    match cur.suboptimalChunks with
    | [] => pure ()
    | cIdx :: rest =>
      steps := steps + 1
      cur := { cur with
        suboptimalChunks := rest
        suboptimalIdxs := maskReset cur.suboptimalIdxs cIdx }
      if maskHas cur.chunkIdxs cIdx then
        let direction : Nat := if maskHas mergedChunks cIdx then 3 else initDir + 1
        let (flipBool, rng2) := randBool cur.rngState
        cur := { cur with rngState := rng2 }
        let tryUpFirst := flipBool
        let mut didMerge := false
        for pass in [0:2] do
          if !didMerge then
            let doUp := (pass == 0 && tryUpFirst) || (pass == 1 && !tryUpFirst)
            if doUp then
              if (direction &&& 1) != 0 then
                let (cur1, resUp) := cur.mergeStep false cIdx
                cur := cur1
                match resUp with
                | some merged =>
                  cur := cur.enqueueSuboptimal merged
                  mergedChunks := maskSet mergedChunks merged
                  didMerge := true
                | none => pure ()
            else
              if (direction &&& 2) != 0 then
                let (cur1, resDown) := cur.mergeStep true cIdx
                cur := cur1
                match resDown with
                | some merged =>
                  cur := cur.enqueueSuboptimal merged
                  mergedChunks := maskSet mergedChunks merged
                  didMerge := true
                | none => pure ()
  return { cur with
    suboptimalChunks := []
    suboptimalIdxs := 0
    cost := cur.cost + 20 * numChunks + 28 * steps }

def SpanningForestState.startOptimizing (st : SpanningForestState) : SpanningForestState :=
  let chunks := maskToList st.chunkIdxs
  let (q, rng') := shuffleList chunks st.rngState
  { st with
    rngState := rng'
    suboptimalIdxs := st.chunkIdxs
    suboptimalChunks := q
    cost := st.cost + 13 * q.length }

def SpanningForestState.optimizeStep (st : SpanningForestState) : SpanningForestState × Bool :=
  let (st1, cOpt) := st.pickChunkToOptimize
  let st1' := { st1 with optSteps := st1.optSteps + 1 }
  match cOpt with
  | none => (st1', false)
  | some cIdx =>
    let (st2, depOpt) := st1'.pickDependencyToSplit cIdx
    match depOpt with
    | none => (st2, !st2.suboptimalChunks.isEmpty)
    | some (parIdx, chlIdx) =>
      let st3 := st2.improve parIdx chlIdx
      (st3, true)

def SpanningForestState.startMinimizing (st : SpanningForestState) : SpanningForestState :=
  let chunks := maskToList st.chunkIdxs
  let (arr, rng') := Id.run do
    let mut arr : Array (Nat × Nat × Nat) := #[]
    let mut rng := st.rngState
    for cIdx in chunks do
      let txs := maskToList (st.setInfo.getD cIdx SetInfo.empty).transactions
      let (pos, rng1) := randRange rng txs.length
      let piv := txs.getD pos 0
      let (dirB, rng2) := randBool rng1
      arr := arr.push (cIdx, piv, if dirB then 1 else 0)
      let (j, rng3) := randRange rng2 arr.size
      rng := rng3
      let last := arr.size - 1
      if j < last then
        let tmp := arr[last]!
        arr := arr.set! last arr[j]!
        arr := arr.set! j tmp
    return (arr, rng)
  let q := arr.toList
  { st with
    rngState := rng'
    nonminimalChunks := q
    cost := st.cost + 18 * q.length }

def SpanningForestState.minimizeScan (st : SpanningForestState) (chunkIdx pivotIdx : Nat)
    (movePivotDown : Bool) : RngState × Nat × Bool × UInt64 × Option (Nat × Nat) := Id.run do
  let chunkInfo := st.setInfo.getD chunkIdx SetInfo.empty
  let txList := maskToList chunkInfo.transactions
  let mut cand : Option (Nat × Nat) := none
  let mut candTie : UInt64 := 0
  let mut haveAny : Bool := false
  let mut rng := st.rngState
  for txIdx in txList do
    let act := st.activeChildren.getD txIdx 0
    let row := st.depTopIdx.getD txIdx #[]
    for childIdx in maskToList act do
      let dIdx := row.getD childIdx 0
      let depTopInfo := st.setInfo.getD dIdx SetInfo.empty
      if !feeRateLt depTopInfo.feerate chunkInfo.feerate then
        haveAny := true
        if movePivotDown != maskHas depTopInfo.transactions pivotIdx then
          let (rawTie, rng') := nextRand64 rng
          rng := rng'
          let tie := rawTie ||| 1
          if tie > candTie then
            candTie := tie
            cand := some (txIdx, childIdx)
  return (rng, txList.length, haveAny, candTie, cand)

def SpanningForestState.minimizeApply (stMid : SpanningForestState)
    (chunkIdx pivotIdx flags : Nat) (rest : List (Nat × Nat × Nat))
    (haveAny : Bool) (candTie : UInt64) (cand : Option (Nat × Nat)) : SpanningForestState × Bool :=
  let movePivotDown := (flags &&& 1) != 0
  let secondStage := (flags &&& 2) != 0
  if !haveAny then
    (stMid, true)
  else if candTie == 0 then
    let flags' := flags ^^^ 3
    let q' := if secondStage then rest else rest ++ [(chunkIdx, pivotIdx, flags')]
    ({ stMid with nonminimalChunks := q' }, true)
  else
    match cand with
    | none => (stMid, true)
    | some (parIdx, chlIdx) =>
      let (st1, parChunkIdx, chlChunkIdx) := stMid.deactivate parIdx chlIdx
      let parReach := st1.reachableUp.getD parChunkIdx 0
      let chlTxs := (st1.setInfo.getD chlChunkIdx SetInfo.empty).transactions
      if maskOverlaps parReach chlTxs then
        let (st2, mergedIdx) := st1.mergeChunks chlChunkIdx parChunkIdx
        ({ st2 with
          nonminimalChunks := st2.nonminimalChunks ++ [(mergedIdx, pivotIdx, flags)]
          cost := st2.cost + 7 }, true)
      else
        let (e1, e2, rng2) :=
          if movePivotDown then
            let (pPiv, stA) := st1.pickRandomTx (st1.setInfo.getD parChunkIdx SetInfo.empty).transactions
            let (b1, rngA) := randBool stA.rngState
            ((parChunkIdx, pPiv, if b1 then 1 else 0), (chlChunkIdx, pivotIdx, flags), rngA)
          else
            let (cPiv, stA) := st1.pickRandomTx (st1.setInfo.getD chlChunkIdx SetInfo.empty).transactions
            let (b1, rngA) := randBool stA.rngState
            ((parChunkIdx, pivotIdx, flags), (chlChunkIdx, cPiv, if b1 then 1 else 0), rngA)
        let (swapB, rngB) := randBool rng2
        let pair := if swapB then [e2, e1] else [e1, e2]
        ({ st1 with
          rngState := rngB
          nonminimalChunks := st1.nonminimalChunks ++ pair
          cost := st1.cost + 24 }, true)

def SpanningForestState.minimizeStep (st : SpanningForestState) : SpanningForestState × Bool :=
  match st.nonminimalChunks with
  | [] => (st, false)
  | (chunkIdx, pivotIdx, flags) :: rest =>
    let movePivotDown := (flags &&& 1) != 0
    let (rng, txLen, haveAny, candTie, cand) := st.minimizeScan chunkIdx pivotIdx movePivotDown
    let stMid := { st with
      nonminimalChunks := rest
      rngState := rng
      minSteps := st.minSteps + 1
      cost := st.cost + 11 * txLen + 11 }
    stMid.minimizeApply chunkIdx pivotIdx flags rest haveAny candTie cand

theorem pickChunkToOptimizeLoop_cost_ge (st : SpanningForestState)
    (q : List Nat) (sub : Nat) (steps : Nat) :
    st.cost + steps + 4 ≤ (st.pickChunkToOptimizeLoop q sub steps).1.cost := by
  induction q generalizing sub steps with
  | nil => simp [SpanningForestState.pickChunkToOptimizeLoop]
  | cons c rest ih =>
    simp only [SpanningForestState.pickChunkToOptimizeLoop]
    split
    · dsimp; omega
    · have h := ih (maskReset sub c) (steps + 1); omega

theorem pickChunkToOptimize_cost_ge (st : SpanningForestState) :
    st.cost + 4 ≤ (st.pickChunkToOptimize).1.cost := by
  have h := pickChunkToOptimizeLoop_cost_ge st st.suboptimalChunks st.suboptimalIdxs 0
  simpa [SpanningForestState.pickChunkToOptimize] using h

theorem pickDependencyToSplit_cost_ge (st : SpanningForestState) (cIdx : Nat) :
    st.cost ≤ (st.pickDependencyToSplit cIdx).1.cost := by
  unfold SpanningForestState.pickDependencyToSplit
  dsimp only
  omega

theorem activate_cost_ge (st : SpanningForestState) (p c : Nat) :
    st.cost ≤ (st.activate p c).1.cost := by
  unfold SpanningForestState.activate
  dsimp only
  omega

theorem deactivate_cost_ge (st : SpanningForestState) (p c : Nat) :
    st.cost ≤ (st.deactivate p c).1.cost := by
  unfold SpanningForestState.deactivate
  dsimp only
  omega

theorem mergeChunks_cost_ge (st : SpanningForestState) (t b : Nat) :
    st.cost ≤ (st.mergeChunks t b).1.cost := by
  unfold SpanningForestState.mergeChunks
  dsimp only
  split
  · refine Nat.le_trans ?_ (activate_cost_ge _ _ _)
    dsimp only; omega
  · dsimp only; omega

theorem mergeChunksDirected_cost_ge (st : SpanningForestState) (d : Bool) (c m : Nat) :
    st.cost ≤ (st.mergeChunksDirected d c m).1.cost := by
  unfold SpanningForestState.mergeChunksDirected
  split <;> exact mergeChunks_cost_ge _ _ _

theorem pickMergeCandidate_cost_ge (st : SpanningForestState) (d : Bool) (c : Nat) :
    st.cost ≤ (st.pickMergeCandidate d c).1.cost := by
  unfold SpanningForestState.pickMergeCandidate
  dsimp only
  omega

theorem mergeStep_cost_ge (st : SpanningForestState) (d : Bool) (c : Nat) :
    st.cost ≤ (st.mergeStep d c).1.cost := by
  unfold SpanningForestState.mergeStep
  have h1 := pickMergeCandidate_cost_ge st d c
  rcases h : st.pickMergeCandidate d c with ⟨st1, cand⟩
  rw [h] at h1
  dsimp only at h1 ⊢
  cases cand with
  | none => exact h1
  | some m =>
    exact Nat.le_trans h1 (mergeChunksDirected_cost_ge st1 d c m)

theorem mergeSequenceAux_cost_ge (st : SpanningForestState) (d : Bool) (c fuel : Nat) :
    st.cost ≤ (st.mergeSequenceAux d c fuel).1.cost := by
  induction fuel generalizing st c with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [SpanningForestState.mergeSequenceAux]
    have h1 := mergeStep_cost_ge st d c
    rcases h : st.mergeStep d c with ⟨st1, res⟩
    rw [h] at h1
    dsimp only at h1 ⊢
    cases res with
    | none => exact h1
    | some m => exact Nat.le_trans h1 (ih st1 m)

theorem enqueueSuboptimal_cost (st : SpanningForestState) (c : Nat) :
    (st.enqueueSuboptimal c).cost = st.cost := by
  unfold SpanningForestState.enqueueSuboptimal
  split <;> rfl

theorem mergeSequence_cost_ge (st : SpanningForestState) (d : Bool) (c : Nat) :
    st.cost ≤ (st.mergeSequence d c).cost := by
  unfold SpanningForestState.mergeSequence
  rw [enqueueSuboptimal_cost]
  exact mergeSequenceAux_cost_ge st d c st.numTx

theorem improve_cost_ge (st : SpanningForestState) (p c : Nat) :
    st.cost ≤ (st.improve p c).cost := by
  unfold SpanningForestState.improve
  have h1 := deactivate_cost_ge st p c
  rcases h : st.deactivate p c with ⟨st1, pc, cc⟩
  rw [h] at h1
  dsimp only at h1 ⊢
  split
  · rw [enqueueSuboptimal_cost]
    exact Nat.le_trans h1 (mergeChunks_cost_ge st1 cc pc)
  · exact Nat.le_trans h1 (Nat.le_trans (mergeSequence_cost_ge st1 false pc) (mergeSequence_cost_ge _ true cc))

theorem optimizeStep_cost_gt (st : SpanningForestState) :
    st.cost + 4 ≤ (st.optimizeStep).1.cost := by
  unfold SpanningForestState.optimizeStep
  have h1 := pickChunkToOptimize_cost_ge st
  rcases h : st.pickChunkToOptimize with ⟨st1, cOpt⟩
  rw [h] at h1
  dsimp only at h1 ⊢
  cases cOpt with
  | none => exact h1
  | some cIdx =>
    dsimp only
    let st1' : SpanningForestState := { st1 with optSteps := st1.optSteps + 1 }
    have h2 := pickDependencyToSplit_cost_ge st1' cIdx
    rcases h3 : st1'.pickDependencyToSplit cIdx with ⟨st2, depOpt⟩
    rw [h3] at h2
    dsimp only [st1'] at h2 ⊢
    cases depOpt with
    | none => exact Nat.le_trans h1 h2
    | some pc => exact Nat.le_trans h1 (Nat.le_trans h2 (improve_cost_ge st2 pc.1 pc.2))

theorem minimizeApply_cost_ge (stMid : SpanningForestState)
    (chunkIdx pivotIdx flags : Nat) (rest : List (Nat × Nat × Nat))
    (haveAny : Bool) (candTie : UInt64) (cand : Option (Nat × Nat)) :
    stMid.cost ≤ (stMid.minimizeApply chunkIdx pivotIdx flags rest haveAny candTie cand).1.cost := by
  unfold SpanningForestState.minimizeApply
  cases haveAny
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases h2 : (candTie == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases cand with
      | none => exact Nat.le_refl _
      | some pc =>
        rcases pc with ⟨parIdx, chlIdx⟩
        dsimp only
        have hd := deactivate_cost_ge stMid parIdx chlIdx
        generalize hde : stMid.deactivate parIdx chlIdx = de
        rw [hde] at hd
        rcases de with ⟨st1, parChunkIdx, chlChunkIdx⟩
        dsimp only at hd ⊢
        cases maskOverlaps (st1.reachableUp.getD parChunkIdx 0)
            (st1.setInfo.getD chlChunkIdx SetInfo.empty).transactions
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]
          have hm := mergeChunks_cost_ge st1 chlChunkIdx parChunkIdx
          omega
    · simp only [↓reduceIte]; exact Nat.le_refl _

theorem minimizeApply_snd_true (stMid : SpanningForestState)
    (chunkIdx pivotIdx flags : Nat) (rest : List (Nat × Nat × Nat))
    (haveAny : Bool) (candTie : UInt64) (cand : Option (Nat × Nat)) :
    (stMid.minimizeApply chunkIdx pivotIdx flags rest haveAny candTie cand).2 = true := by
  unfold SpanningForestState.minimizeApply
  cases haveAny
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases (candTie == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases cand with
      | none => rfl
      | some pc =>
        rcases pc with ⟨parIdx, chlIdx⟩
        dsimp only
        generalize stMid.deactivate parIdx chlIdx = de
        rcases de with ⟨st1, parChunkIdx, chlChunkIdx⟩
        dsimp only
        cases maskOverlaps (st1.reachableUp.getD parChunkIdx 0)
            (st1.setInfo.getD chlChunkIdx SetInfo.empty).transactions <;> simp
    · simp

theorem minimizeStep_cost_gt (st : SpanningForestState)
    (h : (st.minimizeStep).2 = true) :
    st.cost + 11 ≤ (st.minimizeStep).1.cost := by
  unfold SpanningForestState.minimizeStep at h ⊢
  cases hq : st.nonminimalChunks with
  | nil =>
    rw [hq] at h
    contradiction
  | cons entry rest =>
    rcases entry with ⟨chunkIdx, pivotIdx, flags⟩
    dsimp only
    refine Nat.le_trans ?_ (minimizeApply_cost_ge _ _ _ _ _ _ _ _)
    dsimp only
    omega

def SpanningForestState.optimizeLoop (st : SpanningForestState) (maxCost : Nat) :
    SpanningForestState × Bool :=
  if _h : st.cost < maxCost then
    let res := st.optimizeStep
    if res.2 then
      res.1.optimizeLoop maxCost
    else
      (res.1, true)
  else
    (st, false)
termination_by maxCost - st.cost
decreasing_by
  have hc := optimizeStep_cost_gt st
  omega

def SpanningForestState.optimize (st : SpanningForestState) (maxCost : Nat) :
    SpanningForestState × Bool :=
  if st.cost < maxCost then
    let st1 := st.startOptimizing
    let res := st1.optimizeStep
    if !res.2 then (res.1, true)
    else res.1.optimizeLoop maxCost
  else
    (st, false)

def SpanningForestState.minimizeLoop (st : SpanningForestState) (maxCost : Nat) :
    SpanningForestState × Bool :=
  if _h : st.cost < maxCost then
    let res := st.minimizeStep
    if _h2 : res.2 = true then
      res.1.minimizeLoop maxCost
    else
      (res.1, true)
  else
    (st, false)
termination_by maxCost - st.cost
decreasing_by
  have hc := minimizeStep_cost_gt st _h2
  omega

def SpanningForestState.minimize (st : SpanningForestState) (maxCost : Nat) :
    SpanningForestState × Bool :=
  if st.cost < maxCost then
    let st1 := st.startMinimizing
    let res := st1.minimizeStep
    if !res.2 then (res.1, true)
    else res.1.minimizeLoop maxCost
  else
    (st, false)

def SpanningForestState.getDiagram (st : SpanningForestState) : List FeeFrac :=
  let frs := (maskToList st.chunkIdxs).map (fun c => (st.setInfo.getD c SetInfo.empty).feerate)
  frs.mergeSort (fun a b => byRatioNegSizeCompare a b != .lt)

def SpanningForestState.isOptimal (st : SpanningForestState) : Bool := Id.run do
  for cIdx in maskToList st.chunkIdxs do
    let cInfo := st.setInfo.getD cIdx SetInfo.empty
    let up := st.reachableUp.getD cIdx 0
    for pTx in maskToList up do
      let pChunk := st.txChunkIdx.getD pTx 0
      let pInfo := st.setInfo.getD pChunk SetInfo.empty
      if feeRateLt pInfo.feerate cInfo.feerate then
        return false
    for txIdx in maskToList cInfo.transactions do
      let act := st.activeChildren.getD txIdx 0
      let row := st.depTopIdx.getD txIdx #[]
      for childIdx in maskToList act do
        let dIdx := row.getD childIdx 0
        let dInfo := st.setInfo.getD dIdx SetInfo.empty
        if feeRateLt cInfo.feerate dInfo.feerate then
          return false
  return true

def isReadyTx (g : DepGraph) (emittedMask tx : Nat) : Bool :=
  maskIsSubset (g.ancestors tx) (maskSet emittedMask tx)

def indexTxOrder (a b : Nat) : Ordering :=
  compare a b

def txBetter (g : DepGraph) (ord : Nat → Nat → Ordering) (a b : Nat) : Bool :=
  let fa := g.feeRate a
  let fb := g.feeRate b
  match feeRateCompare fa fb with
  | .gt => true
  | .lt => false
  | .eq =>
    if fa.size != fb.size then fa.size < fb.size
    else ord a b == .lt

def chunkMaxTx (ord : Nat → Nat → Ordering) (mask : Nat) : Nat :=
  match maskToList mask with
  | [] => 0
  | x :: xs => xs.foldl (fun m y => if ord y m == .gt then y else m) x

def chunkBetter (st : SpanningForestState) (ord : Nat → Nat → Ordering) (a b : Nat) : Bool :=
  let ia := st.setInfo.getD a SetInfo.empty
  let ib := st.setInfo.getD b SetInfo.empty
  match feeRateCompare ia.feerate ib.feerate with
  | .gt => true
  | .lt => false
  | .eq =>
    if ia.feerate.size != ib.feerate.size then ia.feerate.size < ib.feerate.size
    else ord (chunkMaxTx ord ia.transactions) (chunkMaxTx ord ib.transactions) == .lt

def pickBestBy (better : Nat → Nat → Bool) : List Nat → Option Nat
  | [] => none
  | x :: xs =>
    some (xs.foldl (fun best y => if better y best then y else best) x)

def chunkExternalReady (g : DepGraph) (st : SpanningForestState) (emittedMask cIdx : Nat) : Bool :=
  let cMask := (st.setInfo.getD cIdx SetInfo.empty).transactions
  (maskToList cMask).all (fun tx => maskIsSubset (maskSub (g.ancestors tx) cMask) emittedMask)

def pickNextTx (g : DepGraph) (ord : Nat → Nat → Ordering) (st : SpanningForestState) (rem : List Nat) (emittedMask : Nat)
    (curChunk : Option Nat) : Option (Nat × Option Nat) :=
  let readyAll := rem.filter (fun tx => isReadyTx g emittedMask tx)
  match curChunk with
  | some c =>
    let inChunk := readyAll.filter (fun tx => st.txChunkIdx.getD tx st.numTx == c)
    match pickBestBy (txBetter g ord) inChunk with
    | some tx =>
      let stillInChunk := (rem.erase tx).any (fun y => st.txChunkIdx.getD y st.numTx == c)
      some (tx, if stillInChunk then some c else none)
    | none =>
      match pickBestBy (txBetter g ord) readyAll with
      | some tx => some (tx, none)
      | none => none
  | none =>
    let readyChunks := (maskToList st.chunkIdxs).filter (fun c =>
      chunkExternalReady g st emittedMask c &&
      readyAll.any (fun tx => st.txChunkIdx.getD tx st.numTx == c))
    match pickBestBy (chunkBetter st ord) readyChunks with
    | some c =>
      let inChunk := readyAll.filter (fun tx => st.txChunkIdx.getD tx st.numTx == c)
      match pickBestBy (txBetter g ord) inChunk with
      | some tx =>
        let stillInChunk := (rem.erase tx).any (fun y => st.txChunkIdx.getD y st.numTx == c)
        some (tx, if stillInChunk then some c else none)
      | none =>
        match pickBestBy (txBetter g ord) readyAll with
        | some tx => some (tx, none)
        | none => none
    | none =>
      match pickBestBy (txBetter g ord) readyAll with
      | some tx => some (tx, none)
      | none => none

def getLinearizationLoop (g : DepGraph) (ord : Nat → Nat → Ordering) (st : SpanningForestState) (rem : List Nat)
    (emittedMask : Nat) (curChunk : Option Nat) (accRev : List Nat) : List Nat :=
  if rem.isEmpty then accRev.reverse
  else
    match pickNextTx g ord st rem emittedMask curChunk with
    | none => accRev.reverse ++ rem
    | some (tx, nextChunk) =>
      let rem' := rem.erase tx
      if _h : rem'.length < rem.length then
        getLinearizationLoop g ord st rem' (maskSet emittedMask tx) nextChunk (tx :: accRev)
      else
        accRev.reverse ++ rem
termination_by rem.length
decreasing_by exact _h

def SpanningForestState.getLinearization (g : DepGraph) (ord : Nat → Nat → Ordering) (st : SpanningForestState) : List Nat :=
  getLinearizationLoop g ord st g.positionsList 0 none []

def linearize (g : DepGraph) (maxCost : Nat) (rngSeed : UInt64)
    (ord : Nat → Nat → Ordering := indexTxOrder)
    (oldLin : List Nat := []) (isTopo : Bool := true) : List Nat × Bool × Nat :=
  let st0 := SpanningForestState.init g rngSeed
  let st1 :=
    if !oldLin.isEmpty then
      let stL := st0.loadLinearization oldLin
      if !isTopo then stL.makeTopological else stL
    else
      st0.makeTopological
  let (st2, _) := st1.optimize maxCost
  let (st3, optimal) := st2.minimize maxCost
  (st3.getLinearization g ord, optimal, st3.getCost)

end ClusterLinearize
