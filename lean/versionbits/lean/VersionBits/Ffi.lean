import VersionBits.Types
import VersionBits.Fsm
import VersionBits.DeploymentStatus
import Common.Wire

open Wire

namespace VersionBits.Ffi

/-- Unified deployment-active-after check matching both overloads of `DeploymentActiveAfter`
    in `src/deploymentstatus.h`. -/
def deploymentActiveAfter (kind : DeploymentKind) (chain : Array BlockNode)
    (pindexPrev : Option Nat) : Bool :=
  match kind with
  | .buried activationHeight =>
    let prevHeight : Option Int :=
      match pindexPrev with
      | none => none
      | some id => (getNode chain id).map (fun n => (n.height : Int))
    buriedActiveAfter prevHeight activationHeight
  | .bip9 params =>
    bip9ActiveAfter (getStateFor params chain) pindexPrev

/-- Unified deployment-active-at check matching both overloads of `DeploymentActiveAt`
    in `src/deploymentstatus.h`. -/
def deploymentActiveAt (kind : DeploymentKind) (chain : Array BlockNode)
    (blockId : Nat) : Bool :=
  match kind with
  | .buried activationHeight =>
    match getNode chain blockId with
    | none => false
    | some node => buriedActiveAt (node.height : Int) activationHeight
  | .bip9 params =>
    bip9ActiveAt (getStateFor params chain)
      (fun id => (getNode chain id).bind (fun n => n.parent)) blockId

/-- Unified deployment index validation matching both overloads of `Consensus::ValidDeployment`
    in `src/consensus/params.h`. -/
def validDeployment (isBuried : Bool) (depIdx : Int) (maxBip9 : Nat) : Bool :=
  if isBuried then
    validBuriedDeployment depIdx
  else
    decide (0 ≤ depIdx) && validBip9Deployment depIdx.toNat maxBip9

/-! ## Bridge Theorems Connecting Unified Dispatch Wrappers to Core Specifications -/

theorem isActiveAfter_iff (p : DeploymentParams) (chain : Array BlockNode) (prev : Option Nat) :
    isActiveAfter p chain prev = true ↔ getStateFor p chain prev = .active := by
  simp [isActiveAfter]

theorem stateName_injective (s1 s2 : ThresholdState) (h : stateName s1 = stateName s2) :
    s1 = s2 := by
  cases s1 <;> cases s2 <;> simp [stateName] at h <;> rfl

theorem deploymentActiveAfter_buried (actH : Int) (chain : Array BlockNode)
    (pindexPrev : Option Nat) :
    deploymentActiveAfter (.buried actH) chain pindexPrev =
      buriedActiveAfter
        (pindexPrev.bind (fun id => (getNode chain id).map (fun n => (n.height : Int))))
        actH := by
  cases pindexPrev <;> rfl

theorem deploymentActiveAfter_bip9 (p : DeploymentParams) (chain : Array BlockNode)
    (pindexPrev : Option Nat) :
    deploymentActiveAfter (.bip9 p) chain pindexPrev =
      bip9ActiveAfter (getStateFor p chain) pindexPrev := rfl

theorem deploymentActiveAt_bip9_eq_after_prev (p : DeploymentParams) (chain : Array BlockNode)
    (blockId : Nat) :
    deploymentActiveAt (.bip9 p) chain blockId =
      deploymentActiveAfter (.bip9 p) chain ((getNode chain blockId).bind (fun n => n.parent)) := rfl

theorem deploymentActiveAt_buried_eq_after_prev (actH : Int) (chain : Array BlockNode)
    (blockId : Nat) (node : BlockNode)
    (hnode : getNode chain blockId = some node)
    (hprev : match node.parent with
      | none => node.height = 0
      | some pid => ∃ pnode, getNode chain pid = some pnode ∧ node.height = pnode.height + 1) :
    deploymentActiveAt (.buried actH) chain blockId =
      deploymentActiveAfter (.buried actH) chain node.parent := by
  simp only [deploymentActiveAt, deploymentActiveAfter, hnode]
  cases hp : node.parent with
  | none =>
    rw [hp] at hprev
    rw [hprev]
    exact buried_activeAt_genesis actH
  | some pid =>
    rw [hp] at hprev
    obtain ⟨pnode, hpnode, hh⟩ := hprev
    simp only [hpnode, Option.map_some, hh, Int.natCast_add, Int.natCast_one]
    exact buried_activeAt_succ (pnode.height : Int) actH

theorem validDeployment_buried (depIdx : Int) (maxBip9 : Nat) :
    validDeployment true depIdx maxBip9 = validBuriedDeployment depIdx := rfl

theorem validDeployment_bip9 (depIdx : Nat) (maxBip9 : Nat) :
    validDeployment false (depIdx : Int) maxBip9 = validBip9Deployment depIdx maxBip9 := by
  simp [validDeployment]

/-! ## Binary Wire Codecs -/

def encodeState : ThresholdState → UInt8
  | .defined => 0
  | .started => 1
  | .lockedIn => 2
  | .active => 3
  | .failed => 4

def readParams (r : Rd) : (DeploymentParams × Nat) × Rd :=
  let (period, r) := r.u32
  let (threshold, r) := r.u32
  let (startTime, r) := r.i64
  let (timeout, r) := r.i64
  let (minAct, r) := r.u32
  let (bit, r) := r.u8
  let p : DeploymentParams := {
    period := period.toNat
    threshold := threshold.toNat
    startTime := startTime
    timeout := timeout
    minActivationHeight := minAct.toNat
  }
  ((p, bit.toNat), r)

def readOptNodeId (r : Rd) : Option Nat × Rd :=
  let (raw, r1) := r.i32
  if raw < 0 then (none, r1) else (some raw.toNat, r1)

def readBlockTree (bit : Nat) (r : Rd) : Array BlockNode × Rd := Id.run do
  let (n, r0) := r.u32
  let mut rCur := r0
  let mut nodes : Array BlockNode := #[]
  for _ in [0:n.toNat] do
    let (id, r1) := rCur.u32
    let (height, r2) := r1.u32
    let (mtp, r3) := r2.i64
    let (nVer, r4) := r3.u32
    let (parent, r5) := readOptNodeId r4
    let node : BlockNode := {
      id := id.toNat
      height := height.toNat
      mtp := mtp
      signals := versionSignals nVer bit
      parent := parent
    }
    nodes := nodes.push node
    rCur := r5
  return (chainOfList nodes.toList, rCur)

def writeStats (w : Wr) (s : BIP9Stats) : Wr :=
  let w := w.u32 s.period.toUInt32
  let w := w.u32 s.threshold.toUInt32
  let w := w.u32 s.elapsed.toUInt32
  let w := w.u32 s.count.toUInt32
  w.bool s.possible

/-! ## Mode Dispatchers -/

def doVbState (rec : ByteArray) : Wr := Id.run do
  let ((params, bit), r) := readParams (Rd.mk rec 0)
  let (chain, r) := readBlockTree bit r
  let (qCount, r0) := r.u32
  let mut rCur := r0
  let mut w := Wr.mk ByteArray.empty
  for _ in [0:qCount.toNat] do
    let (prev, r1) := readOptNodeId rCur
    rCur := r1
    let st := getStateFor params chain prev
    w := w.u8 (encodeState st)
  return w

def doVbSince (rec : ByteArray) : Wr := Id.run do
  let ((params, bit), r) := readParams (Rd.mk rec 0)
  let (chain, r) := readBlockTree bit r
  let (qCount, r0) := r.u32
  let mut rCur := r0
  let mut w := Wr.mk ByteArray.empty
  for _ in [0:qCount.toNat] do
    let (prev, r1) := readOptNodeId rCur
    rCur := r1
    let h := getStateSinceHeightFor params chain prev
    w := w.i32 (h : Int)
  return w

def doVbStats (rec : ByteArray) : Wr := Id.run do
  let ((params, bit), r) := readParams (Rd.mk rec 0)
  let (chain, r) := readBlockTree bit r
  let (qCount, r0) := r.u32
  let mut rCur := r0
  let mut w := Wr.mk ByteArray.empty
  for _ in [0:qCount.toNat] do
    let (pidx, r1) := readOptNodeId rCur
    rCur := r1
    let st := getStateStatisticsFor params chain pidx
    w := writeStats w st
  return w

def doVbCacheForks (rec : ByteArray) : Wr := Id.run do
  let ((params, bit), r) := readParams (Rd.mk rec 0)
  let (chain, r) := readBlockTree bit r
  let (opCount, r0) := r.u32
  let mut rCur := r0
  let mut cache : Cache := emptyCache
  let mut w := Wr.mk ByteArray.empty
  for _ in [0:opCount.toNat] do
    let (opKind, r1) := rCur.u8
    rCur := r1
    match opKind with
    | 0 =>
      -- GetStateFor (cached)
      let (prev, r2) := readOptNodeId rCur
      rCur := r2
      let (st, cache') := getStateForCached params chain prev cache
      cache := cache'
      w := w.u8 (encodeState st)
    | 1 =>
      -- GetStateSinceHeightFor
      let (prev, r2) := readOptNodeId rCur
      rCur := r2
      let (_, cache') := getStateForCached params chain prev cache
      cache := cache'
      let sinceH := getStateSinceHeightFor params chain prev
      w := w.i32 (sinceH : Int)
    | 2 =>
      -- GetStateStatisticsFor
      let (pidx, r2) := readOptNodeId rCur
      rCur := r2
      let stats := getStateStatisticsFor params chain pidx
      w := writeStats w stats
    | 3 =>
      -- VersionBitsCache::IsActiveAfter
      let (prev, r2) := readOptNodeId rCur
      rCur := r2
      let (st, cache') := getStateForCached params chain prev cache
      cache := cache'
      let act := (st == .active) && isActiveAfter params chain prev
      w := w.bool act
    | 4 =>
      -- VersionBitsCache::Info
      let (blkId, r2) := rCur.u32
      rCur := r2
      let id := blkId.toNat
      let parent := (getNode chain id).bind (fun n => n.parent)
      let (curSt, cache1) := getStateForCached params chain parent cache
      let (nextSt, cache2) := getStateForCached params chain (some id) cache1
      cache := cache2
      let sinceH := getStateSinceHeightFor params chain parent
      w := w.str (stateName curSt)
      w := w.str (stateName nextSt)
      w := w.i32 (sinceH : Int)
      let hasSignal := curSt == .started || curSt == .lockedIn
      w := w.bool hasSignal
      if hasSignal then
        let st0 := getStateStatisticsFor params chain (some id)
        let st := if curSt == .lockedIn then { st0 with threshold := 0, possible := false } else st0
        w := writeStats w st
      let activeSince : Option Int :=
        if curSt == .active then
          some (sinceH : Int)
        else if nextSt == .active then
          (getNode chain id).map (fun n => (n.height + 1 : Int))
        else
          none
      match activeSince with
      | none => w := w.bool false
      | some ah =>
        w := w.bool true
        w := w.i32 ah
    | _ =>
      -- VersionBitsCache::Clear
      cache := cacheClear cache
      w := w.u8 0xCC
  return w

def doDeployStatus (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (bip34, r) := r.i32
  let (bip65, r) := r.i32
  let (bip66, r) := r.i32
  let (csv, r) := r.i32
  let (segwit, r) := r.i32
  let heights : BuriedHeights := {
    bip34Height := bip34
    bip65Height := bip65
    bip66Height := bip66
    csvHeight := csv
    segwitHeight := segwit
  }
  let ((bip9Params, bit), r) := readParams r
  let (maxBip9, r) := r.u32
  let (chain, r) := readBlockTree bit r
  let (opCount, r0) := r.u32
  let mut rCur := r0
  let mut w := Wr.mk ByteArray.empty
  for _ in [0:opCount.toNat] do
    let (opKind, r1) := rCur.u8
    rCur := r1
    match opKind with
    | 0 =>
      -- Consensus::ValidDeployment(BuriedDeployment)
      let (depIdx, r2) := rCur.i32
      rCur := r2
      w := w.bool (validDeployment true depIdx maxBip9.toNat)
    | 1 =>
      -- Consensus::ValidDeployment(DeploymentPos)
      let (depIdx, r2) := rCur.u32
      rCur := r2
      w := w.bool (validDeployment false (depIdx.toNat : Int) maxBip9.toNat)
    | 2 =>
      -- Consensus::Params::DeploymentHeight(BuriedDeployment)
      let (depIdx, r2) := rCur.i32
      rCur := r2
      w := w.i32 (deploymentHeight heights depIdx)
    | 3 =>
      -- DeploymentEnabled(BuriedDeployment)
      let (depIdx, r2) := rCur.i32
      rCur := r2
      let h := deploymentHeight heights depIdx
      w := w.bool (deploymentEnabled (.buried h))
    | 4 =>
      -- DeploymentEnabled(DeploymentPos)
      w := w.bool (deploymentEnabled (.bip9 bip9Params))
    | 5 =>
      -- DeploymentActiveAfter(BuriedDeployment)
      let (depIdx, r2) := rCur.i32
      let (prev, r3) := readOptNodeId r2
      rCur := r3
      let h := deploymentHeight heights depIdx
      w := w.bool (deploymentActiveAfter (.buried h) chain prev)
    | 6 =>
      -- DeploymentActiveAt(BuriedDeployment)
      let (depIdx, r2) := rCur.i32
      let (blkId, r3) := r2.u32
      rCur := r3
      let h := deploymentHeight heights depIdx
      w := w.bool (deploymentActiveAt (.buried h) chain blkId.toNat)
    | 7 =>
      -- DeploymentActiveAfter(DeploymentPos)
      let (prev, r2) := readOptNodeId rCur
      rCur := r2
      w := w.bool (deploymentActiveAfter (.bip9 bip9Params) chain prev)
    | _ =>
      -- DeploymentActiveAt(DeploymentPos)
      let (blkId, r2) := rCur.u32
      rCur := r2
      w := w.bool (deploymentActiveAt (.bip9 bip9Params) chain blkId.toNat)
  return w

/-! ## C-ABI Exports -/

@[export lean_vb_state]
def leanVbState (rec : ByteArray) : ByteArray :=
  (doVbState rec).b

@[export lean_vb_since]
def leanVbSince (rec : ByteArray) : ByteArray :=
  (doVbSince rec).b

@[export lean_vb_stats]
def leanVbStats (rec : ByteArray) : ByteArray :=
  (doVbStats rec).b

@[export lean_vb_cache_forks]
def leanVbCacheForks (rec : ByteArray) : ByteArray :=
  (doVbCacheForks rec).b

@[export lean_deploy_status]
def leanDeployStatus (rec : ByteArray) : ByteArray :=
  (doDeployStatus rec).b

end VersionBits.Ffi
