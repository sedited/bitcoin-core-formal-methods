import VersionBits.Types

namespace VersionBits

/-!
# BIP 9 Version Bits State Machine Specification

Formal Lean 4 specification of Bitcoin Core's `src/versionbits.cpp` and
`src/versionbits.h` (`AbstractThresholdConditionChecker` and `VersionBitsCache`).

Covers:
- Chain and fork-capable block-tree lookup (`getNode`, `ancestorAt`)
- Period-boundary alignment (`periodBoundary`, `prevPeriodBoundary`)
- Per-period signalling counts and state transitions (`countSignalling`, `stepStateAt`, `stepState`)
- Uncached `getStateFor` matching `AbstractThresholdConditionChecker::GetStateFor`
- Explicit cache (`Cache`, `cacheLookup`, `cacheInsert`, `cacheClear`, `getStateForCached`)
- `getStateSinceHeightFor` matching `AbstractThresholdConditionChecker::GetStateSinceHeightFor`
- `getStateStatisticsFor` matching `AbstractThresholdConditionChecker::GetStateStatisticsFor`
-/

/-- Last pre-versionbits block version (`VERSIONBITS_LAST_OLD_BLOCK_VERSION`). -/
def VERSIONBITS_LAST_OLD_BLOCK_VERSION : Int := 4

/-- Top bits set in versionbits blocks (`VERSIONBITS_TOP_BITS = 0x20000000`). -/
def VERSIONBITS_TOP_BITS : UInt32 := 0x20000000

/-- Mask for versionbits top bits (`VERSIONBITS_TOP_MASK = 0xE0000000`). -/
def VERSIONBITS_TOP_MASK : UInt32 := 0xE0000000

/-- Total bits available for BIP 323 warning tracking (`VERSIONBITS_NUM_BITS`). -/
def VERSIONBITS_NUM_BITS : Nat := 5

/-- String name for a `ThresholdState`, matching `StateName` in `src/versionbits.cpp`. -/
def stateName : ThresholdState → String
  | .defined => "defined"
  | .started => "started"
  | .lockedIn => "locked_in"
  | .active => "active"
  | .failed => "failed"

/-- Bitmask for a BIP 9 deployment bit (`VersionBitsConditionChecker::Mask`). -/
def bitMask (bit : Nat) : UInt32 :=
  (1 : UInt32) <<< bit.toUInt32

/-- Whether block version `nVersion` signals for deployment `bit`
    (`VersionBitsConditionChecker::Condition`). -/
def versionSignals (nVersion : UInt32) (bit : Nat) : Bool :=
  ((nVersion &&& VERSIONBITS_TOP_MASK) == VERSIONBITS_TOP_BITS) &&
  ((nVersion &&& bitMask bit) != 0)

/-! ## Block Tree / Chain Lookup -/

/-- Look up a `BlockNode` by node `id` in `chain`.
    Fast O(1) path when `chain[id].id == id` (linear chains and ID-indexed block trees),
    with a fallback linear scan for arbitrary node orderings. -/
def getNode (chain : Array BlockNode) (id : Nat) : Option BlockNode :=
  match chain[id]? with
  | some n => if n.id == id then some n else chain.find? (fun b => b.id == id)
  | none => chain.find? (fun b => b.id == id)

/-- Convert a list of `BlockNode`s (ordered genesis-to-tip or as a block tree) to an `Array`. -/
def chainOfList (nodes : List BlockNode) : Array BlockNode :=
  nodes.toArray

/-- Build a linear genesis-to-tip chain from a list of `(mtp, signals)` pairs. -/
def mkLinearChain (blocks : List (Int × Bool)) : Array BlockNode :=
  let rec go (i : Nat) (acc : Array BlockNode) : List (Int × Bool) → Array BlockNode
    | [] => acc
    | (mtp, sig) :: rest =>
      let node : BlockNode := {
        id := i
        height := i
        mtp := mtp
        signals := sig
        parent := if i == 0 then none else some (i - 1)
      }
      go (i + 1) (acc.push node) rest
  go 0 #[] blocks

/-- Fuel-bounded parent-pointer walk for `ancestorAt`. Works on arbitrary block trees
    with forks and terminates even on malformed cyclic graphs. -/
def ancestorAtAux (chain : Array BlockNode) (targetHeight : Nat) :
    Nat → Option Nat → Option Nat
  | 0, _ => none
  | _ + 1, none => none
  | fuel + 1, some currId =>
    match getNode chain currId with
    | none => none
    | some node =>
      if node.height == targetHeight then
        some currId
      else if node.height < targetHeight then
        none
      else
        ancestorAtAux chain targetHeight fuel node.parent

/-- Tree-based ancestor lookup matching `CBlockIndex::GetAncestor(int height)` in
    `src/chain.cpp`. Returns `none` if `targetHeight < 0`, `targetHeight` exceeds the
    starting node's height, or no ancestor exists at `targetHeight`. -/
def ancestorAt (chain : Array BlockNode) (startId : Option Nat) (targetHeight : Int) : Option Nat :=
  if targetHeight < 0 then
    none
  else
    match startId with
    | none => none
    | some id =>
      match getNode chain id with
      | none => none
      | some node =>
        let th := targetHeight.toNat
        if node.height < th then
          none
        else
          ancestorAtAux chain th (chain.size + 1) (some id)

theorem ancestorAtAux_some {chain : Array BlockNode} {th fuel : Nat}
    {startId : Option Nat} {ancId : Nat}
    (h : ancestorAtAux chain th fuel startId = some ancId) :
    ∃ node, getNode chain ancId = some node ∧ node.height = th := by
  induction fuel generalizing startId with
  | zero => simp [ancestorAtAux] at h
  | succ fuel ih =>
    cases startId with
    | none => simp [ancestorAtAux] at h
    | some currId =>
      simp only [ancestorAtAux] at h
      cases hnode : getNode chain currId with
      | none => simp [hnode] at h
      | some node =>
        simp only [hnode] at h
        by_cases heq : node.height == th
        · simp only [heq, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨node, hnode, beq_iff_eq.mp heq⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hlt : node.height < th
          · simp [hlt] at h
          · simp only [hlt, ↓reduceIte] at h
            exact ih h

theorem ancestorAt_some {chain : Array BlockNode} {startId : Option Nat}
    {th : Int} {ancId : Nat}
    (h : ancestorAt chain startId th = some ancId) :
    0 ≤ th ∧ ∃ node, getNode chain ancId = some node ∧ node.height = th.toNat := by
  unfold ancestorAt at h
  by_cases hneg : th < 0
  · simp [hneg] at h
  · simp only [hneg, ↓reduceIte] at h
    cases startId with
    | none => simp at h
    | some id =>
      simp only at h
      cases hnode : getNode chain id with
      | none => simp [hnode] at h
      | some node =>
        simp only [hnode] at h
        by_cases hlt : node.height < th.toNat
        · simp [hlt] at h
        · simp only [hlt, ↓reduceIte] at h
          exact ⟨by omega, ancestorAtAux_some h⟩

/-! ## Period Boundary Navigation -/

/-- Align `pindexPrev` backwards to the last block of the preceding complete retarget period,
    i.e., the ancestor at height `h - ((h + 1) % period)`, matching
    `versionbits.cpp` lines 45-47 and 179. Returns `none` for blocks in period 0
    (where `h + 1 < period`), matching `GetAncestor(-1) == nullptr`. -/
def periodBoundary (period : Nat) (chain : Array BlockNode) (pindexPrev : Option Nat) : Option Nat :=
  if period == 0 then
    none
  else
    match pindexPrev with
    | none => none
    | some id =>
      match getNode chain id with
      | none => none
      | some node =>
        let targetHeight : Int := (node.height : Int) - (((node.height + 1) % period : Nat) : Int)
        ancestorAt chain (some id) targetHeight

/-- Step backwards by one retarget period (`height - period`), matching
    `pindexPrev->GetAncestor(pindexPrev->nHeight - nPeriod)` in `versionbits.cpp` lines 63 & 181. -/
def prevPeriodBoundary (period : Nat) (chain : Array BlockNode) (boundaryId : Nat) : Option Nat :=
  if period == 0 then
    none
  else
    match getNode chain boundaryId with
    | none => none
    | some node =>
      ancestorAt chain (some boundaryId) ((node.height : Int) - (period : Int))

theorem prevPeriodBoundary_height_lt {period : Nat} {chain : Array BlockNode}
    {bId prevId : Nat} {node : BlockNode}
    (hp : period > 0)
    (hnode : getNode chain bId = some node)
    (hprev : prevPeriodBoundary period chain bId = some prevId) :
    (match getNode chain prevId with | none => 0 | some n => n.height) <
    (match getNode chain bId with | none => 0 | some n => n.height) := by
  unfold prevPeriodBoundary at hprev
  have hp0 : (period == 0) = false := beq_false_of_ne (by omega)
  simp only [hp0, Bool.false_eq_true, ↓reduceIte, hnode] at hprev
  obtain ⟨hnn, prevNode, hpnode, hph⟩ := ancestorAt_some hprev
  simp only [hpnode, hnode]
  omega

/-! ## Signalling Count and Single-Period State Transition -/

/-- Count signalling blocks across `n` consecutive blocks ending at `startId`
    (walking backwards via `parent`), matching `versionbits.cpp` lines 85-92. -/
def countSignalling (chain : Array BlockNode) : Option Nat → Nat → Nat
  | _, 0 => 0
  | none, _ + 1 => 0
  | some currId, k + 1 =>
    match getNode chain currId with
    | none => 0
    | some node =>
      (if node.signals then 1 else 0) + countSignalling chain node.parent k

/-- Pure single-period BIP 9 state transition given the period-boundary block's MTP,
    signalling count (used in `STARTED`), and the next period's starting height
    `nextHeight = boundary.height + 1` (used for Speedy Trial `minActivationHeight`). -/
def stepStateAt (p : DeploymentParams) (state : ThresholdState)
    (mtp : Int) (count : Nat) (nextHeight : Nat) : ThresholdState :=
  match state with
  | .defined =>
    if mtp ≥ p.startTime then .started else .defined
  | .started =>
    if count ≥ p.threshold then .lockedIn
    else if mtp ≥ p.timeout then .failed
    else .started
  | .lockedIn =>
    if nextHeight ≥ p.minActivationHeight then .active else .lockedIn
  | .active => .active
  | .failed => .failed

/-- Single-period BIP 9 state transition at period boundary `boundaryId`,
    matching the `switch (state)` block in `AbstractThresholdConditionChecker::GetStateFor`
    (`versionbits.cpp` lines 76-112). -/
def stepState (p : DeploymentParams) (chain : Array BlockNode)
    (state : ThresholdState) (boundaryId : Nat) : ThresholdState :=
  match getNode chain boundaryId with
  | none => state
  | some node =>
    let count :=
      match state with
      | .started => countSignalling chain (some boundaryId) p.period
      | _ => 0
    stepStateAt p state node.mtp count (node.height + 1)

/-! ## Uncached State Evaluation (`GetStateFor`) -/

/-- Evaluate the BIP 9 `ThresholdState` at a period boundary `bId` by recursing back to
    the earliest boundary with `mtp < startTime` (or genesis) and stepping forward
    period-by-period, matching `AbstractThresholdConditionChecker::GetStateFor`. -/
def evalBoundary (p : DeploymentParams) (hp : p.period > 0)
    (chain : Array BlockNode) (bId : Nat) : ThresholdState :=
  match _hnode : getNode chain bId with
  | none => .defined
  | some node =>
    if node.mtp < p.startTime then
      .defined
    else
      let prevState :=
        match _hprev : prevPeriodBoundary p.period chain bId with
        | none => .defined
        | some prevId => evalBoundary p hp chain prevId
      stepState p chain prevState bId
termination_by
  match getNode chain bId with
  | none => 0
  | some node => node.height
decreasing_by
  exact prevPeriodBoundary_height_lt hp _hnode _hprev

/-- Uncached BIP 9 state for the block immediately following `pindexPrev`,
    matching `AbstractThresholdConditionChecker::GetStateFor` (`versionbits.cpp` lines 26-117). -/
def getStateFor (p : DeploymentParams) (chain : Array BlockNode)
    (pindexPrev : Option Nat) : ThresholdState :=
  if p.startTime == ALWAYS_ACTIVE then
    .active
  else if p.startTime == NEVER_ACTIVE then
    .failed
  else if hp : p.period > 0 then
    match periodBoundary p.period chain pindexPrev with
    | none => .defined
    | some bId => evalBoundary p hp chain bId
  else
    .defined

/-- Whether the deployment is active for the block following `pindexPrev`
    (`VersionBitsCache::IsActiveAfter`). -/
def isActiveAfter (p : DeploymentParams) (chain : Array BlockNode)
    (pindexPrev : Option Nat) : Bool :=
  getStateFor p chain pindexPrev == .active

/-! ## Cached State Evaluation (`ThresholdConditionCache`) -/

/-- Explicit per-period state cache mapping period-boundary node IDs to their `ThresholdState`
    (matching `ThresholdConditionCache`). -/
abbrev Cache := List (Nat × ThresholdState)

/-- Empty `ThresholdConditionCache`. -/
def emptyCache : Cache := []

/-- Clear a `ThresholdConditionCache`, matching `VersionBitsCache::Clear`. -/
def cacheClear (_ : Cache) : Cache := []

/-- Look up a period-boundary node ID in the cache. -/
def cacheLookup (cache : Cache) (id : Nat) : Option ThresholdState :=
  (cache.find? (fun e => e.1 == id)).map Prod.snd

/-- Insert a `(boundaryId, state)` entry into the cache. -/
def cacheInsert (cache : Cache) (id : Nat) (st : ThresholdState) : Cache :=
  (id, st) :: cache

/-- Cached evaluation at period boundary `bId`, populating the cache for all newly computed
    period boundaries from earliest uncached ancestor forward to `bId`, matching
    `AbstractThresholdConditionChecker::GetStateFor` (`versionbits.cpp` lines 50-116). -/
def evalBoundaryCached (p : DeploymentParams) (hp : p.period > 0)
    (chain : Array BlockNode) (bId : Nat) (cache : Cache) : ThresholdState × Cache :=
  match cacheLookup cache bId with
  | some st => (st, cache)
  | none =>
    match _hnode : getNode chain bId with
    | none => (.defined, cache)
    | some node =>
      if node.mtp < p.startTime then
        (.defined, cacheInsert cache bId .defined)
      else
        let (prevState, cache1) :=
          match _hprev : prevPeriodBoundary p.period chain bId with
          | none => (.defined, cache)
          | some prevId => evalBoundaryCached p hp chain prevId cache
        let st := stepState p chain prevState bId
        (st, cacheInsert cache1 bId st)
termination_by
  match getNode chain bId with
  | none => 0
  | some node => node.height
decreasing_by
  exact prevPeriodBoundary_height_lt hp _hnode _hprev

/-- Cached BIP 9 state evaluation returning both the computed `ThresholdState` and updated `Cache`,
    matching `AbstractThresholdConditionChecker::GetStateFor`. -/
def getStateForCached (p : DeploymentParams) (chain : Array BlockNode)
    (pindexPrev : Option Nat) (cache : Cache) : ThresholdState × Cache :=
  if p.startTime == ALWAYS_ACTIVE then
    (.active, cache)
  else if p.startTime == NEVER_ACTIVE then
    (.failed, cache)
  else if hp : p.period > 0 then
    match periodBoundary p.period chain pindexPrev with
    | none => (.defined, cache)
    | some bId => evalBoundaryCached p hp chain bId cache
  else
    (.defined, cache)

/-! ## State Since Height (`GetStateSinceHeightFor`) -/

/-- Walk backwards period-by-period while the preceding period has the same state as `initialState`,
    returning `currNode.height + 1` once the earliest boundary of the current state is reached. -/
def walkSinceHeight (p : DeploymentParams) (hp : p.period > 0)
    (chain : Array BlockNode) (initialState : ThresholdState) (currId : Nat) : Nat :=
  match _hnode : getNode chain currId with
  | none => 0
  | some node =>
    match _hprev : prevPeriodBoundary p.period chain currId with
    | none => node.height + 1
    | some prevId =>
      if getStateFor p chain (some prevId) == initialState then
        walkSinceHeight p hp chain initialState prevId
      else
        node.height + 1
termination_by
  match getNode chain currId with
  | none => 0
  | some node => node.height
decreasing_by
  exact prevPeriodBoundary_height_lt hp _hnode _hprev

/-- Height at which the current BIP 9 state for the block following `pindexPrev` started,
    matching `AbstractThresholdConditionChecker::GetStateSinceHeightFor`
    (`versionbits.cpp` lines 157-190). -/
def getStateSinceHeightFor (p : DeploymentParams) (chain : Array BlockNode)
    (pindexPrev : Option Nat) : Nat :=
  if p.startTime == ALWAYS_ACTIVE || p.startTime == NEVER_ACTIVE then
    0
  else
    let initialState := getStateFor p chain pindexPrev
    if initialState == .defined then
      0
    else if hp : p.period > 0 then
      match periodBoundary p.period chain pindexPrev with
      | none => 0
      | some bId => walkSinceHeight p hp chain initialState bId
    else
      0

/-! ## State Statistics (`GetStateStatisticsFor`) -/

/-- Walk backwards up to `rem` blocks from `currOpt`, accumulating `(elapsed, count)`. -/
def statsWalk (chain : Array BlockNode) : Option Nat → Nat → Nat → Nat → Nat × Nat
  | _, 0, elapsed, count => (elapsed, count)
  | none, _ + 1, elapsed, count => (elapsed, count)
  | some currId, rem + 1, elapsed, count =>
    match getNode chain currId with
    | none => (elapsed, count)
    | some node =>
      let count' := if node.signals then count + 1 else count
      statsWalk chain node.parent rem (elapsed + 1) count'

/-- Numerical statistics of an in-progress BIP 9 softfork in the retarget period
    containing `pindex`, matching `AbstractThresholdConditionChecker::GetStateStatisticsFor`
    (`versionbits.cpp` lines 119-155). -/
def getStateStatisticsFor (p : DeploymentParams) (chain : Array BlockNode)
    (pindex : Option Nat) : BIP9Stats :=
  let base : BIP9Stats := {
    period := p.period
    threshold := p.threshold
    elapsed := 0
    count := 0
    possible := false
  }
  if p.period == 0 then
    base
  else
    match pindex with
    | none => base
    | some id =>
      match getNode chain id with
      | none => base
      | some node =>
        let blocksInPeriod := 1 + (node.height % p.period)
        let (elapsed, count) := statsWalk chain (some id) blocksInPeriod 0 0
        let possible :=
          decide (((p.period : Int) - (p.threshold : Int)) ≥ ((elapsed : Int) - (count : Int)))
        { period := p.period
          threshold := p.threshold
          elapsed := elapsed
          count := count
          possible := possible }

end VersionBits
