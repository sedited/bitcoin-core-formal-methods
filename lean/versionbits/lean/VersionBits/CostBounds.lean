import VersionBits.Types
import VersionBits.Fsm
import VersionBits.Proofs
import VersionBits.DeploymentStatus

namespace VersionBits

/-!
# Worst-Case Cost Bounds for BIP 9 Version Bits State Machine

Machine-checked, `sorry`-free, `axiom`-free Lean 4 worst-case complexity bounds for
Bitcoin Core's `src/versionbits.cpp` and `src/deploymentstatus.h`:

- `stats_elapsed_le_period_bound`: `GetStateStatisticsFor` scans `count ≤ elapsed ≤ p.period` blocks
- `mainnet_stats_max_blocks`: on mainnet (`p.period = 2016`), `GetStateStatisticsFor` scans `≤ 2016` blocks
- `cache_hit_constant_lookup`: a `ThresholdConditionCache` hit resolves `GetStateFor` in `0` period-boundary walks
- `cache_miss_period_walk_bound`: even on a cache miss, `GetStateFor` walks at most `height / p.period` periods
- `period_boundary_count_bound`: the number of period boundaries in `0..h` is `(h + 1) / period ≤ h / period + 1`
-/

/-- Bitcoin mainnet BIP 9 retarget / signalling period (`2016` blocks). -/
def MAINNET_PERIOD : Nat := 2016

/-- Maximum BIP 9 signalling bit positions in a 32-bit block `nVersion`
    (bits `0..28`, since `VERSIONBITS_TOP_MASK = 0xE0000000` reserves the top 3 bits). -/
def MAX_SIGNALLING_BITS : Nat := 29

/-- Number of recursive period-boundary walks performed by `getStateForCached` on a cache hit. -/
def CACHE_HIT_PERIOD_WALKS : Nat := 0

/-- The BIP 323 warning bit budget (`VERSIONBITS_NUM_BITS = 5`) fits within the 29 BIP 9
    signalling bits. -/
theorem versionbits_num_bits_le_max_signalling :
    VERSIONBITS_NUM_BITS ≤ MAX_SIGNALLING_BITS := by
  unfold VERSIONBITS_NUM_BITS MAX_SIGNALLING_BITS
  omega

/-! ## Statistics Scan Bounds (`GetStateStatisticsFor`) -/

/-- Each `countSignalling` call scans at most `n` blocks and therefore returns at most `n`. -/
theorem countSignalling_le (chain : Array BlockNode) (startId : Option Nat) (n : Nat) :
    countSignalling chain startId n ≤ n := by
  induction n generalizing startId with
  | zero =>
    simp [countSignalling]
  | succ k ih =>
    cases startId with
    | none => simp [countSignalling]
    | some currId =>
      simp only [countSignalling]
      cases getNode chain currId with
      | none => simp
      | some node =>
        have hrec := ih node.parent
        by_cases hs : node.signals <;> simp [hs] <;> omega

/-- Worst-case block-scan bound for `GetStateStatisticsFor`: for any deployment parameters `p`,
    block tree `chain`, and tip `pindex`, signalling count never exceeds elapsed blocks, and
    elapsed blocks (the exact number of block nodes visited by `statsWalk`) never exceed `p.period`. -/
theorem stats_elapsed_le_period_bound (p : DeploymentParams) (chain : Array BlockNode)
    (pindex : Option Nat) :
    (getStateStatisticsFor p chain pindex).count ≤ (getStateStatisticsFor p chain pindex).elapsed ∧
    (getStateStatisticsFor p chain pindex).elapsed ≤ p.period := by
  refine ⟨stats_count_le_elapsed p chain pindex, ?_⟩
  by_cases hp : p.period > 0
  · exact stats_elapsed_le_period p chain pindex hp
  · have h0 : p.period = 0 := by omega
    simp [getStateStatisticsFor, h0]

/-- Mainnet worst-case block-scan bound: when `p.period = 2016`, `getStateStatisticsFor`
    scans at most `2016` blocks. -/
theorem mainnet_stats_max_blocks (p : DeploymentParams) (chain : Array BlockNode)
    (pindex : Option Nat) (hperiod : p.period = MAINNET_PERIOD) :
    (getStateStatisticsFor p chain pindex).elapsed ≤ MAINNET_PERIOD := by
  have ⟨_, he⟩ := stats_elapsed_le_period_bound p chain pindex
  rwa [hperiod] at he

/-! ## Cache-Hit O(1) Lookup and Period-Walk Step Bounds (`GetStateFor`) -/

/-- Step-instrumented version of `evalBoundaryCached` that returns both the `(ThresholdState, Cache)`
    result and the exact number of recursive `prevPeriodBoundary` backward walks performed. -/
def evalBoundaryCachedWalks (p : DeploymentParams) (hp : p.period > 0)
    (chain : Array BlockNode) (bId : Nat) (cache : Cache) :
    (ThresholdState × Cache) × Nat :=
  match cacheLookup cache bId with
  | some st => ((st, cache), 0)
  | none =>
    match _hnode : getNode chain bId with
    | none => ((.defined, cache), 0)
    | some node =>
      if node.mtp < p.startTime then
        ((.defined, cacheInsert cache bId .defined), 0)
      else
        let ((prevState, cache1), walks) :=
          match _hprev : prevPeriodBoundary p.period chain bId with
          | none => ((.defined, cache), 0)
          | some prevId =>
            let (res, w) := evalBoundaryCachedWalks p hp chain prevId cache
            (res, w + 1)
        let st := stepState p chain prevState bId
        ((st, cacheInsert cache1 bId st), walks)
termination_by
  match getNode chain bId with
  | none => 0
  | some node => node.height
decreasing_by
  exact prevPeriodBoundary_height_lt hp _hnode _hprev

theorem evalBoundaryCachedWalks_unfold (p : DeploymentParams) (hp : p.period > 0)
    (chain : Array BlockNode) (bId : Nat) (cache : Cache) :
    evalBoundaryCachedWalks p hp chain bId cache =
      match cacheLookup cache bId with
      | some st => ((st, cache), 0)
      | none =>
        match getNode chain bId with
        | none => ((.defined, cache), 0)
        | some node =>
          if node.mtp < p.startTime then
            ((.defined, cacheInsert cache bId .defined), 0)
          else
            let ((prevState, cache1), walks) :=
              match prevPeriodBoundary p.period chain bId with
              | none => ((.defined, cache), 0)
              | some prevId =>
                let (res, w) := evalBoundaryCachedWalks p hp chain prevId cache
                (res, w + 1)
            let st := stepState p chain prevState bId
            ((st, cacheInsert cache1 bId st), walks) := by
  conv => lhs; rw [evalBoundaryCachedWalks]
  cases hlook : cacheLookup cache bId with
  | some st => rfl
  | none =>
    dsimp only
    split
    · rename_i h; rw [h]
    · rename_i node h; rw [h]
      dsimp only
      by_cases hlt : node.mtp < p.startTime
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        split
        · rename_i hprev; rw [hprev]
        · rename_i prevId hprev; rw [hprev]

/-- Step-instrumented version of `getStateForCached` counting recursive period-boundary walks. -/
def getStateForCachedWalks (p : DeploymentParams) (chain : Array BlockNode)
    (pindexPrev : Option Nat) (cache : Cache) : (ThresholdState × Cache) × Nat :=
  if p.startTime == ALWAYS_ACTIVE then
    ((.active, cache), 0)
  else if p.startTime == NEVER_ACTIVE then
    ((.failed, cache), 0)
  else if hp : p.period > 0 then
    match periodBoundary p.period chain pindexPrev with
    | none => ((.defined, cache), 0)
    | some bId => evalBoundaryCachedWalks p hp chain bId cache
  else
    ((.defined, cache), 0)

/-- `evalBoundaryCachedWalks` computes the exact same `(ThresholdState, Cache)` pair as
    `evalBoundaryCached`, and performs at most `node.height / p.period` recursive
    period-boundary walks. -/
theorem evalBoundaryCachedWalks_spec (p : DeploymentParams) (hp : p.period > 0)
    (chain : Array BlockNode) (bId : Nat) (cache : Cache) :
    (evalBoundaryCachedWalks p hp chain bId cache).1 =
      evalBoundaryCached p hp chain bId cache ∧
    (evalBoundaryCachedWalks p hp chain bId cache).2 ≤
      (match getNode chain bId with | none => 0 | some node => node.height / p.period) := by
  suffices h : ∀ n bId cache,
      (match getNode chain bId with | none => 0 | some node => node.height) = n →
      (evalBoundaryCachedWalks p hp chain bId cache).1 =
        evalBoundaryCached p hp chain bId cache ∧
      (evalBoundaryCachedWalks p hp chain bId cache).2 ≤
        (match getNode chain bId with | none => 0 | some node => node.height / p.period) from
    h _ bId cache rfl
  intro n
  refine Nat.strongRecOn (motive := fun n =>
    ∀ bId cache,
      (match getNode chain bId with | none => 0 | some node => node.height) = n →
      (evalBoundaryCachedWalks p hp chain bId cache).1 =
        evalBoundaryCached p hp chain bId cache ∧
      (evalBoundaryCachedWalks p hp chain bId cache).2 ≤
        (match getNode chain bId with | none => 0 | some node => node.height / p.period)) n ?_
  intro n ih bId cache hn
  rw [evalBoundaryCachedWalks_unfold, evalBoundaryCached_unfold]
  cases hlook : cacheLookup cache bId with
  | some st =>
    simp
  | none =>
    simp only
    cases hnode : getNode chain bId with
    | none =>
      simp
    | some node =>
      simp only
      by_cases hlt : node.mtp < p.startTime
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        cases hprev : prevPeriodBoundary p.period chain bId with
        | none =>
          simp
        | some prevId =>
          simp only
          have hltH := prevPeriodBoundary_height_lt hp hnode hprev
          have hltH' : (match getNode chain prevId with | none => 0 | some nd => nd.height) < n := by
            simpa [hnode] using (hn ▸ hltH)
          have ⟨hrecEq, hrecLe⟩ := ih _ hltH' prevId cache rfl
          have hprevSpec : ∃ prevNode, getNode chain prevId = some prevNode ∧
              prevNode.height + p.period = node.height := by
            unfold prevPeriodBoundary at hprev
            have hp0 : (p.period == 0) = false := beq_false_of_ne (by omega)
            simp only [hp0, Bool.false_eq_true, ↓reduceIte, hnode] at hprev
            obtain ⟨hnn, prevNode, hpnode, hph⟩ := ancestorAt_some hprev
            exact ⟨prevNode, hpnode, by omega⟩
          obtain ⟨prevNode, hpnode, hph⟩ := hprevSpec
          rw [hpnode] at hrecLe
          have hdiv : prevNode.height / p.period + 1 = node.height / p.period := by
            rw [← hph, Nat.add_div_right prevNode.height hp]
          rcases hcall : evalBoundaryCachedWalks p hp chain prevId cache with ⟨⟨prevSt, c1⟩, w⟩
          rw [hcall] at hrecEq hrecLe
          dsimp only at hrecEq hrecLe ⊢
          rw [← hrecEq]
          refine ⟨rfl, ?_⟩
          exact hdiv ▸ Nat.succ_le_succ hrecLe

/-- `getStateForCachedWalks` computes the exact same `(ThresholdState, Cache)` as
    `getStateForCached`. -/
theorem getStateForCachedWalks_spec (p : DeploymentParams) (chain : Array BlockNode)
    (pindexPrev : Option Nat) (cache : Cache) :
    (getStateForCachedWalks p chain pindexPrev cache).1 =
      getStateForCached p chain pindexPrev cache := by
  unfold getStateForCachedWalks getStateForCached
  split
  · rfl
  · split
    · rfl
    · split
      · cases periodBoundary p.period chain pindexPrev with
        | none => rfl
        | some bId => exact (evalBoundaryCachedWalks_spec p _ chain bId cache).1
      · rfl

/-- O(1) cache-hit theorem: when `cache` is valid (`CacheValid p chain cache`) and already
    contains the period boundary `bId` of `pindexPrev` (`cacheLookup cache bId = some st`),
    `getStateForCached` resolves directly from cache without modifying the cache or walking
    any earlier retarget periods (`CACHE_HIT_PERIOD_WALKS = 0` walks), and agrees with
    uncached `getStateFor`. -/
theorem cache_hit_constant_lookup (p : DeploymentParams) (chain : Array BlockNode)
    (pindexPrev : Option Nat) (cache : Cache) (bId : Nat) (st : ThresholdState)
    (h1 : p.startTime ≠ ALWAYS_ACTIVE)
    (h2 : p.startTime ≠ NEVER_ACTIVE)
    (hp : p.period > 0)
    (hpb : periodBoundary p.period chain pindexPrev = some bId)
    (hvalid : CacheValid p chain cache)
    (hhit : cacheLookup cache bId = some st) :
    getStateForCached p chain pindexPrev cache = (st, cache) ∧
    st = getStateFor p chain pindexPrev ∧
    (getStateForCachedWalks p chain pindexPrev cache).2 = CACHE_HIT_PERIOD_WALKS := by
  have hb1 : (p.startTime == ALWAYS_ACTIVE) = false := beq_false_of_ne h1
  have hb2 : (p.startTime == NEVER_ACTIVE) = false := beq_false_of_ne h2
  have hres : getStateForCached p chain pindexPrev cache = (st, cache) := by
    unfold getStateForCached
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, hp, ↓reduceDIte, hpb]
    rw [evalBoundaryCached_unfold]
    simp [hhit]
  have hst : st = getStateFor p chain pindexPrev := by
    have hagree := (cached_eq_uncached p chain pindexPrev cache hvalid).1
    rw [hres] at hagree
    exact hagree
  have hwalks : (getStateForCachedWalks p chain pindexPrev cache).2 = CACHE_HIT_PERIOD_WALKS := by
    unfold getStateForCachedWalks CACHE_HIT_PERIOD_WALKS
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, hp, ↓reduceDIte, hpb]
    rw [evalBoundaryCachedWalks_unfold]
    simp [hhit]
  exact ⟨hres, hst, hwalks⟩

/-- Worst-case cache-miss period-walk bound: even on an empty or cold cache,
    `getStateForCachedWalks` performs at most `node.height / p.period` recursive
    period-boundary walks. -/
theorem cache_miss_period_walk_bound (p : DeploymentParams) (chain : Array BlockNode)
    (id : Nat) (node : BlockNode) (cache : Cache)
    (hp : p.period > 0)
    (hnode : getNode chain id = some node) :
    (getStateForCachedWalks p chain (some id) cache).2 ≤ node.height / p.period := by
  unfold getStateForCachedWalks
  by_cases h1 : p.startTime == ALWAYS_ACTIVE
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : p.startTime == NEVER_ACTIVE
    · simp [h2]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, hp, ↓reduceDIte]
      cases hpb : periodBoundary p.period chain (some id) with
      | none => simp
      | some bId =>
        have hspec := (evalBoundaryCachedWalks_spec p hp chain bId cache).2
        unfold periodBoundary at hpb
        have hp0 : (p.period == 0) = false := beq_false_of_ne (by omega)
        simp only [hp0, Bool.false_eq_true, ↓reduceIte, hnode] at hpb
        obtain ⟨hnn, bNode, hbnode, hbh⟩ := ancestorAt_some hpb
        rw [hbnode] at hspec
        have hle : bNode.height ≤ node.height := by omega
        exact Nat.le_trans hspec (Nat.div_le_div_right hle)

/-! ## Period-Boundary Count Bound (`0..h`) -/

/-- Exact count of BIP 9 period-boundary heights `k ∈ {0, …, h}` satisfying
    `(k + 1) % period = 0` (matching `IsPeriodBoundary`). -/
def periodBoundaryCount (period h : Nat) : Nat :=
  ((List.range (h + 1)).filter (fun k => (k + 1) % period == 0)).length

/-- Exact closed form: for `period > 0`, the number of period-boundary heights in `0..h`
    equals `(h + 1) / period`. -/
theorem periodBoundaryCount_eq (period h : Nat) (hp : period > 0) :
    periodBoundaryCount period h = (h + 1) / period := by
  unfold periodBoundaryCount
  induction h with
  | zero =>
    have hrange : List.range 1 = [0] := rfl
    rw [hrange]
    by_cases h1 : period = 1
    · subst h1
      simp
    · have hgt : 1 < period := by omega
      have hmod : 1 % period = 1 := Nat.mod_eq_of_lt hgt
      have hdiv : 1 / period = 0 := Nat.div_eq_of_lt hgt
      simp [hmod, hdiv]
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    simp only [List.filter_cons, List.filter_nil]
    have hstep : (k + 1) / period + (if (k + 2) % period == 0 then 1 else 0) = (k + 2) / period := by
      have hdm := Nat.div_add_mod (k + 1) period
      have hlt := Nat.mod_lt (k + 1) hp
      by_cases hrem : (k + 1) % period + 1 < period
      · have hmod' : (k + 2) % period = (k + 1) % period + 1 := by
          have heq : k + 2 = period * ((k + 1) / period) + ((k + 1) % period + 1) := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        have hdiv' : (k + 2) / period = (k + 1) / period := by
          have heq : k + 2 = period * ((k + 1) / period) + ((k + 1) % period + 1) := by omega
          rw [heq, Nat.mul_add_div hp, Nat.div_eq_of_lt hrem]
          omega
        have hne : ((k + 2) % period == 0) = false := beq_false_of_ne (by omega)
        simp [hne, hdiv']
      · have hremEq : (k + 1) % period + 1 = period := by omega
        have heq : k + 2 = period * ((k + 1) / period + 1) := by
          have : period * ((k + 1) / period + 1) = period * ((k + 1) / period) + period := Nat.mul_succ _ _
          omega
        have hmod' : (k + 2) % period = 0 := by
          rw [heq, Nat.mul_mod_right]
        have hdiv' : (k + 2) / period = (k + 1) / period + 1 := by
          rw [heq, Nat.mul_div_cancel_left _ hp]
        simp [hmod', hdiv']
    cases hcond : ((k + 1 + 1) % period == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]
      simp [hcond] at hstep
      omega
    · simp only [↓reduceIte, List.length_singleton]
      simp [hcond] at hstep
      omega

/-- Period-boundary count bound: for any height `h` and `period > 0`, the number of period
    boundaries in `0..h` is at most `h / period + 1`. -/
theorem period_boundary_count_bound (period h : Nat) (hp : period > 0) :
    periodBoundaryCount period h ≤ h / period + 1 := by
  rw [periodBoundaryCount_eq period h hp]
  have hle : h + 1 ≤ h + period := by omega
  have hdiv : (h + 1) / period ≤ (h + period) / period := Nat.div_le_div_right hle
  rw [Nat.add_div_right h hp] at hdiv
  exact hdiv

theorem available_signalling_bits_eq_max :
    ((List.range 32).filter (fun b => (bitMask b &&& VERSIONBITS_TOP_MASK) == 0)).length =
      MAX_SIGNALLING_BITS := by
  decide

private def uniformLinearChain (n : Nat) : Array BlockNode :=
  Array.ofFn (n := n) fun i => {
    id := i.val
    height := i.val
    mtp := 0
    signals := false
    parent := if i.val == 0 then none else some (i.val - 1)
  }

private theorem getNode_uniformLinearChain (n i : Nat) (hi : i < n) :
    getNode (uniformLinearChain n) i = some {
      id := i
      height := i
      mtp := 0
      signals := false
      parent := if i == 0 then none else some (i - 1)
    } := by
  unfold getNode uniformLinearChain
  simp [hi]

private theorem statsWalk_uniformLinearChain (n rem i el cnt : Nat)
    (hi : i < n) (hrem : rem ≤ i + 1) :
    (statsWalk (uniformLinearChain n) (some i) rem el cnt).1 = el + rem := by
  induction rem generalizing i el cnt with
  | zero => simp [statsWalk]
  | succ k ih =>
    simp only [statsWalk, getNode_uniformLinearChain n i hi]
    cases i with
    | zero =>
      have hk : k = 0 := by omega
      subst hk
      simp [statsWalk]
    | succ i' =>
      have hne : (i' + 1 == 0) = false := by simp
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      have hrec := ih i' (el + 1) cnt (by omega) (by omega)
      omega

private theorem getStateStatisticsFor_uniformLinearChain_elapsed (p : DeploymentParams)
    (hp : p.period > 0) :
    (getStateStatisticsFor p (uniformLinearChain p.period) (some (p.period - 1))).elapsed =
      p.period := by
  unfold getStateStatisticsFor
  have hp0 : (p.period == 0) = false := beq_false_of_ne (by omega)
  have hi : p.period - 1 < p.period := by omega
  have hget := getNode_uniformLinearChain p.period (p.period - 1) hi
  simp only [hp0, Bool.false_eq_true, ↓reduceIte, hget]
  have hmod : 1 + (p.period - 1) % p.period = p.period := by
    rw [Nat.mod_eq_of_lt hi]
    omega
  rw [hmod]
  simpa using statsWalk_uniformLinearChain p.period p.period (p.period - 1) 0 0 hi (by omega)

private theorem stats_max_blocks_tight_of_pos (n : Nat) (hn : n > 0) :
    ∃ x : DeploymentParams × Array BlockNode × Option Nat,
      x.1.period = n ∧
      (getStateStatisticsFor x.1 x.2.1 x.2.2).elapsed = n :=
  let p : DeploymentParams := {
    period := n
    threshold := 0
    startTime := 0
    timeout := 10000
    minActivationHeight := 0
  }
  ⟨(p, uniformLinearChain p.period, some (p.period - 1)), rfl,
    getStateStatisticsFor_uniformLinearChain_elapsed p hn⟩

theorem mainnet_stats_max_blocks_tight :
    ∃ x : DeploymentParams × Array BlockNode × Option Nat,
      x.1.period = MAINNET_PERIOD ∧
      (getStateStatisticsFor x.1 x.2.1 x.2.2).elapsed = MAINNET_PERIOD :=
  stats_max_blocks_tight_of_pos MAINNET_PERIOD (by decide)

theorem cache_hit_constant_lookup_exists :
    ∃ x : DeploymentParams × Array BlockNode × Option Nat × Cache × Nat × ThresholdState,
      x.1.startTime ≠ ALWAYS_ACTIVE ∧
      x.1.startTime ≠ NEVER_ACTIVE ∧
      x.1.period > 0 ∧
      periodBoundary x.1.period x.2.1 x.2.2.1 = some x.2.2.2.2.1 ∧
      CacheValid x.1 x.2.1 x.2.2.2.1 ∧
      cacheLookup x.2.2.2.1 x.2.2.2.2.1 = some x.2.2.2.2.2 := by
  let p : DeploymentParams := {
    period := 1
    threshold := 1
    startTime := 0
    timeout := 100
    minActivationHeight := 0
  }
  let chain : Array BlockNode := #[{ id := 0, height := 0, mtp := 0, signals := false, parent := none }]
  let st := getStateFor p chain (some 0)
  let cache : Cache := cacheInsert emptyCache 0 st
  refine ⟨(p, chain, some 0, cache, 0, st), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · unfold periodBoundary ancestorAt
    simp [p, chain, getNode, ancestorAtAux]
  · intro id s hmem
    simp [cache, cacheInsert, emptyCache] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    rfl
  · rfl

theorem mainnet_stats_max_blocks_spec
    (x : DeploymentParams × Array BlockNode × Option Nat) (h : x.1.period = MAINNET_PERIOD) :
    (getStateStatisticsFor x.1 x.2.1 x.2.2).elapsed ≤ MAINNET_PERIOD :=
  mainnet_stats_max_blocks x.1 x.2.1 x.2.2 h

theorem cache_hit_period_walks_eq
    (x : DeploymentParams × Array BlockNode × Option Nat × Cache × Nat × ThresholdState)
    (h : x.1.startTime ≠ ALWAYS_ACTIVE ∧
         x.1.startTime ≠ NEVER_ACTIVE ∧
         x.1.period > 0 ∧
         periodBoundary x.1.period x.2.1 x.2.2.1 = some x.2.2.2.2.1 ∧
         CacheValid x.1 x.2.1 x.2.2.2.1 ∧
         cacheLookup x.2.2.2.1 x.2.2.2.2.1 = some x.2.2.2.2.2) :
    (getStateForCachedWalks x.1 x.2.1 x.2.2.1 x.2.2.2.1).2 = CACHE_HIT_PERIOD_WALKS :=
  (cache_hit_constant_lookup x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).2.2

end VersionBits
