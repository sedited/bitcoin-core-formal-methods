import Common.StdSort
import Common.Bytes

namespace Eviction

def MAX_INBOUND_CONNECTIONS : Nat := 189
def MAX_STRESS_PEERS : Nat := 2000
def PROTECT_NETGROUP_COUNT : Nat := 4
def PROTECT_MIN_PING_COUNT : Nat := 8
def PROTECT_TX_COUNT : Nat := 4
def PROTECT_BLOCK_RELAY_ONLY_COUNT : Nat := 8
def PROTECT_BLOCK_COUNT : Nat := 4
def FIXED_PROTECT_TOTAL : Nat := 28
def DISADVANTAGED_NET_COUNT : Nat := 4
def FIXED_EVICTION_SORTS : Nat := 7
def FIXED_SCAN_SLOPE : Nat := 16

inductive Network where
  | unroutable
  | ipv4
  | ipv6
  | onion
  | i2p
  | cjdns
  | internal
  | netMax
  deriving DecidableEq, Repr, Inhabited

inductive ConnectionType where
  | inbound
  | outboundFullRelay
  | manual
  | feeler
  | blockRelay
  | addrFetch
  | privateBroadcast
  deriving DecidableEq, Repr, Inhabited

structure NodeEvictionCandidate where
  id : Int
  m_connected : Int
  m_min_ping_time : Int
  m_last_block_time : Int
  m_last_tx_time : Int
  fRelevantServices : Bool
  m_relay_txs : Bool
  fBloomFilter : Bool
  nKeyedNetGroup : Nat
  prefer_evict : Bool
  m_is_local : Bool
  m_network : Network
  m_noban : Bool
  m_conn_type : ConnectionType
  deriving DecidableEq, Repr, Inhabited

structure EvictionCost where
  sorts : Nat
  comparisons : Nat
  scans : Nat
  deriving DecidableEq, Repr

def EvictionCost.zero : EvictionCost := ⟨0, 0, 0⟩

def EvictionCost.add (a b : EvictionCost) : EvictionCost :=
  ⟨a.sorts + b.sorts, a.comparisons + b.comparisons, a.scans + b.scans⟩

def EvictionCost.totalSteps (c : EvictionCost) : Nat :=
  c.comparisons + c.scans

abbrev ceilLog2Aux : Nat → Nat → Nat := Common.ceilLog2Aux

abbrev ceilLog2 (n : Nat) : Nat := Common.ceilLog2 n

def mergeWithCost {α : Type} (cmp : α → α → Bool) : List α → List α → List α × Nat
  | [], ys => (ys, 0)
  | xs, [] => (xs, 0)
  | x :: xs, y :: ys =>
    if cmp y x then
      let (r, c) := mergeWithCost cmp (x :: xs) ys
      (y :: r, c + 1)
    else
      let (r, c) := mergeWithCost cmp xs (y :: ys)
      (x :: r, c + 1)

def mergeSortWithCost {α : Type} (cmp : α → α → Bool) (xs : List α) : List α × Nat :=
  if xs.length ≤ 1 then
    (xs, 0)
  else
    let mid := xs.length / 2
    let p1 := mergeSortWithCost cmp (xs.take mid)
    let p2 := mergeSortWithCost cmp (xs.drop mid)
    let pm := mergeWithCost cmp p1.1 p2.1
    (pm.1, p1.2 + p2.2 + pm.2)
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

def mergeSort {α : Type} (cmp : α → α → Bool) (xs : List α) : List α :=
  (mergeSortWithCost cmp xs).1

def reverseCompareNodeMinPingTime (a b : NodeEvictionCandidate) : Bool :=
  a.m_min_ping_time > b.m_min_ping_time

def reverseCompareNodeTimeConnected (a b : NodeEvictionCandidate) : Bool :=
  a.m_connected > b.m_connected

def compareNetGroupKeyed (a b : NodeEvictionCandidate) : Bool :=
  a.nKeyedNetGroup < b.nKeyedNetGroup

def compareNodeBlockTime (a b : NodeEvictionCandidate) : Bool :=
  if a.m_last_block_time != b.m_last_block_time then a.m_last_block_time < b.m_last_block_time
  else if a.fRelevantServices != b.fRelevantServices then b.fRelevantServices
  else a.m_connected > b.m_connected

def compareNodeTXTime (a b : NodeEvictionCandidate) : Bool :=
  if a.m_last_tx_time != b.m_last_tx_time then a.m_last_tx_time < b.m_last_tx_time
  else if a.m_relay_txs != b.m_relay_txs then b.m_relay_txs
  else if a.fBloomFilter != b.fBloomFilter then a.fBloomFilter
  else a.m_connected > b.m_connected

def compareNodeBlockRelayOnlyTime (a b : NodeEvictionCandidate) : Bool :=
  if a.m_relay_txs != b.m_relay_txs then a.m_relay_txs
  else if a.m_last_block_time != b.m_last_block_time then a.m_last_block_time < b.m_last_block_time
  else if a.fRelevantServices != b.fRelevantServices then b.fRelevantServices
  else a.m_connected > b.m_connected

def compareNodeNetworkTime (isLocal : Bool) (net : Network) (a b : NodeEvictionCandidate) : Bool :=
  if isLocal && a.m_is_local != b.m_is_local then b.m_is_local
  else if (a.m_network == net) != (b.m_network == net) then b.m_network == net
  else a.m_connected > b.m_connected

def eraseLastKElementsWithCost
    (elements : List NodeEvictionCandidate)
    (cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool)
    (k : Nat)
    (pred : NodeEvictionCandidate → Bool := fun _ => true) :
    List NodeEvictionCandidate × EvictionCost :=
  let sp := mergeSortWithCost cmp elements
  let sorted := sp.1
  let eraseSize := min k sorted.length
  let keepCount := sorted.length - eraseSize
  let res := sorted.take keepCount ++ (sorted.drop keepCount).filter (fun n => !pred n)
  (res, ⟨1, sp.2, sorted.length⟩)

def eraseLastKElements
    (elements : List NodeEvictionCandidate)
    (cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool)
    (k : Nat)
    (pred : NodeEvictionCandidate → Bool := fun _ => true) :
    List NodeEvictionCandidate :=
  (eraseLastKElementsWithCost elements cmp k pred).1

def protectNoBanConnections (cs : List NodeEvictionCandidate) : List NodeEvictionCandidate :=
  cs.filter (fun n => !n.m_noban)

def protectOutboundConnections (cs : List NodeEvictionCandidate) : List NodeEvictionCandidate :=
  cs.filter (fun n => n.m_conn_type == .inbound)

structure DisadvantagedNet where
  isLocal : Bool
  net : Network
  count : Nat
  deriving DecidableEq, Repr

def matchesNet (n : DisadvantagedNet) (c : NodeEvictionCandidate) : Bool :=
  if n.isLocal then c.m_is_local else c.m_network == n.net

def initDisadvantagedNets : List DisadvantagedNet :=
  [⟨false, .cjdns, 0⟩, ⟨false, .i2p, 0⟩, ⟨true, .netMax, 0⟩, ⟨false, .onion, 0⟩]

def protectByNetPassWithCost
    (nets : List DisadvantagedNet)
    (cs : List NodeEvictionCandidate)
    (numProtected maxProt perNet : Nat)
    (protAny : Bool) :
    List DisadvantagedNet × List NodeEvictionCandidate × Nat × Bool × EvictionCost :=
  match nets with
  | [] => ([], cs, numProtected, protAny, EvictionCost.zero)
  | n :: rest =>
    if n.count == 0 then
      let r := protectByNetPassWithCost rest cs numProtected maxProt perNet protAny
      (n :: r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)
    else
      let before := cs.length
      let step :=
        eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)
      let after := step.1.length
      if before > after then
        let delta := before - after
        let numProtected1 := numProtected + delta
        if numProtected1 >= maxProt then
          (n :: rest, step.1, numProtected1, true, step.2)
        else
          let n' := { n with count := n.count - delta }
          let r := protectByNetPassWithCost rest step.1 numProtected1 maxProt perNet true
          (n' :: r.1, r.2.1, r.2.2.1, r.2.2.2.1, EvictionCost.add step.2 r.2.2.2.2)
      else
        let r := protectByNetPassWithCost rest step.1 numProtected maxProt perNet protAny
        (n :: r.1, r.2.1, r.2.2.1, r.2.2.2.1, EvictionCost.add step.2 r.2.2.2.2)

def protectByNetLoopWithCost
    (fuel : Nat)
    (nets : List DisadvantagedNet)
    (cs : List NodeEvictionCandidate)
    (numProtected maxProt : Nat) :
    List NodeEvictionCandidate × Nat × EvictionCost :=
  match fuel with
  | 0 => (cs, numProtected, EvictionCost.zero)
  | fuel' + 1 =>
    if numProtected >= maxProt then
      (cs, numProtected, EvictionCost.zero)
    else
      let numNetworks := (nets.filter (fun n => n.count > 0)).length
      if numNetworks == 0 then
        (cs, numProtected, EvictionCost.zero)
      else
        let disadvToProtect := maxProt - numProtected
        let protectPerNet := max (disadvToProtect / numNetworks) 1
        let r := protectByNetPassWithCost nets cs numProtected maxProt protectPerNet false
        if !r.2.2.2.1 || r.2.2.1 >= maxProt then
          (r.2.1, r.2.2.1, r.2.2.2.2)
        else
          let r2 := protectByNetLoopWithCost fuel' r.1 r.2.1 r.2.2.1 maxProt
          (r2.1, r2.2.1, EvictionCost.add r.2.2.2.2 r2.2.2)

def protectEvictionCandidatesByRatioWithCost
    (cs : List NodeEvictionCandidate) :
    List NodeEvictionCandidate × EvictionCost :=
  let initialSize := cs.length
  let totalProtectSize := initialSize / 2
  let counted :=
    initDisadvantagedNets.map (fun n => { n with count := (cs.filter (matchesNet n)).length })
  let nets := mergeSort (fun a b => a.count < b.count) counted
  let maxProtectByNet := totalProtectSize / 2
  let lres := protectByNetLoopWithCost maxProtectByNet nets cs 0 maxProtectByNet
  let remainingToProtect := totalProtectSize - lres.2.1
  let ures :=
    eraseLastKElementsWithCost lres.1 reverseCompareNodeTimeConnected remainingToProtect
  let cInit : EvictionCost := ⟨0, 0, 4 * initialSize⟩
  (ures.1, EvictionCost.add cInit (EvictionCost.add lres.2.2 ures.2))

def protectEvictionCandidatesByRatio
    (cs : List NodeEvictionCandidate) : List NodeEvictionCandidate :=
  (protectEvictionCandidatesByRatioWithCost cs).1

def indexList {α : Type} : Nat → List α → List (α × Nat)
  | _, [] => []
  | i, x :: xs => (x, i) :: indexList (i + 1) xs

structure GroupSummary where
  netGroup : Nat
  count : Nat
  firstConnected : Int
  firstId : Int
  lastIdx : Nat
  deriving DecidableEq, Repr

def isBetterGroup (cand cur : GroupSummary) : Bool :=
  if cand.count != cur.count then cand.count > cur.count
  else if cand.firstConnected != cur.firstConnected then cand.firstConnected > cur.firstConnected
  else cand.lastIdx < cur.lastIdx

def pickBestGroup (cur : GroupSummary) : Option GroupSummary → GroupSummary
  | none => cur
  | some best => if isBetterGroup cur best then cur else best

def scanGroupsLoop (cur : GroupSummary) (best : Option GroupSummary) :
    List (NodeEvictionCandidate × Nat) → GroupSummary
  | [] => pickBestGroup cur best
  | (c, idx) :: rest =>
    if c.nKeyedNetGroup == cur.netGroup then
      scanGroupsLoop { cur with count := cur.count + 1, lastIdx := idx } best rest
    else
      let best' := some (pickBestGroup cur best)
      scanGroupsLoop ⟨c.nKeyedNetGroup, 1, c.m_connected, c.id, idx⟩ best' rest

def selectFromGroupsWithCost (v : List NodeEvictionCandidate) : Option Int × EvictionCost :=
  let indexed := indexList 0 v
  let sp := mergeSortWithCost (fun a b => a.1.nKeyedNetGroup < b.1.nKeyedNetGroup) indexed
  let cost : EvictionCost := ⟨1, sp.2, 2 * v.length⟩
  let res :=
    match sp.1 with
    | [] => none
    | (c, idx) :: rest =>
      some (scanGroupsLoop ⟨c.nKeyedNetGroup, 1, c.m_connected, c.id, idx⟩ none rest).firstId
  (res, cost)

def selectFromGroups (v : List NodeEvictionCandidate) : Option Int :=
  (selectFromGroupsWithCost v).1

def survivingAfterProtection (xs : List NodeEvictionCandidate) : List NodeEvictionCandidate :=
  let v := protectNoBanConnections xs
  let v := protectOutboundConnections v
  let v := eraseLastKElements v compareNetGroupKeyed PROTECT_NETGROUP_COUNT
  let v := eraseLastKElements v reverseCompareNodeMinPingTime PROTECT_MIN_PING_COUNT
  let v := eraseLastKElements v compareNodeTXTime PROTECT_TX_COUNT
  let v := eraseLastKElements v compareNodeBlockRelayOnlyTime PROTECT_BLOCK_RELAY_ONLY_COUNT
    (fun n => !n.m_relay_txs && n.fRelevantServices)
  let v := eraseLastKElements v compareNodeBlockTime PROTECT_BLOCK_COUNT
  protectEvictionCandidatesByRatio v

def applyPreferEvict (v : List NodeEvictionCandidate) : List NodeEvictionCandidate :=
  if v.any (fun n => n.prefer_evict) then v.filter (fun n => n.prefer_evict) else v

def selectNodeToEvictWithCost (xs : List NodeEvictionCandidate) : Option Int × EvictionCost :=
  let v1 := protectNoBanConnections xs
  let c1 : EvictionCost := ⟨0, 0, xs.length⟩
  let v2 := protectOutboundConnections v1
  let c2 : EvictionCost := ⟨0, 0, v1.length⟩
  let r3 := eraseLastKElementsWithCost v2 compareNetGroupKeyed PROTECT_NETGROUP_COUNT
  let r4 := eraseLastKElementsWithCost r3.1 reverseCompareNodeMinPingTime PROTECT_MIN_PING_COUNT
  let r5 := eraseLastKElementsWithCost r4.1 compareNodeTXTime PROTECT_TX_COUNT
  let r6 := eraseLastKElementsWithCost r5.1 compareNodeBlockRelayOnlyTime
    PROTECT_BLOCK_RELAY_ONLY_COUNT (fun n => !n.m_relay_txs && n.fRelevantServices)
  let r7 := eraseLastKElementsWithCost r6.1 compareNodeBlockTime PROTECT_BLOCK_COUNT
  let r8 := protectEvictionCandidatesByRatioWithCost r7.1
  let cProt :=
    EvictionCost.add c1 (EvictionCost.add c2 (EvictionCost.add r3.2
      (EvictionCost.add r4.2 (EvictionCost.add r5.2 (EvictionCost.add r6.2
        (EvictionCost.add r7.2 r8.2))))))
  if r8.1.isEmpty then
    (none, cProt)
  else
    let v9 := applyPreferEvict r8.1
    let c9 : EvictionCost := ⟨0, 0, 2 * r8.1.length⟩
    let r10 := selectFromGroupsWithCost v9
    (r10.1, EvictionCost.add cProt (EvictionCost.add c9 r10.2))

def selectNodeToEvict (xs : List NodeEvictionCandidate) : Option Int :=
  (selectNodeToEvictWithCost xs).1

def isBoundaryStrict
    (elements : List NodeEvictionCandidate)
    (cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool)
    (k : Nat) : Bool :=
  let sorted := mergeSort cmp elements
  let eraseSize := min k sorted.length
  let keepCount := sorted.length - eraseSize
  if keepCount == 0 || eraseSize == 0 then true
  else
    match sorted[keepCount - 1]?, sorted[keepCount]? with
    | some a, some b => cmp a b
    | _, _ => true

abbrev Sorter :=
  (NodeEvictionCandidate → NodeEvictionCandidate → Bool) →
    List NodeEvictionCandidate → List NodeEvictionCandidate

def sortedAdj (cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool) :
    List NodeEvictionCandidate → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => !cmp b a && sortedAdj cmp (b :: rest)

def msorter : Sorter := fun cmp xs => mergeSort cmp xs

def stdSorter : Sorter := fun cmp xs =>
  let s := StdSort.sort cmp xs
  if s.isPerm xs && sortedAdj cmp s then s else mergeSort cmp xs

def eraseLastKWith (srt : Sorter)
    (elements : List NodeEvictionCandidate)
    (cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool)
    (k : Nat)
    (pred : NodeEvictionCandidate → Bool := fun _ => true) :
    List NodeEvictionCandidate :=
  let sorted := srt cmp elements
  let keep := sorted.length - min k sorted.length
  sorted.take keep ++ (sorted.drop keep).filter (fun n => !pred n)

def protectByNetPassWith (srt : Sorter)
    (nets : List DisadvantagedNet)
    (cs : List NodeEvictionCandidate)
    (numProtected maxProt perNet : Nat)
    (protAny : Bool) :
    List DisadvantagedNet × List NodeEvictionCandidate × Nat × Bool :=
  match nets with
  | [] => ([], cs, numProtected, protAny)
  | n :: rest =>
    if n.count == 0 then
      let r := protectByNetPassWith srt rest cs numProtected maxProt perNet protAny
      (n :: r.1, r.2.1, r.2.2.1, r.2.2.2)
    else
      let before := cs.length
      let cs1 := eraseLastKWith srt cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)
      let after := cs1.length
      if before > after then
        let delta := before - after
        let numProtected1 := numProtected + delta
        if numProtected1 >= maxProt then
          (n :: rest, cs1, numProtected1, true)
        else
          let n' := { n with count := n.count - delta }
          let r := protectByNetPassWith srt rest cs1 numProtected1 maxProt perNet true
          (n' :: r.1, r.2.1, r.2.2.1, r.2.2.2)
      else
        let r := protectByNetPassWith srt rest cs1 numProtected maxProt perNet protAny
        (n :: r.1, r.2.1, r.2.2.1, r.2.2.2)

def protectByNetLoopWith (srt : Sorter)
    (fuel : Nat)
    (nets : List DisadvantagedNet)
    (cs : List NodeEvictionCandidate)
    (numProtected maxProt : Nat) :
    List NodeEvictionCandidate × Nat :=
  match fuel with
  | 0 => (cs, numProtected)
  | fuel' + 1 =>
    if numProtected >= maxProt then
      (cs, numProtected)
    else
      let numNetworks := (nets.filter (fun n => n.count > 0)).length
      if numNetworks == 0 then
        (cs, numProtected)
      else
        let disadvToProtect := maxProt - numProtected
        let protectPerNet := max (disadvToProtect / numNetworks) 1
        let r := protectByNetPassWith srt nets cs numProtected maxProt protectPerNet false
        if !r.2.2.2 || r.2.2.1 >= maxProt then
          (r.2.1, r.2.2.1)
        else
          protectByNetLoopWith srt fuel' r.1 r.2.1 r.2.2.1 maxProt

def protectRatioWith (srt : Sorter) (cs : List NodeEvictionCandidate) :
    List NodeEvictionCandidate :=
  let initialSize := cs.length
  let totalProtectSize := initialSize / 2
  let counted :=
    initDisadvantagedNets.map (fun n => { n with count := (cs.filter (matchesNet n)).length })
  let nets := mergeSort (fun a b => a.count < b.count) counted
  let maxProtectByNet := totalProtectSize / 2
  let lres := protectByNetLoopWith srt maxProtectByNet nets cs 0 maxProtectByNet
  let remainingToProtect := totalProtectSize - lres.2
  eraseLastKWith srt lres.1 reverseCompareNodeTimeConnected remainingToProtect

def survivingWith (srt : Sorter) (xs : List NodeEvictionCandidate) : List NodeEvictionCandidate :=
  let v := protectNoBanConnections xs
  let v := protectOutboundConnections v
  let v := eraseLastKWith srt v compareNetGroupKeyed PROTECT_NETGROUP_COUNT
  let v := eraseLastKWith srt v reverseCompareNodeMinPingTime PROTECT_MIN_PING_COUNT
  let v := eraseLastKWith srt v compareNodeTXTime PROTECT_TX_COUNT
  let v := eraseLastKWith srt v compareNodeBlockRelayOnlyTime PROTECT_BLOCK_RELAY_ONLY_COUNT
    (fun n => !n.m_relay_txs && n.fRelevantServices)
  let v := eraseLastKWith srt v compareNodeBlockTime PROTECT_BLOCK_COUNT
  protectRatioWith srt v

def selectWith (srt : Sorter) (xs : List NodeEvictionCandidate) : Option Int :=
  let v := survivingWith srt xs
  if v.isEmpty then none else selectFromGroups (applyPreferEvict v)

def decayPassesAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, r =>
    if r = 0 then 0
    else 1 + decayPassesAux fuel (r - max (r / DISADVANTAGED_NET_COUNT) 1)

def decayPasses (r : Nat) : Nat :=
  decayPassesAux r r

def maxDisadvantagedSorts (n : Nat) : Nat :=
  DISADVANTAGED_NET_COUNT * decayPasses (n / 4)

def maxEvictionSorts (n : Nat) : Nat :=
  FIXED_EVICTION_SORTS + maxDisadvantagedSorts n

def maxScanSlope (n : Nat) : Nat :=
  FIXED_SCAN_SLOPE + maxDisadvantagedSorts n

def countGroup (v : List NodeEvictionCandidate) (ng : Nat) : Nat :=
  (v.filter (fun c => c.nKeyedNetGroup == ng)).length

def maxComparisonsBound (n : Nat) : Nat :=
  maxEvictionSorts n * n * ceilLog2 n

def maxStepsBound (n : Nat) : Nat :=
  maxEvictionSorts n * n * ceilLog2 n + maxScanSlope n * n

end Eviction
