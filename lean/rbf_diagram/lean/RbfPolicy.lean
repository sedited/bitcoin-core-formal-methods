import Common.FeeFrac

open Common

namespace Mempool

def MAX_REPLACEMENT_CANDIDATES : Nat := 100

def MAX_CLUSTER_COUNT : Nat := 64

def MAX_CLUSTER_SIZE : Nat := 101000

def MAX_PACKAGE_COUNT : Nat := 25

def MAX_PACKAGE_WEIGHT : Nat := 404000

def WITNESS_SCALE_FACTOR : Int := 4

def mkFeeRate (nFeePaid virtualBytes : Int) : FeeFrac :=
  if virtualBytes > 0 then ⟨nFeePaid, virtualBytes⟩ else FeeFrac.empty

def mkFeeRatePerK (feePerK : Int) : FeeFrac :=
  ⟨feePerK, 1000⟩

def getFee (relayFee : FeeFrac) (virtualBytes : Int) : Int :=
  if relayFee.size ≤ 0 then 0 else relayFee.evalFeeUp virtualBytes

def paysForRBF (originalFees replacementFees replacementVsize : Int) (relayFee : FeeFrac) : Bool :=
  decide (originalFees ≤ replacementFees) &&
  decide (getFee relayFee replacementVsize ≤ replacementFees - originalFees)

inductive PaysErr where
  | lessFees
  | notEnoughAdditional
  deriving DecidableEq, Repr, BEq

def paysForRBFError (originalFees replacementFees replacementVsize : Int) (relayFee : FeeFrac) :
    Option PaysErr :=
  if replacementFees < originalFees then some .lessFees
  else if replacementFees - originalFees < getFee relayFee replacementVsize then some .notEnoughAdditional
  else none

def entriesAndTxidsDisjoint (ancestors directConflicts : List Nat) : Bool :=
  ancestors.all (fun a => !directConflicts.contains a)

structure OutPoint where
  txid : Nat
  n : Nat
  deriving DecidableEq, Repr, BEq

structure Tx where
  id : Nat
  ins : List OutPoint
  nOut : Nat
  fee : Int
  vsize : Int
  weight : Int
  deriving DecidableEq, Repr, BEq

structure Config where
  minRelayFee : FeeFrac
  incrementalRelayFee : FeeFrac
  mempoolMinFee : FeeFrac
  clusterCount : Nat
  clusterSizeVbytes : Int
  deriving DecidableEq, Repr, BEq

structure Env where
  cfg : Config
  confirmed : List OutPoint
  deriving DecidableEq, Repr, BEq

abbrev Diagram := List FeeFrac × List FeeFrac

abbrev Tape := List Diagram

inductive TxResult where
  | unset
  | consensus
  | missingInputs
  | conflict
  | mempoolPolicy
  | reconsiderable
  deriving DecidableEq, Repr, BEq

structure TxState where
  result : TxResult
  reason : String
  pays : Option PaysErr
  deriving DecidableEq, Repr, BEq

def TxState.valid : TxState := ⟨.unset, "", none⟩

def TxState.invalid (r : TxResult) (reason : String) : TxState := ⟨r, reason, none⟩

inductive ResultType where
  | valid
  | invalid
  | mempoolEntry
  deriving DecidableEq, Repr, BEq

structure AcceptResult where
  rtype : ResultType
  state : TxState
  replaced : List Nat
  deriving DecidableEq, Repr, BEq

def AcceptResult.fail (st : TxState) : AcceptResult := ⟨.invalid, st, []⟩

def AcceptResult.ok (replaced : List Nat) : AcceptResult := ⟨.valid, TxState.valid, replaced⟩

def AcceptResult.inPool : AcceptResult := ⟨.mempoolEntry, TxState.valid, []⟩

inductive PkgResult where
  | unset
  | policy
  | tx
  deriving DecidableEq, Repr, BEq

structure PkgState where
  result : PkgResult
  reason : String
  pays : Option PaysErr
  deriving DecidableEq, Repr, BEq

def PkgState.valid : PkgState := ⟨.unset, "", none⟩

def PkgState.invalid (r : PkgResult) (reason : String) : PkgState := ⟨r, reason, none⟩


def Tx.spendsFrom (t : Tx) (pid : Nat) : Bool :=
  t.ins.any (fun o => o.txid == pid)

def Tx.spendsAny (t : Tx) (os : List OutPoint) : Bool :=
  t.ins.any (fun o => os.contains o)

def ids (txs : List Tx) : List Nat := txs.map (·.id)

def inPool (pool : List Tx) (i : Nat) : Bool := pool.any (·.id == i)

def without (pool : List Tx) (gone : List Nat) : List Tx :=
  pool.filter (fun t => !gone.contains t.id)

def sumFee (txs : List Tx) : Int := txs.foldl (fun a t => a + t.fee) 0

def sumVsize (txs : List Tx) : Int := txs.foldl (fun a t => a + t.vsize) 0

def sumWeight (txs : List Tx) : Int := txs.foldl (fun a t => a + t.weight) 0

def parentIds (g : List Tx) (i : Nat) : List Nat :=
  match g.find? (·.id == i) with
  | some t => ids (g.filter (fun p => t.spendsFrom p.id))
  | none => []

def childIds (g : List Tx) (i : Nat) : List Nat :=
  ids (g.filter (fun c => c.spendsFrom i))

def expandOnce (step : Nat → List Nat) (s : List Nat) : List Nat :=
  (s ++ s.flatMap step).eraseDups

def fixReach (step : Nat → List Nat) : Nat → List Nat → List Nat
  | 0, s => s
  | k + 1, s =>
    let s' := expandOnce step s
    if s'.length == s.length then s else fixReach step k s'

def reach (g : List Tx) (step : Nat → List Nat) (start : List Nat) : List Nat :=
  fixReach step (g.length + 1) start.eraseDups

def descendants (g : List Tx) (start : List Nat) : List Nat :=
  reach g (childIds g) start

def ancestors (g : List Tx) (start : List Nat) : List Nat :=
  reach g (parentIds g) start

def component (g : List Tx) (i : Nat) : List Nat :=
  reach g (fun j => parentIds g j ++ childIds g j) [i]

def componentRep (g : List Tx) (i : Nat) : Nat :=
  (component g i).foldl min i

def countDistinctClusters (g : List Tx) (xs : List Nat) : Nat :=
  (xs.map (componentRep g)).eraseDups.length

def withinClusterLimits (cfg : Config) (g : List Tx) : Bool :=
  g.all (fun t =>
    let c := component g t.id
    decide (c.length ≤ cfg.clusterCount) &&
    decide (sumWeight (g.filter (fun u => c.contains u.id)) ≤ cfg.clusterSizeVbytes * WITNESS_SCALE_FACTOR))

def directConflicts (pool : List Tx) (t : Tx) : List Nat :=
  ids (pool.filter (fun p => t.ins.any (fun o => p.ins.contains o)))

def inputsAvailable (env : Env) (view : List Tx) (t : Tx) : Bool :=
  t.ins.all (fun o => env.confirmed.contains o || view.any (fun p => p.id == o.txid && decide (o.n < p.nOut)))

def checkFeeRate (cfg : Config) (vsize fee : Int) : Option TxState :=
  let mempoolRejectFee := getFee cfg.mempoolMinFee vsize
  if 0 < mempoolRejectFee ∧ fee < mempoolRejectFee then
    some (TxState.invalid .reconsiderable "mempool min fee not met")
  else if fee < getFee cfg.minRelayFee vsize then
    some (TxState.invalid .reconsiderable "min relay fee not met")
  else none

def diagramCheck (tape : Tape) : Bool × Tape :=
  match tape with
  | (o, n) :: rest => (improvesFeerateDiagram o n, rest)
  | [] => (improvesFeerateDiagram [] [], [])

structure PreOk where
  conflicts : List Nat
  parents : List Nat
  deriving DecidableEq, Repr, BEq

def preChecks (env : Env) (pool view : List Tx) (packageFeerates : Bool) (t : Tx) : Except TxState PreOk :=
  if inPool pool t.id then .error (TxState.invalid .conflict "txn-already-in-mempool")
  else if !inputsAvailable env view t then .error (TxState.invalid .missingInputs "bad-txns-inputs-missingorspent")
  else match (if packageFeerates then none else checkFeeRate env.cfg t.vsize t.fee) with
    | some st => .error st
    | none => .ok ⟨directConflicts pool t, ids (pool.filter (fun p => t.spendsFrom p.id))⟩


def replacementChecks (env : Env) (pool : List Tx) (tape : Tape) (t : Tx) (conflicts : List Nat) :
    Except TxState (List Nat) × Tape :=
  if countDistinctClusters pool conflicts > MAX_REPLACEMENT_CANDIDATES then
    (.error (TxState.invalid .mempoolPolicy "too many potential replacements"), tape)
  else
    let all := descendants pool conflicts
    let conflictingFees := sumFee (pool.filter (fun p => all.contains p.id))
    match paysForRBFError conflictingFees t.fee t.vsize env.cfg.incrementalRelayFee with
    | some e => (.error ⟨.reconsiderable, "insufficient fee", some e⟩, tape)
    | none =>
      if !withinClusterLimits env.cfg (without pool all ++ [t]) then
        (.error (TxState.invalid .mempoolPolicy "too-large-cluster"), tape)
      else
        let r := diagramCheck tape
        if !r.1 then (.error (TxState.invalid .reconsiderable "replacement-failed"), r.2)
        else (.ok all, r.2)

structure SingleOut where
  result : AcceptResult
  pool : List Tx
  tape : Tape
  deriving DecidableEq, Repr, BEq

def rbfStage (env : Env) (pool : List Tx) (tape : Tape) (t : Tx) (pre : PreOk) :
    Except TxState (List Nat) × Tape :=
  if pre.conflicts.isEmpty then (.ok [], tape) else replacementChecks env pool tape t pre.conflicts

def acceptAfterPreChecks (env : Env) (pool : List Tx) (tape : Tape) (t : Tx) (pre : PreOk) : SingleOut :=
  let rr := rbfStage env pool tape t pre
  match rr.1 with
  | .error st => ⟨.fail st, pool, rr.2⟩
  | .ok all =>
    if !withinClusterLimits env.cfg (without pool all ++ [t]) then
      ⟨.fail (TxState.invalid .mempoolPolicy "too-large-cluster"), pool, rr.2⟩
    else if !pre.conflicts.isEmpty && !entriesAndTxidsDisjoint (ancestors pool pre.parents) pre.conflicts then
      ⟨.fail (TxState.invalid .consensus "bad-txns-spends-conflicting-tx"), pool, rr.2⟩
    else
      ⟨.ok all, without pool all ++ [t], rr.2⟩

def acceptSingle (env : Env) (pool : List Tx) (tape : Tape) (t : Tx) : SingleOut :=
  match preChecks env pool pool false t with
  | .error st => ⟨.fail st, pool, tape⟩
  | .ok pre => acceptAfterPreChecks env pool tape t pre

def isChildWithParents (pkg : List Tx) : Bool :=
  match pkg.getLast? with
  | none => false
  | some c => decide (2 ≤ pkg.length) && pkg.dropLast.all (fun p => c.spendsFrom p.id)

def isTopoSorted : List Tx → Bool
  | [] => true
  | t :: rest => !(t :: rest).any (fun u => t.spendsFrom u.id) && isTopoSorted rest

def isConsistentFrom (seen : List OutPoint) : List Tx → Bool
  | [] => true
  | t :: rest => !t.ins.isEmpty && !t.spendsAny seen && isConsistentFrom (seen ++ t.ins) rest

def isWellFormedPackage (pkg : List Tx) : Option PkgState :=
  if pkg.length > MAX_PACKAGE_COUNT then some (PkgState.invalid .policy "package-too-many-transactions")
  else if pkg.length > 1 ∧ sumWeight pkg > MAX_PACKAGE_WEIGHT then
    some (PkgState.invalid .policy "package-too-large")
  else if (ids pkg).eraseDups.length != pkg.length then
    some (PkgState.invalid .policy "package-contains-duplicates")
  else if !isTopoSorted pkg then some (PkgState.invalid .policy "package-not-sorted")
  else if !isConsistentFrom [] pkg then some (PkgState.invalid .policy "conflict-in-package")
  else none

def preChecksAll (env : Env) (pool : List Tx) : List Tx → List Tx → Except (Nat × TxState) (List PreOk)
  | [], _ => .ok []
  | t :: rest, done =>
    match preChecks env pool (pool ++ done) true t with
    | .error st => .error (t.id, st)
    | .ok p =>
      match preChecksAll env pool rest (done ++ [t]) with
      | .error e => .error e
      | .ok ps => .ok (p :: ps)

def packageRbfChecks (env : Env) (pool : List Tx) (tape : Tape) (txns : List Tx) (pres : List PreOk) :
    Except PkgState (List Nat) × Tape :=
  if txns.length != 2 || !isChildWithParents txns then
    (.error (PkgState.invalid .policy "package RBF failed: package must be 1-parent-1-child"), tape)
  else if pres.any (fun p => !p.parents.isEmpty) then
    (.error (PkgState.invalid .policy "package RBF failed: new transaction cannot have mempool ancestors"), tape)
  else
    let direct := (pres.flatMap (·.conflicts)).eraseDups
    if countDistinctClusters pool direct > MAX_REPLACEMENT_CANDIDATES then
      (.error (PkgState.invalid .policy "package RBF failed: too many potential replacements"), tape)
    else
      let all := descendants pool direct
      let conflictingFees := sumFee (pool.filter (fun p => all.contains p.id))
      let totalFee := sumFee txns
      let totalVsize := sumVsize txns
      match paysForRBFError conflictingFees totalFee totalVsize env.cfg.incrementalRelayFee with
      | some e => (.error ⟨.policy, "package RBF failed: insufficient anti-DoS fees", some e⟩, tape)
      | none =>
        let parent := txns.headD ⟨0, [], 0, 0, 0, 0⟩
        if feeRateCompare (mkFeeRate totalFee totalVsize) (mkFeeRate parent.fee parent.vsize) != .gt then
          (.error (PkgState.invalid .policy
            "package RBF failed: package feerate is less than or equal to parent feerate"), tape)
        else if !withinClusterLimits env.cfg (without pool all ++ txns) then
          (.error (PkgState.invalid .policy "too-large-cluster"), tape)
        else
          let r := diagramCheck tape
          if !r.1 then
            (.error (PkgState.invalid .policy
              "package RBF failed: insufficient feerate: does not improve feerate diagram"), r.2)
          else (.ok all, r.2)

structure PackageOut where
  state : PkgState
  results : List (Nat × AcceptResult)
  pool : List Tx
  tape : Tape
  deriving DecidableEq, Repr, BEq

def successResults (all : List Nat) (txns : List Tx) : List (Nat × AcceptResult) :=
  match txns with
  | [] => []
  | t :: rest => (t.id, .ok all) :: rest.map (fun u => (u.id, .ok []))

def acceptMultiple (env : Env) (pool : List Tx) (tape : Tape) (txns : List Tx) : PackageOut :=
  match isWellFormedPackage txns with
  | some st => ⟨st, [], pool, tape⟩
  | none =>
    match preChecksAll env pool txns [] with
    | .error (i, st) => ⟨PkgState.invalid .tx "transaction failed", [(i, .fail st)], pool, tape⟩
    | .ok pres =>
      let lastId := (txns.getLast?.map (·.id)).getD 0
      match checkFeeRate env.cfg (sumVsize txns) (sumFee txns) with
      | some st => ⟨PkgState.invalid .tx "transaction failed", [(lastId, .fail st)], pool, tape⟩
      | none =>
        let rr := if pres.any (fun p => !p.conflicts.isEmpty) then packageRbfChecks env pool tape txns pres
          else (.ok [], tape)
        match rr.1 with
        | .error st => ⟨st, [], pool, rr.2⟩
        | .ok all =>
          if !withinClusterLimits env.cfg (without pool all ++ txns) then
            ⟨PkgState.invalid .policy "too-large-cluster", [], pool, rr.2⟩
          else ⟨PkgState.valid, successResults all txns, without pool all ++ txns, rr.2⟩

def acceptSubPackage (env : Env) (pool : List Tx) (tape : Tape) (txns : List Tx) : PackageOut :=
  match txns with
  | [t] =>
    let o := acceptSingle env pool tape t
    let st := if o.result.rtype == .valid then PkgState.valid else PkgState.invalid .tx "transaction failed"
    ⟨st, [(t.id, o.result)], o.pool, o.tape⟩
  | _ => acceptMultiple env pool tape txns

structure IndivState where
  pool : List Tx
  tape : Tape
  final : List (Nat × AcceptResult)
  nonfinal : List (Nat × AcceptResult)
  quit : Bool
  eval : List Tx
  deriving DecidableEq, Repr, BEq

def individualStep (env : Env) (pkgLen : Nat) (s : IndivState) (t : Tx) : IndivState :=
  if inPool s.pool t.id then { s with final := s.final ++ [(t.id, .inPool)] }
  else
    let o := acceptSingle env s.pool s.tape t
    if o.result.rtype == .valid then
      { s with pool := o.pool, tape := o.tape, final := s.final ++ [(t.id, o.result)] }
    else if pkgLen == 1 ||
        (o.result.state.result != .reconsiderable && o.result.state.result != .missingInputs) then
      { s with tape := o.tape, quit := true, nonfinal := s.nonfinal ++ [(t.id, o.result)] }
    else
      { s with tape := o.tape, nonfinal := s.nonfinal ++ [(t.id, o.result)], eval := s.eval ++ [t] }

def lookupResult (i : Nat) (rs : List (Nat × AcceptResult)) : Option AcceptResult :=
  (rs.find? (·.1 == i)).map (·.2)

def acceptPackage (env : Env) (pool : List Tx) (tape : Tape) (pkg : List Tx) : PackageOut :=
  match isWellFormedPackage pkg with
  | some st => ⟨st, [], pool, tape⟩
  | none =>
    if pkg.length > 1 && !isChildWithParents pkg then
      ⟨PkgState.invalid .policy "package-not-child-with-parents", [], pool, tape⟩
    else
      let s := pkg.foldl (individualStep env pkg.length) ⟨pool, tape, [], [], false, []⟩
      let multi : PackageOut :=
        if s.quit || s.eval.isEmpty then
          ⟨if s.quit then PkgState.invalid .tx "transaction failed" else PkgState.valid, [], s.pool, s.tape⟩
        else acceptSubPackage env s.pool s.tape s.eval
      let finalResult (t : Tx) : Option (Bool × AcceptResult) :=
        match lookupResult t.id multi.results with
        | some r =>
          if r.rtype == .valid && !inPool multi.pool t.id then
            some (true, .fail (TxState.invalid .reconsiderable "mempool full"))
          else some (false, r)
        | none =>
          match lookupResult t.id s.final with
          | some r =>
            if !inPool multi.pool t.id then some (true, .fail (TxState.invalid .mempoolPolicy "mempool full"))
            else some (false, r)
          | none => (lookupResult t.id s.nonfinal).map (fun r => (false, r))
      let finals := pkg.filterMap (fun t => (finalResult t).map (fun r => (t.id, r)))
      let state := if finals.any (·.2.1) then PkgState.invalid .tx "transaction failed" else multi.state
      ⟨state, finals.map (fun r => (r.1, r.2.2)), multi.pool, multi.tape⟩

end Mempool
