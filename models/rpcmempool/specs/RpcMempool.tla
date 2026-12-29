---- MODULE RpcMempool ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, FeeFrac, Util

CONSTANTS Mode, Mut

ASSUME Mode \in {"core", "cpfp", "topo"}
ASSUME Mut \in {
  "none",
  "testaccept_mutates_mp",
  "ignore_maxfeerate",
  "ignore_maxburn",
  "skip_topo_check",
  "bcast_rejected_tx",
  "skip_partial_bcast",
  "expire_leaks_unbroadcast",
  "fix_submitpkg_unbroadcast",
  "fix_abort_no_bcast",
  "stall_ack",
  "stall_expiry"
}

CoreTxs == {"p1", "p2", "c", "p1_alt"}
CpfpTxs == {"p1", "p_low", "c_cpfp", "c_hi", "c_burn"}
TopoTxs == {"p1", "p2_dep", "c_dep", "p1_alt", "c_conf"}
AllTxs == CoreTxs \cup CpfpTxs \cup TopoTxs

ActiveTxs ==
  CASE Mode = "core" -> CoreTxs
    [] Mode = "cpfp" -> CpfpTxs
    [] OTHER -> TopoTxs

TxIn == [t \in AllTxs |->
  CASE t = "p1" -> {"f1"}
    [] t = "p2" -> {"f2"}
    [] t = "c" -> {"p1_0", "p2_0"}
    [] t = "p1_alt" -> {"f1"}
    [] t = "p_low" -> {"f3"}
    [] t = "c_cpfp" -> {"pl_0"}
    [] t = "c_hi" -> {"p1_1"}
    [] t = "c_burn" -> {"p1_2"}
    [] t = "p2_dep" -> {"p1_1"}
    [] t = "c_dep" -> {"p1_0", "p2d_0"}
    [] OTHER -> {"p1_0", "p1a_0"}]

TxOut == [t \in AllTxs |->
  CASE t = "p1" -> {"p1_0", "p1_1", "p1_2"}
    [] t = "p2" -> {"p2_0"}
    [] t = "c" -> {"c_0"}
    [] t = "p1_alt" -> {"p1a_0"}
    [] t = "p_low" -> {"pl_0"}
    [] t = "c_cpfp" -> {"cc_0"}
    [] t = "c_hi" -> {"chi_0"}
    [] t = "c_burn" -> {"cb_0"}
    [] t = "p2_dep" -> {"p2d_0"}
    [] t = "c_dep" -> {"cd_0"}
    [] OTHER -> {"cconf_0"}]

TxVSize == [t \in AllTxs |->
  CASE t = "p1" -> 182
    [] t = "c" -> 137
    [] t = "c_burn" -> 108
    [] t = "c_dep" -> 137
    [] t = "c_conf" -> 137
    [] OTHER -> 96]

TxFee == [t \in AllTxs |->
  CASE t = "p1" -> 200
    [] t = "p2" -> 200
    [] t = "c" -> 400
    [] t = "p1_alt" -> 200
    [] t = "p_low" -> 0
    [] t = "c_cpfp" -> 500
    [] t = "c_hi" -> 50000
    [] t = "c_burn" -> 200
    [] t = "p2_dep" -> 200
    [] t = "c_dep" -> 400
    [] OTHER -> 400]

TxBurn == [t \in AllTxs |-> IF t = "c_burn" THEN 1000 ELSE 0]

MinRelayFeePerK == 100
CapFeePerK == 10000
BurnAllowAmt == 10000

AllParentsOf(t) == {p \in AllTxs : TxOut[p] \cap TxIn[t] # {}}

DirectDeps(P) == {<<a, b>> \in P \X P : TxOut[a] \cap TxIn[b] # {}}

DepsOf(P) ==
  LET d1 == DirectDeps(P)
  IN d1 \cup {<<a, c>> \in P \X P : \E b \in P : <<a, b>> \in d1 /\ <<b, c>> \in d1}

BelowMinFee(t) == FRLt(TxFee[t], TxVSize[t], MinRelayFeePerK, 1000)

ExceedsCap(t) == FRGt(TxFee[t], TxVSize[t], CapFeePerK, 1000)

FeeCapViolated(t, mf) ==
  mf = "cap" /\ Mut # "ignore_maxfeerate" /\ ExceedsCap(t)

BurnViolated(t, mb) ==
  mb = "zero" /\ Mut # "ignore_maxburn" /\ TxBurn[t] > 0

BurnCapOf(mb) == IF mb = "allow" THEN BurnAllowAmt ELSE 0

HasDup(seq) == \E i, j \in 1..Len(seq) : i # j /\ seq[i] = seq[j]

IsTopoSorted(seq) ==
  ~\E i, j \in 1..Len(seq) : i <= j /\ TxOut[seq[j]] \cap TxIn[seq[i]] # {}

IsConsistent(seq) ==
  ~\E i, j \in 1..Len(seq) : i # j /\ TxIn[seq[i]] \cap TxIn[seq[j]] # {}

IsChildWithParents(seq) ==
  /\ Len(seq) >= 2
  /\ \A i \in 1..(Len(seq) - 1) : TxOut[seq[i]] \cap TxIn[seq[Len(seq)]] # {}

IsChildWithParentsTree(seq) ==
  /\ IsChildWithParents(seq)
  /\ \A i, j \in 1..(Len(seq) - 1) : TxOut[seq[j]] \cap TxIn[seq[i]] = {}

PkgWellFormedErr(seq) ==
  IF HasDup(seq) THEN "dup"
  ELSE IF ~IsTopoSorted(seq) THEN "unsorted"
  ELSE IF ~IsConsistent(seq) THEN "conflict"
  ELSE "ok"

AllParentsIn(t, P) == AllParentsOf(t) \subseteq P

HasConflictIn(t, P) == \E u \in P : u # t /\ TxIn[u] \cap TxIn[t] # {}

CanAcceptSolo(t, P, mf) ==
  /\ AllParentsIn(t, P)
  /\ ~HasConflictIn(t, P)
  /\ ~BelowMinFee(t)
  /\ ~FeeCapViolated(t, mf)

SoloFailReconsiderable(t, P, mf) ==
  /\ ~HasConflictIn(t, P)
  /\ (IF ~AllParentsIn(t, P) THEN TRUE ELSE BelowMinFee(t))
  /\ ~FeeCapViolated(t, mf)

RECURSIVE SubPkgCheck(_, _, _, _)
SubPkgCheck(seq, i, simMp, mf) ==
  IF i > Len(seq) THEN TRUE
  ELSE LET t == seq[i]
       IN IF AllParentsIn(t, simMp) /\ ~HasConflictIn(t, simMp) /\ ~FeeCapViolated(t, mf)
          THEN SubPkgCheck(seq, i + 1, simMp \cup {t}, mf)
          ELSE FALSE

CanAcceptSubPkg(seq, P, mf) ==
  LET S == Range(seq)
  IN /\ SubPkgCheck(seq, 1, P, mf)
     /\ FRGe(SumOf(S, TxFee), SumOf(S, TxVSize), MinRelayFeePerK, 1000)

RECURSIVE TryPkgLoop(_, _, _, _, _, _)
TryPkgLoop(pkg, i, curMp, mf, defer, hadFail) ==
  IF i > Len(pkg) THEN [mp |-> curMp, defer |-> defer, hadFail |-> hadFail]
  ELSE LET t == pkg[i]
       IN IF t \in curMp THEN TryPkgLoop(pkg, i + 1, curMp, mf, defer, hadFail)
          ELSE IF CanAcceptSolo(t, curMp, mf) THEN
            TryPkgLoop(pkg, i + 1, curMp \cup {t}, mf, defer, hadFail)
          ELSE IF Len(pkg) > 1 /\ SoloFailReconsiderable(t, curMp, mf) THEN
            TryPkgLoop(pkg, i + 1, curMp, mf, Append(defer, t), hadFail)
          ELSE
            TryPkgLoop(pkg, i + 1, curMp, mf, defer, TRUE)

EvalSubmitPkg(pkg, P, mf) ==
  LET pass1 == TryPkgLoop(pkg, 1, P, mf, <<>>, FALSE)
  IN IF ~pass1.hadFail /\ pass1.defer # <<>> THEN
       IF CanAcceptSubPkg(pass1.defer, pass1.mp, mf) THEN
         [mp |-> pass1.mp \cup Range(pass1.defer), res |-> "ok"]
       ELSE
         [mp |-> pass1.mp, res |-> IF Range(pkg) \cap pass1.mp # {} THEN "partial" ELSE "err_tx"]
     ELSE IF pass1.hadFail THEN
       [mp |-> pass1.mp, res |-> IF Range(pkg) \cap pass1.mp # {} THEN "partial" ELSE "err_tx"]
     ELSE
       [mp |-> pass1.mp, res |-> "ok"]

RECURSIVE TestAcceptLoop(_, _, _, _, _)
TestAcceptLoop(pkg, i, baseMp, simMp, mf) ==
  IF i > Len(pkg) THEN TRUE
  ELSE LET t == pkg[i]
       IN IF t \in baseMp \/ ~AllParentsIn(t, simMp) \/ HasConflictIn(t, baseMp) \/ BelowMinFee(t) \/ FeeCapViolated(t, mf)
          THEN FALSE
          ELSE TestAcceptLoop(pkg, i + 1, baseMp, simMp \cup {t}, mf)

EvalTestAccept(pkg, P, mf) ==
  IF Len(pkg) = 1 THEN
    LET t == pkg[1]
    IN IF t \in P \/ ~CanAcceptSolo(t, P, mf) THEN "test_fail" ELSE "test_ok"
  ELSE IF PkgWellFormedErr(pkg) # "ok" THEN "test_pkg_err"
  ELSE IF TestAcceptLoop(pkg, 1, P, P, mf) THEN "test_ok"
  ELSE "test_fail"

MakeInfo(P, U) ==
  [size |-> Cardinality(P),
   bytes |-> SumOf(P, TxVSize),
   totalFee |-> SumOf(P, TxFee),
   unbroadcastCount |-> Cardinality(U)]

SymDiff(A, B) == (A \ B) \cup (B \ A)

VARIABLES
  mp,
  unbroadcast,
  bcastSet,
  rpcKind,
  rpcRes,
  rpcMaxFee,
  rpcMaxBurn,
  rpcTopoOk,
  rpcAdded,
  rpcDelta,
  infoSnap

vars == <<mp, unbroadcast, bcastSet, rpcKind, rpcRes, rpcMaxFee, rpcMaxBurn, rpcTopoOk, rpcAdded, rpcDelta, infoSnap>>

MP == INSTANCE Mempool_If WITH
  Txs <- ActiveTxs,
  In <- [t \in ActiveTxs |-> TxIn[t]],
  Out <- [t \in ActiveTxs |-> TxOut[t]],
  Truc <- {},
  Size <- [t \in ActiveTxs |-> TxVSize[t]],
  MaxCluster <- 64,
  MaxPool <- 20,
  MaxBytes <- 0,
  TrucMax <- 10000,
  TrucChildMax <- 1000,
  absMp <- mp,
  absDeps <- DepsOf(mp),
  absDelta <- [t \in ActiveTxs |-> 0],
  absMinFee <- <<MinRelayFeePerK, 1000>>

Init ==
  /\ mp = {}
  /\ unbroadcast = {}
  /\ bcastSet = {}
  /\ rpcKind = "none"
  /\ rpcRes = "none"
  /\ rpcMaxFee = "none"
  /\ rpcMaxBurn = "none"
  /\ rpcTopoOk = TRUE
  /\ rpcAdded = {}
  /\ rpcDelta = {}
  /\ infoSnap = MakeInfo({}, {})

RpcKinds == {"none", "sendraw", "testaccept", "submitpkg", "ack", "expire"}
RpcResults == {"none", "ok", "partial", "err_burn", "err_topo", "err_conflict", "err_maxfee", "err_missing", "err_tx", "test_ok", "test_fail", "test_pkg_err"}
MaxFeeOpts == {"none", "cap", "zero"}
MaxBurnOpts == {"none", "zero", "allow"}

TypeOK ==
  /\ mp \subseteq ActiveTxs
  /\ unbroadcast \subseteq ActiveTxs
  /\ bcastSet \subseteq ActiveTxs
  /\ rpcKind \in RpcKinds
  /\ rpcRes \in RpcResults
  /\ rpcMaxFee \in MaxFeeOpts
  /\ rpcMaxBurn \in MaxBurnOpts
  /\ rpcTopoOk \in BOOLEAN
  /\ rpcAdded \subseteq ActiveTxs
  /\ rpcDelta \subseteq ActiveTxs
  /\ infoSnap.size \in 0..Cardinality(ActiveTxs)
  /\ infoSnap.bytes \in Nat
  /\ infoSnap.totalFee \in Nat
  /\ infoSnap.unbroadcastCount \in 0..Cardinality(ActiveTxs)

SendRawTx(t, mf, mb) ==
  /\ t \in ActiveTxs
  /\ mf \in {"cap", "zero"}
  /\ mb \in {"zero", "allow"}
  /\ rpcKind' = "sendraw"
  /\ rpcMaxFee' = mf
  /\ rpcMaxBurn' = mb
  /\ rpcTopoOk' = TRUE
  /\ IF BurnViolated(t, mb) THEN
       /\ mp' = mp
       /\ unbroadcast' = unbroadcast
       /\ bcastSet' = {}
       /\ rpcRes' = "err_burn"
     ELSE IF t \in mp THEN
       /\ mp' = mp
       /\ unbroadcast' = unbroadcast
       /\ bcastSet' = {t}
       /\ rpcRes' = "ok"
     ELSE IF ~AllParentsIn(t, mp) THEN
       /\ mp' = mp
       /\ unbroadcast' = unbroadcast
       /\ bcastSet' = {}
       /\ rpcRes' = "err_missing"
     ELSE IF HasConflictIn(t, mp) \/ BelowMinFee(t) THEN
       /\ mp' = mp
       /\ unbroadcast' = unbroadcast
       /\ bcastSet' = {}
       /\ rpcRes' = "err_tx"
     ELSE IF FeeCapViolated(t, mf) THEN
       /\ mp' = mp
       /\ unbroadcast' = unbroadcast
       /\ bcastSet' = {}
       /\ rpcRes' = "err_maxfee"
     ELSE
       /\ mp' = mp \cup {t}
       /\ unbroadcast' = unbroadcast \cup {t}
       /\ bcastSet' = {t}
       /\ rpcRes' = "ok"
  /\ rpcAdded' = mp' \ mp
  /\ rpcDelta' = SymDiff(mp, mp')
  /\ infoSnap' = MakeInfo(mp', unbroadcast')

SubmitPackage(pkg, mf, mb) ==
  /\ Len(pkg) >= 1
  /\ Range(pkg) \subseteq ActiveTxs
  /\ mf \in {"cap", "zero"}
  /\ mb \in {"zero", "allow"}
  /\ LET topoOk == Len(pkg) = 1 \/ IsChildWithParentsTree(pkg)
         burnFail == \E i \in 1..Len(pkg) : BurnViolated(pkg[i], mb)
     IN /\ rpcKind' = "submitpkg"
        /\ rpcMaxFee' = mf
        /\ rpcMaxBurn' = mb
        /\ rpcTopoOk' = topoOk
        /\ IF burnFail THEN
             /\ mp' = mp
             /\ unbroadcast' = unbroadcast
             /\ bcastSet' = {}
             /\ rpcRes' = "err_burn"
           ELSE IF ~topoOk /\ Mut # "skip_topo_check" THEN
             /\ mp' = mp
             /\ unbroadcast' = unbroadcast
             /\ bcastSet' = {}
             /\ rpcRes' = "err_topo"
           ELSE IF PkgWellFormedErr(pkg) = "conflict" THEN
             /\ mp' = mp
             /\ unbroadcast' = unbroadcast
             /\ bcastSet' = IF Mut = "fix_abort_no_bcast" THEN {} ELSE Range(pkg) \cap mp
             /\ rpcRes' = "err_conflict"
           ELSE IF PkgWellFormedErr(pkg) # "ok" THEN
             /\ mp' = mp
             /\ unbroadcast' = unbroadcast
             /\ bcastSet' = {}
             /\ rpcRes' = "err_topo"
           ELSE
             LET ev == EvalSubmitPkg(pkg, mp, mf)
                 added == ev.mp \ mp
                 inPkgMp == Range(pkg) \cap ev.mp
             IN /\ mp' = ev.mp
                /\ unbroadcast' = IF Mut = "fix_submitpkg_unbroadcast" THEN unbroadcast \cup added ELSE unbroadcast
                /\ bcastSet' =
                     IF Mut = "bcast_rejected_tx" THEN Range(pkg)
                     ELSE IF Mut = "skip_partial_bcast" /\ ev.res = "partial" THEN {}
                     ELSE inPkgMp
                /\ rpcRes' = ev.res
        /\ rpcAdded' = mp' \ mp
        /\ rpcDelta' = SymDiff(mp, mp')
        /\ infoSnap' = MakeInfo(mp', unbroadcast')

TestMempoolAccept(pkg, mf) ==
  /\ Len(pkg) >= 1
  /\ Range(pkg) \subseteq ActiveTxs
  /\ mf \in {"cap", "zero"}
  /\ LET res == EvalTestAccept(pkg, mp, mf)
     IN /\ rpcKind' = "testaccept"
        /\ rpcMaxFee' = mf
        /\ rpcMaxBurn' = "none"
        /\ rpcTopoOk' = TRUE
        /\ rpcRes' = res
        /\ mp' = IF Mut = "testaccept_mutates_mp" /\ res = "test_ok" THEN mp \cup Range(pkg) ELSE mp
        /\ unbroadcast' = unbroadcast
        /\ bcastSet' = {}
        /\ rpcAdded' = mp' \ mp
        /\ rpcDelta' = SymDiff(mp, mp')
        /\ infoSnap' = MakeInfo(mp', unbroadcast')

AckUnbroadcast(t) ==
  /\ Mut # "stall_ack"
  /\ t \in unbroadcast
  /\ mp' = mp
  /\ unbroadcast' = unbroadcast \ {t}
  /\ bcastSet' = {}
  /\ rpcKind' = "ack"
  /\ rpcRes' = "ok"
  /\ rpcMaxFee' = "none"
  /\ rpcMaxBurn' = "none"
  /\ rpcTopoOk' = TRUE
  /\ rpcAdded' = {}
  /\ rpcDelta' = {}
  /\ infoSnap' = MakeInfo(mp', unbroadcast')

ExpireTx(t) ==
  /\ Mut # "stall_expiry"
  /\ t \in mp
  /\ LET rem == MP!MpDescOf({t}, DepsOf(mp)) \cap mp
     IN /\ MP!AbsRemoveWithReason(rem, "EXPIRY")
        /\ mp' = mp \ rem
        /\ unbroadcast' = IF Mut = "expire_leaks_unbroadcast" THEN unbroadcast ELSE unbroadcast \ rem
        /\ bcastSet' = {}
        /\ rpcKind' = "expire"
        /\ rpcRes' = "ok"
        /\ rpcMaxFee' = "none"
        /\ rpcMaxBurn' = "none"
        /\ rpcTopoOk' = TRUE
        /\ rpcAdded' = {}
        /\ rpcDelta' = rem
        /\ infoSnap' = MakeInfo(mp', unbroadcast')

CoreSendArgs == CoreTxs \X {"cap"} \X {"zero"}
CoreSubmitPkgs == {<<"p1">>, <<"p2">>, <<"c">>, <<"p1_alt">>, <<"p1", "p2", "c">>}
CoreSubmitArgs == CoreSubmitPkgs \X {"cap"} \X {"zero"}
CoreTestPkgs == {<<"p1">>, <<"c">>, <<"p1_alt">>, <<"p1", "p2", "c">>, <<"p1", "p2">>}
CoreTestArgs == CoreTestPkgs \X {"cap"}

CpfpSendArgs ==
  {<<"p1", "cap", "zero">>, <<"p_low", "cap", "zero">>,
   <<"c_hi", "cap", "zero">>, <<"c_hi", "zero", "zero">>,
   <<"c_burn", "cap", "zero">>, <<"c_burn", "cap", "allow">>}
CpfpSubmitArgs ==
  {<<<<"p_low">>, "cap", "zero">>,
   <<<<"p_low", "c_cpfp">>, "cap", "zero">>,
   <<<<"p1", "c_hi">>, "cap", "zero">>,
   <<<<"p1", "c_hi">>, "zero", "zero">>,
   <<<<"p1", "c_burn">>, "cap", "zero">>,
   <<<<"p1", "c_burn">>, "cap", "allow">>}
CpfpTestArgs ==
  {<<<<"p_low", "c_cpfp">>, "cap">>,
   <<<<"p1", "c_hi">>, "cap">>,
   <<<<"p1", "c_hi">>, "zero">>,
   <<<<"p1", "c_burn">>, "cap">>}

TopoSendArgs == {"p1", "p2_dep", "c_dep", "p1_alt"} \X {"cap"} \X {"zero"}
TopoSubmitPkgs == {
  <<"p1", "p2_dep">>,
  <<"p1", "p1">>,
  <<"p2_dep", "p1">>,
  <<"p1", "p2_dep", "c_dep">>,
  <<"p1", "p1_alt">>,
  <<"p1", "p1_alt", "c_conf">>
}
TopoSubmitArgs == TopoSubmitPkgs \X {"cap"} \X {"zero"}
TopoTestPkgs == {
  <<"p1", "p1">>,
  <<"p2_dep", "p1">>,
  <<"p1", "p2_dep", "c_dep">>,
  <<"p1", "p1_alt", "c_conf">>
}
TopoTestArgs == TopoTestPkgs \X {"cap"}

SendArgs ==
  CASE Mode = "core" -> CoreSendArgs
    [] Mode = "cpfp" -> CpfpSendArgs
    [] OTHER -> TopoSendArgs

SubmitArgs ==
  CASE Mode = "core" -> CoreSubmitArgs
    [] Mode = "cpfp" -> CpfpSubmitArgs
    [] OTHER -> TopoSubmitArgs

TestArgs ==
  CASE Mode = "core" -> CoreTestArgs
    [] Mode = "cpfp" -> CpfpTestArgs
    [] OTHER -> TopoTestArgs

Next ==
  \/ \E a \in SendArgs : SendRawTx(a[1], a[2], a[3])
  \/ \E a \in SubmitArgs : SubmitPackage(a[1], a[2], a[3])
  \/ \E a \in TestArgs : TestMempoolAccept(a[1], a[2])
  \/ \E t \in ActiveTxs : AckUnbroadcast(t)
  \/ \E t \in ActiveTxs : ExpireTx(t)

Spec == Init /\ [][Next]_vars

LiveSpec == Spec /\ \A t \in ActiveTxs : WF_vars(AckUnbroadcast(t))

DrainLiveSpec == Spec /\ \A t \in ActiveTxs : WF_vars(ExpireTx(t))

ComponentInvs ==
  /\ MP!AbsTypeOK
  /\ MP!AbsNoConflicts
  /\ MP!AbsDepsComplete
  /\ MP!AbsDepsSound
  /\ MP!AbsTrucOK

TestAcceptReadOnly ==
  rpcKind = "testaccept" => rpcDelta = {} /\ bcastSet = {}

MaxFeeRateEnforced ==
  (rpcKind \in {"sendraw", "submitpkg"} /\ rpcMaxFee = "cap") =>
    \A t \in rpcAdded : ~ExceedsCap(t)

MaxBurnEnforced ==
  (rpcKind \in {"sendraw", "submitpkg"} /\ rpcMaxBurn = "zero") =>
    /\ \A t \in rpcAdded : TxBurn[t] <= BurnCapOf(rpcMaxBurn)
    /\ (rpcRes = "err_burn" => rpcDelta = {})

PackageTopologicallyValid ==
  /\ (rpcKind = "submitpkg" /\ ~rpcTopoOk => rpcRes = "err_topo" /\ rpcDelta = {} /\ bcastSet = {})
  /\ (rpcKind = "submitpkg" /\ rpcRes = "err_conflict" => rpcDelta = {})
  /\ \A t \in mp : AllParentsIn(t, mp)

BroadcastMatchesAccepted ==
  /\ bcastSet \subseteq mp
  /\ (rpcKind \in {"sendraw", "submitpkg"} /\ rpcRes \in {"ok", "partial"} => rpcAdded \subseteq bcastSet)
  /\ (rpcKind \in {"sendraw", "submitpkg"} /\ rpcRes \in {"err_burn", "err_topo", "err_maxfee", "err_missing", "err_tx"} => bcastSet = {})

AbortedPkgNoBroadcast ==
  (rpcKind = "submitpkg" /\ rpcRes = "err_conflict") => bcastSet = {}

MempoolInfoConsistent ==
  /\ infoSnap.size = Cardinality(mp)
  /\ infoSnap.bytes = SumOf(mp, TxVSize)
  /\ infoSnap.totalFee = SumOf(mp, TxFee)
  /\ infoSnap.unbroadcastCount = Cardinality(unbroadcast)
  /\ unbroadcast \subseteq mp

SubmitPkgTracksUnbroadcast ==
  (rpcKind = "submitpkg" /\ rpcRes \in {"ok", "partial"}) => rpcAdded \subseteq unbroadcast

UnbroadcastEventuallyAcked ==
  \A t \in ActiveTxs : (t \in unbroadcast) ~> (t \notin unbroadcast)

MempoolEventuallyDrains ==
  \A t \in ActiveTxs : (t \in mp) ~> (t \notin mp)

WNoPartialAccept == ~(rpcKind = "submitpkg" /\ rpcRes = "partial" /\ rpcAdded # {})

WNoCpfpAccept == ~(rpcKind = "submitpkg" /\ rpcRes = "ok" /\ "p_low" \in mp /\ "c_cpfp" \in mp)

WNoZeroFeeBypass == ~(rpcKind \in {"sendraw", "submitpkg"} /\ rpcMaxFee = "zero" /\ "c_hi" \in mp)

WNoConsistentReject == ~(rpcKind = "submitpkg" /\ rpcRes = "err_conflict" /\ rpcTopoOk)

WNoBurnReject == ~(rpcKind = "submitpkg" /\ rpcRes = "err_burn" /\ rpcMaxBurn = "zero")

====
