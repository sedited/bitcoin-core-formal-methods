---- MODULE PrivRelay ----
EXTENDS Naturals, Integers, FiniteSets, Util

CONSTANTS
    PrivTxs,
    Peers,
    InitConns,
    MaxAttempts,
    MaxOpen,
    AllowNetConfig,
    InitHasTor,
    InitHasI2p,
    InitHasClearnet,
    InitHasPersistI2p,
    AllowI2pFail,
    AllowFullOutbound,
    AllowMempool,
    AllowDropBeforeHandshake,
    Mut

ASSUME Mut \in {
    "none",
    "reuse_persist_i2p",
    "transient_writes_key",
    "clearnet_fallback",
    "clearnet_before_tor_ok",
    "push_before_verack",
    "no_finalize_retry",
    "reattempt_skips_conflict",
    "abort_wrong_sub",
    "skip_tor_ok_flag",
    "no_unused_i2p_cache",
    "no_reattempt_grant"
}

AllTxs == PrivTxs \cup {"conf1"}

TxIn == [t \in AllTxs |->
    CASE t = "tx1"   -> {"u1"}
      [] t = "conf1" -> {"u1"}
      [] OTHER       -> {"u2"}]

TxOut == [t \in AllTxs |->
    CASE t = "tx1"   -> {"o1"}
      [] t = "conf1" -> {"oc1"}
      [] OTHER       -> {"o2"}]

NetProfiles == {
    <<FALSE, FALSE, TRUE, FALSE>>,
    <<TRUE, FALSE, TRUE, FALSE>>,
    <<FALSE, TRUE, TRUE, TRUE>>,
    <<TRUE, TRUE, FALSE, FALSE>>
}

VARIABLES
    hasTor,
    hasI2p,
    hasClearnet,
    hasPersistI2p,
    torOkOnce,
    unusedI2p,
    i2pTransKeySaved,
    pPhase,
    pType,
    pNet,
    pViaProxy,
    pHasTransI2p,
    pUsedPersistI2p,
    pSentInv,
    pSentTx,
    pConfirmed,
    pWantDisc,
    tracked,
    planned,
    picked,
    confirmed,
    resolved,
    numToOpen,
    mp

netVars == <<hasTor, hasI2p, hasClearnet, hasPersistI2p, torOkOnce, unusedI2p, i2pTransKeySaved>>
peerVars == <<pPhase, pType, pNet, pViaProxy, pHasTransI2p, pUsedPersistI2p, pSentInv, pSentTx, pConfirmed, pWantDisc>>
pbVars == <<tracked, planned, picked, confirmed, resolved, numToOpen>>
vars == <<netVars, peerVars, pbVars, mp>>

I2pAbsPhase ==
    IF unusedI2p > 0 \/ (\E p \in Peers : pPhase[p] # "free" /\ pHasTransI2p[p])
    THEN "READY"
    ELSE "IDLE"

I2P == INSTANCE I2PSession_If WITH
    Transient <- TRUE,
    absPhase <- I2pAbsPhase,
    absKeySaved <- i2pTransKeySaved,
    absLastProxyErr <- FALSE

HS == INSTANCE Handshake_If WITH
    Endpoints <- Peers,
    absPhase <- [p \in Peers |-> IF pPhase[p] = "free" THEN "init" ELSE pPhase[p]],
    absWtx <- [p \in Peers |-> FALSE],
    absA2 <- [p \in Peers |-> FALSE],
    absRc <- [p \in Peers |-> "none"]

MP == INSTANCE Mempool_If WITH
    Txs <- AllTxs,
    In <- TxIn,
    Out <- TxOut,
    Truc <- {},
    Size <- [t \in AllTxs |-> 200],
    MaxCluster <- 64,
    MaxPool <- 20,
    MaxBytes <- 0,
    TrucMax <- 10000,
    TrucChildMax <- 1000,
    absMp <- mp,
    absDeps <- {},
    absDelta <- [t \in AllTxs |-> 0],
    absMinFee <- <<0, 1>>

IsPending(t) ==
    t \in tracked /\ picked[t] < Min(planned[t], MaxAttempts)

HavePending ==
    \E t \in tracked : IsPending(t)

RemUnpicked(t) ==
    LET lim == Min(planned[t], MaxAttempts)
    IN IF lim > picked[t] THEN lim - picked[t] ELSE 0

RemainingPending ==
    SumOf(tracked, [t \in PrivTxs |-> RemUnpicked(t)])

InflightUnpicked ==
    Cardinality({p \in Peers : pPhase[p] \in {"init", "ver", "disc"} /\ pType[p] = "priv"})

PriorityGT(a, b) ==
    \/ picked[a] < picked[b]
    \/ (picked[a] = picked[b] /\ confirmed[a] < confirmed[b])

TopPending ==
    {t \in tracked : IsPending(t) /\ \A t2 \in tracked : IsPending(t2) => ~PriorityGT(t2, t)}

Cleanable ==
    {x \in tracked : resolved[x] /\ ~IsPending(x) /\ \A p \in Peers : pSentInv[p] # x}

StaleSet ==
    {t \in tracked : ~resolved[t] /\ planned[t] < MaxAttempts}

MpAcceptable(t) ==
    t \notin mp /\ MP!MpConf({t}, mp) = {}

ExactEligiblePrivNets ==
    (IF hasTor THEN {"onion"} ELSE {})
    \cup (IF hasTor /\ torOkOnce /\ hasClearnet THEN {"ipv4"} ELSE {})
    \cup (IF hasI2p THEN {"i2p"} ELSE {})

ModelEligiblePrivNets ==
    ExactEligiblePrivNets
    \cup (IF Mut = "clearnet_fallback" /\ ~hasTor /\ ~hasI2p /\ hasClearnet THEN {"ipv4"} ELSE {})
    \cup (IF Mut = "clearnet_before_tor_ok" /\ hasTor /\ ~torOkOnce /\ hasClearnet THEN {"ipv4"} ELSE {})

Init ==
    /\ hasTor = InitHasTor
    /\ hasI2p = InitHasI2p
    /\ hasClearnet = InitHasClearnet
    /\ hasPersistI2p = InitHasPersistI2p
    /\ torOkOnce = FALSE
    /\ unusedI2p = 0
    /\ i2pTransKeySaved = FALSE
    /\ pPhase = [p \in Peers |-> "free"]
    /\ pType = [p \in Peers |-> "none"]
    /\ pNet = [p \in Peers |-> "none"]
    /\ pViaProxy = [p \in Peers |-> FALSE]
    /\ pHasTransI2p = [p \in Peers |-> FALSE]
    /\ pUsedPersistI2p = [p \in Peers |-> FALSE]
    /\ pSentInv = [p \in Peers |-> "none"]
    /\ pSentTx = [p \in Peers |-> FALSE]
    /\ pConfirmed = [p \in Peers |-> FALSE]
    /\ pWantDisc = [p \in Peers |-> FALSE]
    /\ tracked = {}
    /\ planned = [t \in PrivTxs |-> 0]
    /\ picked = [t \in PrivTxs |-> 0]
    /\ confirmed = [t \in PrivTxs |-> 0]
    /\ resolved = [t \in PrivTxs |-> FALSE]
    /\ numToOpen = 0
    /\ mp = {}

SetNetConfig(prof) ==
    /\ AllowNetConfig
    /\ prof \in NetProfiles
    /\ \A p \in Peers : pPhase[p] = "free"
    /\ prof # <<hasTor, hasI2p, hasClearnet, hasPersistI2p>>
    /\ hasTor' = prof[1]
    /\ hasI2p' = prof[2]
    /\ hasClearnet' = prof[3]
    /\ hasPersistI2p' = prof[4]
    /\ unusedI2p' = IF prof[2] THEN unusedI2p ELSE 0
    /\ UNCHANGED <<torOkOnce, i2pTransKeySaved, peerVars, pbVars, mp>>

AddTx(t) ==
    /\ t \in PrivTxs
    /\ LET clean == Cleanable
           rem == tracked \ clean
       IN
       /\ t \notin rem
       /\ numToOpen + InflightUnpicked + InitConns <= MaxOpen
       /\ tracked' = rem \cup {t}
       /\ planned' = [x \in PrivTxs |-> IF x = t THEN InitConns ELSE IF x \in clean THEN 0 ELSE planned[x]]
       /\ picked' = [x \in PrivTxs |-> IF x = t \/ x \in clean THEN 0 ELSE picked[x]]
       /\ confirmed' = [x \in PrivTxs |-> IF x = t \/ x \in clean THEN 0 ELSE confirmed[x]]
       /\ resolved' = [x \in PrivTxs |-> IF x = t \/ x \in clean THEN FALSE ELSE resolved[x]]
       /\ numToOpen' = numToOpen + InitConns
    /\ UNCHANGED <<netVars, peerVars, mp>>

OpenPrivConn(p, net) ==
    /\ p \in Peers
    /\ pPhase[p] = "free"
    /\ numToOpen > 0
    /\ net \in ModelEligiblePrivNets
    /\ (net = "i2p" => I2P!IsPortAllowed(0))
    /\ LET reusePersist == (net = "i2p" /\ Mut = "reuse_persist_i2p" /\ hasPersistI2p)
           useTrans == (net = "i2p" /\ ~reusePersist)
           viaPrx == IF net = "ipv4"
                     THEN (hasTor /\ Mut # "clearnet_fallback")
                     ELSE TRUE
       IN
       /\ numToOpen' = numToOpen - 1
       /\ pPhase' = [pPhase EXCEPT ![p] = "init"]
       /\ pType' = [pType EXCEPT ![p] = "priv"]
       /\ pNet' = [pNet EXCEPT ![p] = net]
       /\ pViaProxy' = [pViaProxy EXCEPT ![p] = viaPrx]
       /\ pHasTransI2p' = [pHasTransI2p EXCEPT ![p] = useTrans]
       /\ pUsedPersistI2p' = [pUsedPersistI2p EXCEPT ![p] = reusePersist]
       /\ pSentInv' = [pSentInv EXCEPT ![p] = "none"]
       /\ pSentTx' = [pSentTx EXCEPT ![p] = FALSE]
       /\ pConfirmed' = [pConfirmed EXCEPT ![p] = FALSE]
       /\ pWantDisc' = [pWantDisc EXCEPT ![p] = FALSE]
       /\ unusedI2p' = IF useTrans /\ unusedI2p > 0 THEN unusedI2p - 1 ELSE unusedI2p
       /\ i2pTransKeySaved' = IF useTrans /\ Mut = "transient_writes_key" THEN TRUE ELSE i2pTransKeySaved
    /\ UNCHANGED <<hasTor, hasI2p, hasClearnet, hasPersistI2p, torOkOnce, tracked, planned, picked, confirmed, resolved, mp>>

OpenPrivI2pFail ==
    /\ AllowI2pFail
    /\ hasI2p
    /\ numToOpen > 0
    /\ unusedI2p = 0
    /\ I2P!IsPeerConnectError("CANT_REACH_PEER")
    /\ unusedI2p' = IF Mut = "no_unused_i2p_cache" THEN 0 ELSE 1
    /\ i2pTransKeySaved' = IF Mut = "transient_writes_key" THEN TRUE ELSE i2pTransKeySaved
    /\ UNCHANGED <<hasTor, hasI2p, hasClearnet, hasPersistI2p, torOkOnce, peerVars, pbVars, mp>>

OpenFullConn(p, net) ==
    /\ AllowFullOutbound
    /\ p \in Peers
    /\ pPhase[p] = "free"
    /\ \/ (net = "i2p" /\ hasI2p /\ hasPersistI2p)
       \/ (net = "onion" /\ hasTor /\ ~torOkOnce)
    /\ pPhase' = [pPhase EXCEPT ![p] = "init"]
    /\ pType' = [pType EXCEPT ![p] = "full"]
    /\ pNet' = [pNet EXCEPT ![p] = net]
    /\ pViaProxy' = [pViaProxy EXCEPT ![p] = TRUE]
    /\ pHasTransI2p' = [pHasTransI2p EXCEPT ![p] = FALSE]
    /\ pUsedPersistI2p' = [pUsedPersistI2p EXCEPT ![p] = (net = "i2p" /\ hasPersistI2p)]
    /\ pSentInv' = [pSentInv EXCEPT ![p] = "none"]
    /\ pSentTx' = [pSentTx EXCEPT ![p] = FALSE]
    /\ pConfirmed' = [pConfirmed EXCEPT ![p] = FALSE]
    /\ pWantDisc' = [pWantDisc EXCEPT ![p] = FALSE]
    /\ UNCHANGED <<netVars, pbVars, mp>>

RecvVersionOk(p) ==
    /\ p \in Peers
    /\ pPhase[p] = "init"
    /\ ~pWantDisc[p]
    /\ pPhase' = [pPhase EXCEPT ![p] = "ver"]
    /\ torOkOnce' = IF pNet[p] = "onion" /\ Mut # "skip_tor_ok_flag" THEN TRUE ELSE torOkOnce
    /\ IF Mut = "push_before_verack" /\ pType[p] = "priv" /\ HavePending
       THEN \E t \in TopPending :
            /\ picked' = [picked EXCEPT ![t] = picked[t] + 1]
            /\ pSentInv' = [pSentInv EXCEPT ![p] = t]
       ELSE UNCHANGED <<picked, pSentInv>>
    /\ UNCHANGED <<hasTor, hasI2p, hasClearnet, hasPersistI2p, unusedI2p, i2pTransKeySaved,
                   pType, pNet, pViaProxy, pHasTransI2p, pUsedPersistI2p, pSentTx, pConfirmed, pWantDisc,
                   tracked, planned, confirmed, resolved, numToOpen, mp>>

RecvVersionNoRelay(p) ==
    /\ AllowDropBeforeHandshake
    /\ p \in Peers
    /\ pPhase[p] = "init"
    /\ pType[p] = "priv"
    /\ ~pWantDisc[p]
    /\ pPhase' = [pPhase EXCEPT ![p] = "disc"]
    /\ pWantDisc' = [pWantDisc EXCEPT ![p] = TRUE]
    /\ UNCHANGED <<netVars, pType, pNet, pViaProxy, pHasTransI2p, pUsedPersistI2p,
                   pSentInv, pSentTx, pConfirmed, pbVars, mp>>

RecvVerack(p) ==
    /\ p \in Peers
    /\ HS!CanAcceptNeg(pPhase[p])
    /\ ~pWantDisc[p]
    /\ pPhase' = [pPhase EXCEPT ![p] = "conn"]
    /\ IF pType[p] = "priv" /\ pSentInv[p] = "none"
       THEN IF HavePending
            THEN \E t \in TopPending :
                 /\ picked' = [picked EXCEPT ![t] = picked[t] + 1]
                 /\ pSentInv' = [pSentInv EXCEPT ![p] = t]
                 /\ UNCHANGED pWantDisc
            ELSE /\ pWantDisc' = [pWantDisc EXCEPT ![p] = TRUE]
                 /\ UNCHANGED <<picked, pSentInv>>
       ELSE UNCHANGED <<picked, pSentInv, pWantDisc>>
    /\ UNCHANGED <<netVars, pType, pNet, pViaProxy, pHasTransI2p, pUsedPersistI2p,
                   pSentTx, pConfirmed, tracked, planned, confirmed, resolved, numToOpen, mp>>

RecvGetData(p) ==
    /\ p \in Peers
    /\ HS!CanAcceptPostVerack(pPhase[p])
    /\ pType[p] = "priv"
    /\ pSentInv[p] # "none"
    /\ ~pSentTx[p]
    /\ ~pWantDisc[p]
    /\ pSentTx' = [pSentTx EXCEPT ![p] = TRUE]
    /\ UNCHANGED <<netVars, pPhase, pType, pNet, pViaProxy, pHasTransI2p, pUsedPersistI2p,
                   pSentInv, pConfirmed, pWantDisc, pbVars, mp>>

RecvPong(p) ==
    /\ p \in Peers
    /\ HS!CanAcceptPostVerack(pPhase[p])
    /\ pType[p] = "priv"
    /\ pSentTx[p]
    /\ ~pConfirmed[p]
    /\ ~pWantDisc[p]
    /\ pConfirmed' = [pConfirmed EXCEPT ![p] = TRUE]
    /\ pWantDisc' = [pWantDisc EXCEPT ![p] = TRUE]
    /\ confirmed' = IF pSentInv[p] \in tracked
                    THEN [confirmed EXCEPT ![pSentInv[p]] = confirmed[pSentInv[p]] + 1]
                    ELSE confirmed
    /\ UNCHANGED <<netVars, pPhase, pType, pNet, pViaProxy, pHasTransI2p, pUsedPersistI2p,
                   pSentInv, pSentTx, tracked, planned, picked, resolved, numToOpen, mp>>

FinalizePeer(p) ==
    /\ p \in Peers
    /\ pPhase[p] # "free"
    /\ (pWantDisc[p] \/ pType[p] = "full" \/ HS!IsHandshaked(pPhase[p]) \/ AllowDropBeforeHandshake)
    /\ LET needComp == pType[p] = "priv" /\ ~HS!IsHandshaked(pPhase[p]) /\ HavePending /\ Mut # "no_finalize_retry"
       IN numToOpen' = IF needComp THEN numToOpen + 1 ELSE numToOpen
    /\ pPhase' = [pPhase EXCEPT ![p] = "free"]
    /\ pType' = [pType EXCEPT ![p] = "none"]
    /\ pNet' = [pNet EXCEPT ![p] = "none"]
    /\ pViaProxy' = [pViaProxy EXCEPT ![p] = FALSE]
    /\ pHasTransI2p' = [pHasTransI2p EXCEPT ![p] = FALSE]
    /\ pUsedPersistI2p' = [pUsedPersistI2p EXCEPT ![p] = FALSE]
    /\ pSentInv' = [pSentInv EXCEPT ![p] = "none"]
    /\ pSentTx' = [pSentTx EXCEPT ![p] = FALSE]
    /\ pConfirmed' = [pConfirmed EXCEPT ![p] = FALSE]
    /\ pWantDisc' = [pWantDisc EXCEPT ![p] = FALSE]
    /\ UNCHANGED <<netVars, tracked, planned, picked, confirmed, resolved, mp>>

NetReceiveTx(t) ==
    /\ AllowMempool
    /\ t \in PrivTxs
    /\ MpAcceptable(t)
    /\ mp' = mp \cup {t}
    /\ resolved' = IF t \in tracked THEN [resolved EXCEPT ![t] = TRUE] ELSE resolved
    /\ UNCHANGED <<netVars, peerVars, tracked, planned, picked, confirmed, numToOpen>>

NetReceiveConflict ==
    /\ AllowMempool
    /\ "tx1" \in PrivTxs
    /\ "conf1" \notin mp
    /\ MP!MpConf({"conf1"}, mp) = {}
    /\ mp' = mp \cup {"conf1"}
    /\ UNCHANGED <<netVars, peerVars, pbVars>>

ReattemptStale ==
    /\ AllowMempool
    /\ StaleSet # {}
    /\ \A t \in tracked : ~resolved[t] => planned[t] < MaxAttempts
    /\ LET toResolve == {t \in StaleSet : ~MpAcceptable(t) /\ Mut # "reattempt_skips_conflict"}
           toGrant == {t \in StaleSet : (MpAcceptable(t) \/ Mut = "reattempt_skips_conflict")
                                        /\ ~IsPending(t) /\ Mut # "no_reattempt_grant"}
       IN
       /\ (toResolve # {} \/ toGrant # {})
       /\ numToOpen + InflightUnpicked + Cardinality(toGrant) <= MaxOpen
       /\ resolved' = [t \in PrivTxs |-> IF t \in toResolve THEN TRUE ELSE resolved[t]]
       /\ planned' = [t \in PrivTxs |-> IF t \in toGrant THEN planned[t] + 1 ELSE planned[t]]
       /\ numToOpen' = numToOpen + Cardinality(toGrant)
    /\ UNCHANGED <<netVars, peerVars, tracked, picked, confirmed, mp>>

AbortTx(t) ==
    /\ AllowMempool
    /\ t \in tracked
    /\ ~resolved[t]
    /\ \A p \in Peers : pSentInv[p] # t
    /\ LET sub == IF Mut = "abort_wrong_sub" THEN planned[t] ELSE RemUnpicked(t)
       IN
       /\ tracked' = tracked \ {t}
       /\ planned' = [planned EXCEPT ![t] = 0]
       /\ picked' = [picked EXCEPT ![t] = 0]
       /\ confirmed' = [confirmed EXCEPT ![t] = 0]
       /\ resolved' = [resolved EXCEPT ![t] = FALSE]
       /\ numToOpen' = IF numToOpen > sub THEN numToOpen - sub ELSE 0
    /\ UNCHANGED <<netVars, peerVars, mp>>

OpenPrivAny(p) == \E net \in ModelEligiblePrivNets : OpenPrivConn(p, net)

RecvPrivVersionOk(p) == pType[p] = "priv" /\ RecvVersionOk(p)

RecvPrivVerack(p) == pType[p] = "priv" /\ RecvVerack(p)

Next ==
    \/ \E prof \in NetProfiles : SetNetConfig(prof)
    \/ \E t \in PrivTxs : AddTx(t)
    \/ \E p \in Peers : OpenPrivAny(p)
    \/ OpenPrivI2pFail
    \/ \E p \in Peers, net \in {"i2p", "onion"} : OpenFullConn(p, net)
    \/ \E p \in Peers : RecvVersionOk(p)
    \/ \E p \in Peers : RecvVersionNoRelay(p)
    \/ \E p \in Peers : RecvVerack(p)
    \/ \E p \in Peers : RecvGetData(p)
    \/ \E p \in Peers : RecvPong(p)
    \/ \E p \in Peers : FinalizePeer(p)
    \/ \E t \in PrivTxs : NetReceiveTx(t)
    \/ NetReceiveConflict
    \/ ReattemptStale
    \/ \E t \in PrivTxs : AbortTx(t)

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ \A p \in Peers : SF_vars(OpenPrivAny(p))
    /\ \A p \in Peers : SF_vars(RecvPrivVersionOk(p))
    /\ \A p \in Peers : SF_vars(RecvPrivVerack(p))
    /\ \A p \in Peers : WF_vars(FinalizePeer(p))
    /\ WF_vars(ReattemptStale)

TypeOK ==
    /\ hasTor \in BOOLEAN
    /\ hasI2p \in BOOLEAN
    /\ hasClearnet \in BOOLEAN
    /\ hasPersistI2p \in BOOLEAN
    /\ torOkOnce \in BOOLEAN
    /\ unusedI2p \in 0..1
    /\ i2pTransKeySaved \in BOOLEAN
    /\ pPhase \in [Peers -> {"free", "init", "ver", "conn", "disc"}]
    /\ pType \in [Peers -> {"none", "priv", "full"}]
    /\ pNet \in [Peers -> {"none", "i2p", "onion", "ipv4"}]
    /\ pViaProxy \in [Peers -> BOOLEAN]
    /\ pHasTransI2p \in [Peers -> BOOLEAN]
    /\ pUsedPersistI2p \in [Peers -> BOOLEAN]
    /\ pSentInv \in [Peers -> PrivTxs \cup {"none"}]
    /\ pSentTx \in [Peers -> BOOLEAN]
    /\ pConfirmed \in [Peers -> BOOLEAN]
    /\ pWantDisc \in [Peers -> BOOLEAN]
    /\ tracked \subseteq PrivTxs
    /\ planned \in [PrivTxs -> 0..MaxAttempts]
    /\ picked \in [PrivTxs -> 0..MaxAttempts]
    /\ confirmed \in [PrivTxs -> 0..MaxAttempts]
    /\ resolved \in [PrivTxs -> BOOLEAN]
    /\ numToOpen \in 0..MaxOpen
    /\ mp \subseteq AllTxs

ComponentInvs ==
    /\ I2P!AbsTypeOK
    /\ I2P!AbsTransientNoDisk
    /\ HS!AbsTypeOK
    /\ MP!AbsTypeOK
    /\ MP!AbsNoConflicts

TransientSessionOnly ==
    \A p \in Peers :
        (pPhase[p] # "free" /\ pType[p] = "priv" /\ pNet[p] = "i2p") =>
            (pHasTransI2p[p] /\ ~pUsedPersistI2p[p] /\ I2P!IsActivePhase(I2pAbsPhase))

NoClearnetFallback ==
    /\ \A p \in Peers :
        (pPhase[p] # "free" /\ pType[p] = "priv") => pViaProxy[p]
    /\ (~hasTor /\ ~hasI2p) =>
        \A p \in Peers : pPhase[p] # "free" => pType[p] # "priv"

ClearnetRequiresTorProxy ==
    \A p \in Peers :
        (pPhase[p] # "free" /\ pType[p] = "priv" /\ pNet[p] = "ipv4") =>
            (hasTor /\ torOkOnce /\ pViaProxy[p])

PrivateTxSentOnlyAfterHandshake ==
    \A p \in Peers :
        /\ (pSentInv[p] # "none" => (pType[p] = "priv" /\ HS!IsHandshaked(pPhase[p])))
        /\ (pSentTx[p] => (HS!CanAcceptPostVerack(pPhase[p]) /\ pSentInv[p] # "none"))
        /\ (pConfirmed[p] => pSentTx[p])

OpenBudgetCoversPending ==
    numToOpen + InflightUnpicked >= RemainingPending

AttemptCapRespected ==
    \A t \in tracked :
        /\ picked[t] <= MaxAttempts
        /\ confirmed[t] <= picked[t]

FullI2pUsesPersist ==
    \A p \in Peers :
        (pPhase[p] # "free" /\ pType[p] = "full" /\ pNet[p] = "i2p" /\ hasPersistI2p) =>
            (pUsedPersistI2p[p] /\ ~pHasTransI2p[p])

WNoTransientI2pConfirm ==
    ~(\E p \in Peers : pPhase[p] = "conn" /\ pType[p] = "priv" /\ pNet[p] = "i2p" /\ pHasTransI2p[p] /\ pConfirmed[p])

WNoClearnetViaTor ==
    ~(\E p \in Peers : pPhase[p] # "free" /\ pType[p] = "priv" /\ pNet[p] = "ipv4" /\ pViaProxy[p])

WNoConflictResolved ==
    ~("conf1" \in mp /\ "tx1" \in tracked /\ resolved["tx1"])

WNoUnusedI2pReuse ==
    ~(unusedI2p = 1 /\ I2P!IsActivePhase(I2pAbsPhase))

PendingEventuallyDispatched ==
    \A t \in PrivTxs :
        (t \in tracked /\ IsPending(t) /\ (hasTor \/ hasI2p)) ~>
            (t \notin tracked \/ ~IsPending(t) \/ ~(hasTor \/ hasI2p))

UnresolvedEventuallyAttempted ==
    \A t \in PrivTxs :
        (t \in tracked /\ ~resolved[t] /\ (hasTor \/ hasI2p)) ~>
            (t \notin tracked \/ resolved[t] \/ picked[t] = MaxAttempts \/ ~(hasTor \/ hasI2p))

ConflictedTxEventuallyResolved ==
    \A t \in PrivTxs :
        (t \in tracked /\ ~resolved[t] /\ planned[t] < MaxAttempts /\ ~MpAcceptable(t)) ~>
            (t \notin tracked \/ resolved[t])

====
