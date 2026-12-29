---- MODULE PrivateBroadcast ----
EXTENDS Naturals, FiniteSets, TLC, Util

CONSTANTS
    NumTxs,
    MaxTxs,
    MaxAttempts,
    InitConns,
    InitStale,
    StaleDur,
    MaxConnLife,
    MaxNodes,
    MaxT,
    Mut

VARIABLES
    now,
    tracked,
    timeAdded,
    planned,
    resolved,
    nodeTx,
    nodePickedAt,
    nodeConfirmedAt,
    nodeDisc,
    nextNode,
    numToOpen,
    netReceived,
    inMempool,
    retryAfterResolvedOk,
    dupNodeOk,
    priorityOk,
    order

vars == <<
    now, tracked, timeAdded, planned, resolved,
    nodeTx, nodePickedAt, nodeConfirmedAt, nodeDisc, nextNode,
    numToOpen, netReceived, inMempool,
    retryAfterResolvedOk, dupNodeOk, priorityOk, order
>>

Txs == 1..NumTxs
Nodes == 1..MaxNodes
Times == 1..MaxT
OptTimes == 0..MaxT
MaxPlanned == IF MaxAttempts > InitConns THEN MaxAttempts ELSE InitConns

MapFirstBuckets == 13

ASSUME MaxTxs <= MapFirstBuckets

NodesOf(t) == {nd \in Nodes : nodeTx[nd] = t}
NumPicked(t) == Cardinality(NodesOf(t))
ConfirmedNodesOf(t) == {nd \in NodesOf(t) : nodeConfirmedAt[nd] > 0}
NumConfirmed(t) == Cardinality(ConfirmedNodesOf(t))
LastPicked(t) == MaxOr0({nodePickedAt[nd] : nd \in NodesOf(t)})
LastConfirmed(t) == MaxOr0({nodeConfirmedAt[nd] : nd \in ConfirmedNodesOf(t)})

ExactIsPending(t) ==
    t \in tracked /\ NumPicked(t) < Min(planned[t], MaxAttempts)

IsPending(t) ==
    IF Mut = "resolved_stops_pending"
    THEN t \in tracked /\ ~resolved[t] /\ NumPicked(t) < Min(planned[t], MaxAttempts)
    ELSE ExactIsPending(t)

HavePending == \E t \in tracked : IsPending(t)

PriorityGT(a, b) ==
    \/ NumPicked(a) < NumPicked(b)
    \/ (NumPicked(a) = NumPicked(b) /\ NumConfirmed(a) < NumConfirmed(b))
    \/ (NumPicked(a) = NumPicked(b) /\ NumConfirmed(a) = NumConfirmed(b) /\ LastPicked(a) < LastPicked(b))
    \/ (NumPicked(a) = NumPicked(b) /\ NumConfirmed(a) = NumConfirmed(b) /\ LastPicked(a) = LastPicked(b) /\ LastConfirmed(a) < LastConfirmed(b))

ExactStale(t) ==
    /\ t \in tracked
    /\ ~resolved[t]
    /\ planned[t] < MaxAttempts
    /\ IF NumConfirmed(t) = 0
       THEN timeAdded[t] + InitStale < now
       ELSE LastConfirmed(t) + StaleDur < now

ModelStale(t) ==
    /\ t \in tracked
    /\ ~resolved[t]
    /\ planned[t] < MaxAttempts
    /\ IF Mut = "stale_ignores_confirmed" \/ NumConfirmed(t) = 0
       THEN IF Mut = "stale_le"
            THEN timeAdded[t] + InitStale <= now
            ELSE timeAdded[t] + InitStale < now
       ELSE IF Mut = "stale_le"
            THEN LastConfirmed(t) + StaleDur <= now
            ELSE LastConfirmed(t) + StaleDur < now

InBroadcastInfo(t) == t \in tracked /\ ~resolved[t]

AttemptsRemaining(t) == MaxAttempts - Min(NumPicked(t), MaxAttempts)

ExactRem(t) ==
    LET p == Min(planned[t], MaxAttempts)
        a == NumPicked(t)
    IN IF p > a THEN p - a ELSE 0

ModelRem(t) == IF Mut = "remove_all_planned" THEN planned[t] ELSE ExactRem(t)

CanGrant(t) ==
    /\ t \in tracked
    /\ Mut # "no_retry_grant"
    /\ (Mut = "retry_ignores_resolved" \/ ~resolved[t])
    /\ (Mut = "retry_ignores_pending" \/ ~IsPending(t))
    /\ planned[t] < MaxAttempts

TopPending ==
    {t \in tracked :
        /\ IsPending(t)
        /\ (Mut = "ignore_priority" \/ \A t2 \in tracked : IsPending(t2) => ~PriorityGT(t2, t))}

FirstIn(s, S) == s[CHOOSE i \in DOMAIN s : s[i] \in S /\ \A j \in 1..(i - 1) : s[j] \notin S]

AddAdded == 0
AddPresent == 1
AddFull == 2

Cleanable ==
    {x \in tracked :
        /\ resolved[x]
        /\ ~IsPending(x)
        /\ \A nd \in NodesOf(x) : nodeDisc[nd]}

Init ==
    /\ now = 1
    /\ tracked = {}
    /\ timeAdded = [t \in Txs |-> 0]
    /\ planned = [t \in Txs |-> 0]
    /\ resolved = [t \in Txs |-> FALSE]
    /\ nodeTx = [nd \in Nodes |-> 0]
    /\ nodePickedAt = [nd \in Nodes |-> 0]
    /\ nodeConfirmedAt = [nd \in Nodes |-> 0]
    /\ nodeDisc = [nd \in Nodes |-> FALSE]
    /\ nextNode = 1
    /\ numToOpen = 0
    /\ netReceived = [t \in Txs |-> FALSE]
    /\ inMempool = [t \in Txs |-> FALSE]
    /\ retryAfterResolvedOk = TRUE
    /\ dupNodeOk = TRUE
    /\ priorityOk = TRUE
    /\ order = <<>>

AddResult(t) ==
    LET remTracked == tracked \ Cleanable
    IN IF t \in remTracked THEN
           IF NumPicked(t) < MaxAttempts THEN AddPresent ELSE AddAdded
       ELSE IF Mut # "add_ignores_cap" /\ Cardinality(remTracked) >= MaxTxs THEN AddFull
       ELSE AddAdded

AddTx(t) ==
    /\ numToOpen <= MaxTxs * MaxPlanned
    /\ (LET clean == Cleanable
            remTracked == tracked \ clean
            clearedNodes == IF clean = {} THEN {} ELSE {nd \in Nodes : nodeTx[nd] \in clean}
            nodeTx1 == IF clearedNodes = {} THEN nodeTx ELSE [nd \in Nodes |-> IF nd \in clearedNodes THEN 0 ELSE nodeTx[nd]]
            nodePicked1 == IF clearedNodes = {} THEN nodePickedAt ELSE [nd \in Nodes |-> IF nd \in clearedNodes THEN 0 ELSE nodePickedAt[nd]]
            nodeConf1 == IF clearedNodes = {} THEN nodeConfirmedAt ELSE [nd \in Nodes |-> IF nd \in clearedNodes THEN 0 ELSE nodeConfirmedAt[nd]]
            nodeDisc1 == IF clearedNodes = {} THEN nodeDisc ELSE [nd \in Nodes |-> IF nd \in clearedNodes THEN FALSE ELSE nodeDisc[nd]]
            timeAdded1 == IF clean = {} THEN timeAdded ELSE [x \in Txs |-> IF x \in clean THEN 0 ELSE timeAdded[x]]
            planned1 == IF clean = {} THEN planned ELSE [x \in Txs |-> IF x \in clean THEN 0 ELSE planned[x]]
            resolved1 == IF clean = {} THEN resolved ELSE [x \in Txs |-> IF x \in clean THEN FALSE ELSE resolved[x]]
            order1 == IF clean = {} THEN order ELSE SelectSeq(order, LAMBDA x : x \notin clean)
            res == AddResult(t)
        IN
        IF res # AddAdded THEN
            IF clean = {} THEN UNCHANGED vars
            ELSE /\ tracked' = remTracked
                 /\ timeAdded' = timeAdded1
                 /\ planned' = planned1
                 /\ resolved' = resolved1
                 /\ nodeTx' = nodeTx1
                 /\ nodePickedAt' = nodePicked1
                 /\ nodeConfirmedAt' = nodeConf1
                 /\ nodeDisc' = nodeDisc1
                 /\ order' = order1
                 /\ UNCHANGED <<now, nextNode, numToOpen, netReceived, inMempool,
                                retryAfterResolvedOk, dupNodeOk, priorityOk>>
        ELSE IF t \in remTracked THEN
            LET dropNodes == clearedNodes \cup {nd \in Nodes : nodeTx[nd] = t}
            IN
            /\ tracked' = remTracked
            /\ timeAdded' = [timeAdded1 EXCEPT ![t] = now]
            /\ planned' = [planned1 EXCEPT ![t] = InitConns]
            /\ resolved' = [resolved1 EXCEPT ![t] = FALSE]
            /\ nodeTx' = IF dropNodes = {} THEN nodeTx ELSE [nd \in Nodes |-> IF nd \in dropNodes THEN 0 ELSE nodeTx[nd]]
            /\ nodePickedAt' = IF dropNodes = {} THEN nodePickedAt ELSE [nd \in Nodes |-> IF nd \in dropNodes THEN 0 ELSE nodePickedAt[nd]]
            /\ nodeConfirmedAt' = IF dropNodes = {} THEN nodeConfirmedAt ELSE [nd \in Nodes |-> IF nd \in dropNodes THEN 0 ELSE nodeConfirmedAt[nd]]
            /\ nodeDisc' = IF dropNodes = {} THEN nodeDisc ELSE [nd \in Nodes |-> IF nd \in dropNodes THEN FALSE ELSE nodeDisc[nd]]
            /\ order' = order1
            /\ numToOpen' = numToOpen + InitConns
            /\ inMempool' = IF Mut = "origin_leak" THEN [inMempool EXCEPT ![t] = TRUE] ELSE inMempool
            /\ UNCHANGED <<now, nextNode, netReceived,
                           retryAfterResolvedOk, dupNodeOk, priorityOk>>
        ELSE
            /\ tracked' = remTracked \union {t}
            /\ timeAdded' = [timeAdded1 EXCEPT ![t] = now]
            /\ planned' = [planned1 EXCEPT ![t] = InitConns]
            /\ resolved' = [resolved1 EXCEPT ![t] = FALSE]
            /\ nodeTx' = nodeTx1
            /\ nodePickedAt' = nodePicked1
            /\ nodeConfirmedAt' = nodeConf1
            /\ nodeDisc' = nodeDisc1
            /\ order' = <<t>> \o order1
            /\ numToOpen' = numToOpen + InitConns
            /\ inMempool' = IF Mut = "origin_leak" THEN [inMempool EXCEPT ![t] = TRUE] ELSE inMempool
            /\ UNCHANGED <<now, nextNode, netReceived,
                           retryAfterResolvedOk, dupNodeOk, priorityOk>>)

PickTx ==
    /\ nextNode <= MaxNodes
    /\ HavePending
    /\ LET t == FirstIn(order, TopPending)
       IN
       IF Mut = "dup_node_send" /\ nextNode > 1 /\ nodeTx[nextNode - 1] # 0 THEN
            /\ dupNodeOk' = FALSE
            /\ UNCHANGED <<now, tracked, timeAdded, planned, resolved,
                           nodeTx, nodePickedAt, nodeConfirmedAt, nodeDisc, nextNode,
                           numToOpen, netReceived, inMempool,
                           retryAfterResolvedOk, priorityOk, order>>
       ELSE
            /\ nodeTx' = [nodeTx EXCEPT ![nextNode] = t]
            /\ nodePickedAt' = [nodePickedAt EXCEPT ![nextNode] = now]
            /\ nodeConfirmedAt' = [nodeConfirmedAt EXCEPT ![nextNode] = 0]
            /\ nodeDisc' = [nodeDisc EXCEPT ![nextNode] = FALSE]
            /\ nextNode' = nextNode + 1
            /\ numToOpen' = IF numToOpen > 0 THEN numToOpen - 1 ELSE 0
            /\ priorityOk' = (priorityOk /\ \A t2 \in tracked : IsPending(t2) => ~PriorityGT(t2, t))
            /\ UNCHANGED <<now, tracked, timeAdded, planned, resolved,
                           netReceived, inMempool,
                           retryAfterResolvedOk, dupNodeOk, order>>

NodeConfirm(nd) ==
    /\ nd \in Nodes
    /\ nodeTx[nd] # 0
    /\ ~nodeDisc[nd]
    /\ nodeConfirmedAt[nd] = 0
    /\ (Mut = "ignore_conn_lifetime" \/ now <= nodePickedAt[nd] + MaxConnLife)
    /\ nodeConfirmedAt' = [nodeConfirmedAt EXCEPT ![nd] = now]
    /\ UNCHANGED <<now, tracked, timeAdded, planned, resolved,
                   nodeTx, nodePickedAt, nodeDisc, nextNode,
                   numToOpen, netReceived, inMempool,
                   retryAfterResolvedOk, dupNodeOk, priorityOk, order>>

NodeDisconnect(nd) ==
    /\ nd \in Nodes
    /\ nodeTx[nd] # 0
    /\ ~nodeDisc[nd]
    /\ ~(Mut = "conn_never_disconnects" /\ nodeConfirmedAt[nd] > 0)
    /\ nodeDisc' = [nodeDisc EXCEPT ![nd] = TRUE]
    /\ UNCHANGED <<now, tracked, timeAdded, planned, resolved,
                   nodeTx, nodePickedAt, nodeConfirmedAt, nextNode,
                   numToOpen, netReceived, inMempool,
                   retryAfterResolvedOk, dupNodeOk, priorityOk, order>>

ReceiveFromNetwork(t) ==
    /\ t \in tracked
    /\ ~netReceived[t]
    /\ netReceived' = [netReceived EXCEPT ![t] = TRUE]
    /\ inMempool' = [inMempool EXCEPT ![t] = TRUE]
    /\ resolved' = [resolved EXCEPT ![t] = TRUE]
    /\ UNCHANGED <<now, tracked, timeAdded, planned,
                   nodeTx, nodePickedAt, nodeConfirmedAt, nodeDisc, nextNode,
                   numToOpen, retryAfterResolvedOk, dupNodeOk, priorityOk, order>>

MarkResolved(t) ==
    /\ t \in tracked
    /\ ~resolved[t]
    /\ resolved' = [resolved EXCEPT ![t] = TRUE]
    /\ UNCHANGED <<now, tracked, timeAdded, planned,
                   nodeTx, nodePickedAt, nodeConfirmedAt, nodeDisc, nextNode,
                   numToOpen, netReceived, inMempool,
                   retryAfterResolvedOk, dupNodeOk, priorityOk, order>>

TryGrantRetry(t) ==
    /\ t \in tracked
    /\ IF CanGrant(t) THEN
           /\ planned' = [planned EXCEPT ![t] = planned[t] + 1]
           /\ numToOpen' = numToOpen + 1
           /\ retryAfterResolvedOk' = (retryAfterResolvedOk /\ ~resolved[t])
           /\ UNCHANGED <<now, tracked, timeAdded, resolved,
                          nodeTx, nodePickedAt, nodeConfirmedAt, nodeDisc, nextNode,
                          netReceived, inMempool, dupNodeOk, priorityOk, order>>
       ELSE
           UNCHANGED vars

RemoveTx(t) ==
    /\ t \in tracked
    /\ LET modelRem == ModelRem(t)
           tNodes == NodesOf(t)
       IN
       /\ tracked' = tracked \ {t}
       /\ timeAdded' = [timeAdded EXCEPT ![t] = 0]
       /\ planned' = [planned EXCEPT ![t] = 0]
       /\ resolved' = [resolved EXCEPT ![t] = FALSE]
       /\ nodeTx' = IF tNodes = {} THEN nodeTx ELSE [nd \in Nodes |-> IF nd \in tNodes THEN 0 ELSE nodeTx[nd]]
       /\ nodePickedAt' = IF tNodes = {} THEN nodePickedAt ELSE [nd \in Nodes |-> IF nd \in tNodes THEN 0 ELSE nodePickedAt[nd]]
       /\ nodeConfirmedAt' = IF tNodes = {} THEN nodeConfirmedAt ELSE [nd \in Nodes |-> IF nd \in tNodes THEN 0 ELSE nodeConfirmedAt[nd]]
       /\ nodeDisc' = IF tNodes = {} THEN nodeDisc ELSE [nd \in Nodes |-> IF nd \in tNodes THEN FALSE ELSE nodeDisc[nd]]
       /\ order' = Remove(order, t)
       /\ numToOpen' = IF numToOpen > modelRem THEN numToOpen - modelRem ELSE 0
       /\ UNCHANGED <<now, nextNode, netReceived, inMempool,
                      retryAfterResolvedOk, dupNodeOk, priorityOk>>

Tick ==
    /\ now < MaxT
    /\ now' = now + 1
    /\ UNCHANGED <<tracked, timeAdded, planned, resolved,
                   nodeTx, nodePickedAt, nodeConfirmedAt, nodeDisc, nextNode,
                   numToOpen, netReceived, inMempool,
                   retryAfterResolvedOk, dupNodeOk, priorityOk, order>>

Next ==
    \/ \E t \in Txs : AddTx(t)
    \/ PickTx
    \/ \E nd \in Nodes : NodeConfirm(nd)
    \/ \E nd \in Nodes : NodeDisconnect(nd)
    \/ \E t \in Txs : ReceiveFromNetwork(t)
    \/ \E t \in Txs : MarkResolved(t)
    \/ \E t \in Txs : TryGrantRetry(t)
    \/ \E t \in Txs : RemoveTx(t)
    \/ Tick

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(PickTx)
    /\ \A t \in Txs : WF_vars(TryGrantRetry(t))
    /\ \A nd \in Nodes : WF_vars(NodeDisconnect(nd))

TypeOK ==
    /\ now \in Times
    /\ tracked \subseteq Txs
    /\ timeAdded \in [Txs -> OptTimes]
    /\ planned \in [Txs -> 0..MaxPlanned]
    /\ resolved \in [Txs -> BOOLEAN]
    /\ nodeTx \in [Nodes -> 0..NumTxs]
    /\ nodePickedAt \in [Nodes -> OptTimes]
    /\ nodeConfirmedAt \in [Nodes -> OptTimes]
    /\ nodeDisc \in [Nodes -> BOOLEAN]
    /\ nextNode \in 1..(MaxNodes + 1)
    /\ numToOpen \in Nat
    /\ netReceived \in [Txs -> BOOLEAN]
    /\ inMempool \in [Txs -> BOOLEAN]
    /\ retryAfterResolvedOk \in BOOLEAN
    /\ dupNodeOk \in BOOLEAN
    /\ priorityOk \in BOOLEAN
    /\ Range(order) = tracked
    /\ Len(order) = Cardinality(tracked)

NoOriginLeak ==
    \A t \in Txs : ~netReceived[t] => ~inMempool[t]

NoDuplicateSendToSamePeer ==
    dupNodeOk /\ \A nd \in Nodes : nodeTx[nd] # 0 => nodeTx[nd] \in tracked

SendAttemptCapRespected ==
    \A t \in tracked : NumPicked(t) <= MaxAttempts

QueueCapRespected ==
    Cardinality(tracked) <= MaxTxs

ConfirmedStopsBroadcast ==
    /\ retryAfterResolvedOk
    /\ \A t \in tracked : resolved[t] => (~ModelStale(t) /\ ~InBroadcastInfo(t))

RetryOnlyWhenNotPending ==
    \A t \in tracked : planned[t] > InitConns => NumPicked(t) >= planned[t] - 1

InitialSendsPreserved ==
    \A t \in tracked : ExactIsPending(t) => IsPending(t)

ShortLivedConnectionCleanup ==
    \A nd \in Nodes : nodeConfirmedAt[nd] > 0 => nodeConfirmedAt[nd] <= nodePickedAt[nd] + MaxConnLife

StaleCriteriaExact ==
    \A t \in Txs : ModelStale(t) <=> ExactStale(t)

RemoveReturnExact ==
    \A t \in tracked : ModelRem(t) = ExactRem(t)

PriorityOrderRespected ==
    priorityOk

WNoStaleConfirmed ==
    ~(\E t \in tracked : NumConfirmed(t) > 0 /\ ModelStale(t))

WNoExhaustedReset ==
    ~(\E t \in tracked : NumPicked(t) = MaxAttempts)

WNoResolvedWithPending ==
    ~(\E t \in tracked : resolved[t] /\ IsPending(t))

WNoCleanup ==
    ~(Cleanable # {})

InitialSendsEventuallyDispatched ==
    \A t \in Txs :
        (t \in tracked /\ ExactIsPending(t) /\ nextNode <= MaxNodes) ~>
            (t \notin tracked \/ ~ExactIsPending(t) \/ nextNode > MaxNodes)

UnresolvedTxReachesMaxAttempts ==
    \A t \in Txs :
        (t \in tracked /\ ~resolved[t] /\ nextNode <= MaxNodes) ~>
            (t \notin tracked \/ resolved[t] \/ NumPicked(t) = MaxAttempts \/ nextNode > MaxNodes)

ResolvedTxEventuallyCleanable ==
    \A t \in Txs :
        (t \in tracked /\ resolved[t] /\ nextNode <= MaxNodes) ~>
            (t \notin tracked \/ t \in Cleanable \/ nextNode > MaxNodes)

====
