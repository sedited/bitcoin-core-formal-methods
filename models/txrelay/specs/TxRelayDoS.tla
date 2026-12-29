---- MODULE TxRelayDoS ----
EXTENDS Naturals

CONSTANTS Mut

VARIABLES p1Conn, t1InMp, t2InMp, orphanHeld, invQueued, invFlushed, echoCount, bucketThrottled, feefilterPaced
vars == <<p1Conn, t1InMp, t2InMp, orphanHeld, invQueued, invFlushed, echoCount, bucketThrottled, feefilterPaced>>

AddFlushed(d) == IF invFlushed + d > 4 THEN 4 ELSE invFlushed + d

Init ==
    /\ p1Conn = TRUE
    /\ t1InMp = FALSE
    /\ t2InMp = FALSE
    /\ orphanHeld = FALSE
    /\ invQueued = FALSE
    /\ invFlushed = 0
    /\ echoCount = 0
    /\ bucketThrottled = 0
    /\ feefilterPaced = 0

RecvOrphanChild ==
    /\ p1Conn /\ ~t1InMp /\ ~orphanHeld
    /\ orphanHeld' = TRUE
    /\ invQueued' = IF Mut = "orphanrelay" THEN TRUE ELSE invQueued
    /\ UNCHANGED <<p1Conn, t1InMp, t2InMp, invFlushed, echoCount, bucketThrottled, feefilterPaced>>

RecvValidParent ==
    /\ p1Conn /\ ~t1InMp
    /\ t1InMp' = TRUE
    /\ t2InMp' = IF orphanHeld THEN TRUE ELSE FALSE
    /\ orphanHeld' = FALSE
    /\ invQueued' = TRUE
    /\ echoCount' = IF Mut = "noknown" THEN echoCount + 1 ELSE echoCount
    /\ UNCHANGED <<p1Conn, invFlushed, bucketThrottled, feefilterPaced>>

RecvInvalidTx ==
    /\ p1Conn
    /\ invQueued' = IF Mut = "relaybad" THEN TRUE ELSE invQueued
    /\ UNCHANGED <<p1Conn, t1InMp, t2InMp, orphanHeld, invFlushed, echoCount, bucketThrottled, feefilterPaced>>

SendBeforeTrickle ==
    /\ invQueued
    /\ IF Mut = "notrickle"
       THEN /\ invFlushed' = AddFlushed(IF t2InMp THEN 2 ELSE 1)
            /\ invQueued' = FALSE
       ELSE UNCHANGED <<invFlushed, invQueued>>
    /\ UNCHANGED <<p1Conn, t1InMp, t2InMp, orphanHeld, echoCount, bucketThrottled, feefilterPaced>>

TrickleFlush ==
    /\ invQueued
    /\ invFlushed' = AddFlushed(IF t2InMp THEN 2 ELSE 1)
    /\ invQueued' = FALSE
    /\ UNCHANGED <<p1Conn, t1InMp, t2InMp, orphanHeld, echoCount, bucketThrottled, feefilterPaced>>

SecondFlush ==
    /\ ~invQueued /\ invFlushed > 0
    /\ invFlushed' = IF Mut = "noknown" THEN AddFlushed(1) ELSE invFlushed
    /\ UNCHANGED <<p1Conn, t1InMp, t2InMp, orphanHeld, invQueued, echoCount, bucketThrottled, feefilterPaced>>

DisconnectSender ==
    /\ p1Conn /\ orphanHeld
    /\ p1Conn' = FALSE
    /\ orphanHeld' = FALSE
    /\ UNCHANGED <<t1InMp, t2InMp, invQueued, invFlushed, echoCount, bucketThrottled, feefilterPaced>>

CheckInvBucketThrottle ==
    /\ bucketThrottled = 0
    /\ bucketThrottled' = IF Mut = "nobucket" THEN 0 ELSE 1
    /\ UNCHANGED <<p1Conn, t1InMp, t2InMp, orphanHeld, invQueued, invFlushed, echoCount, feefilterPaced>>

CheckFeefilterPacing ==
    /\ feefilterPaced = 0
    /\ feefilterPaced' = IF Mut = "nofeefilter_pace" THEN 0 ELSE 1
    /\ UNCHANGED <<p1Conn, t1InMp, t2InMp, orphanHeld, invQueued, invFlushed, echoCount, bucketThrottled>>

Next ==
    \/ RecvOrphanChild
    \/ RecvValidParent
    \/ RecvInvalidTx
    \/ SendBeforeTrickle
    \/ TrickleFlush
    \/ SecondFlush
    \/ DisconnectSender
    \/ CheckInvBucketThrottle
    \/ CheckFeefilterPacing

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ p1Conn \in BOOLEAN
    /\ t1InMp \in BOOLEAN
    /\ t2InMp \in BOOLEAN
    /\ orphanHeld \in BOOLEAN
    /\ invQueued \in BOOLEAN
    /\ invFlushed \in 0..4
    /\ echoCount \in 0..1
    /\ bucketThrottled \in 0..1
    /\ feefilterPaced \in 0..1

NoEchoToSender == echoCount = 0

OrphanNotRelayed == (~t1InMp /\ orphanHeld) => ~invQueued

BoundedInvFlushed == invFlushed <= (IF t2InMp THEN 2 ELSE IF t1InMp THEN 1 ELSE 0)

DisconnectClearsOrphan == ~p1Conn => ~orphanHeld

WNoOrphanResolve == ~t2InMp

WNoTrickleDelay == ~invQueued

====
