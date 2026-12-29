---- MODULE LogRateLimit ----
EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS
    NumSites,
    MaxBytes,
    MsgSizes,
    WindowTicks,
    MaxT,
    MaxDropped,
    Mut

VARIABLES
    now,
    windowStart,
    avail,
    dropped,
    emittedAfterSupp,
    suppActive,
    boundaryOk,
    monoOk,
    isolOk,
    resetOk,
    out

vars == <<
    now, windowStart, avail, dropped, emittedAfterSupp,
    suppActive, boundaryOk, monoOk, isolOk, resetOk, out
>>

Sites == 1..NumSites
Kinds == {"msg", "warn", "restart"}

Line(k, s, n, w, star) == [k |-> k, s |-> s, n |-> n, w |-> w, star |-> IF Mut = "no_star" THEN FALSE ELSE star]

HasDropped(l) == l.n > 0

RestartLines(d, star) ==
    SelectSeq([i \in 1..NumSites |-> Line("restart", i, d[i], WindowTicks, star)], HasDropped)

Init ==
    /\ now = 0
    /\ windowStart = 0
    /\ avail = [s \in Sites |-> MaxBytes]
    /\ dropped = [s \in Sites |-> 0]
    /\ emittedAfterSupp = [s \in Sites |-> 0]
    /\ suppActive = FALSE
    /\ boundaryOk = TRUE
    /\ monoOk = TRUE
    /\ isolOk = TRUE
    /\ resetOk = TRUE
    /\ out = <<>>

Consume(s, sz) ==
    /\ s \in Sites
    /\ sz \in MsgSizes
    /\ dropped[s] + sz <= MaxDropped
    /\ LET prevSupp == dropped[s] > 0
           exactFits == sz <= avail[s]
           modelFits ==
               IF Mut = "consume_ge" THEN sz < avail[s]
               ELSE IF Mut = "allow_over_cap" THEN TRUE
               ELSE exactFits
           newAvailS ==
               IF ~modelFits THEN
                   IF Mut = "no_zero_avail" THEN avail[s] ELSE 0
               ELSE IF sz <= avail[s] THEN avail[s] - sz
               ELSE 0
           newDropS == IF ~modelFits THEN dropped[s] + sz ELSE dropped[s]
           newAvail ==
               IF Mut = "global_budget" THEN
                   [x \in Sites |-> newAvailS]
               ELSE
                   [avail EXCEPT ![s] = newAvailS]
           newDrop == [dropped EXCEPT ![s] = newDropS]
           newStatus ==
               IF prevSupp THEN
                   IF Mut = "newly_again" /\ ~modelFits THEN "NEWLY_SUPPRESSED"
                   ELSE "STILL_SUPPRESSED"
               ELSE IF ~modelFits THEN
                   "NEWLY_SUPPRESSED"
               ELSE
                   "UNSUPPRESSED"
           newSuppActive ==
               IF newStatus = "NEWLY_SUPPRESSED" THEN TRUE ELSE suppActive
           newEmittedAfter ==
               IF prevSupp /\ modelFits /\ sz > 0
               THEN [emittedAfterSupp EXCEPT ![s] = emittedAfterSupp[s] + sz]
               ELSE emittedAfterSupp
           exactStatus ==
               IF prevSupp THEN "STILL_SUPPRESSED"
               ELSE IF ~exactFits THEN "NEWLY_SUPPRESSED"
               ELSE "UNSUPPRESSED"
           msgLine == Line("msg", s, sz, 0, newSuppActive)
           newOut ==
               IF newStatus = "UNSUPPRESSED" THEN <<msgLine>>
               ELSE IF newStatus = "NEWLY_SUPPRESSED" THEN
                   IF Mut = "no_newly_line" THEN <<Line("warn", s, MaxBytes, WindowTicks, TRUE)>>
                   ELSE <<Line("warn", s, MaxBytes, WindowTicks, TRUE), msgLine>>
               ELSE <<>>
       IN
       /\ avail' = newAvail
       /\ dropped' = newDrop
       /\ out' = newOut
       /\ emittedAfterSupp' = newEmittedAfter
       /\ suppActive' = newSuppActive
       /\ boundaryOk' = (boundaryOk /\ (newStatus = exactStatus))
       /\ monoOk' = (monoOk /\ (prevSupp => (newStatus = "STILL_SUPPRESSED" /\ newEmittedAfter[s] = emittedAfterSupp[s])))
       /\ isolOk' = (isolOk /\ \A s2 \in Sites : s2 # s => (newAvail[s2] = avail[s2] /\ newDrop[s2] = dropped[s2]))
       /\ UNCHANGED <<now, windowStart, resetOk>>

Tick ==
    /\ (MaxT = 0 \/ now < MaxT)
    /\ LET nextNow == now + 1
           doReset == (nextNow - windowStart) >= WindowTicks
       IN
       IF doReset THEN
           /\ Mut # "stall_reset"
           /\ LET newAvail == [s \in Sites |-> MaxBytes]
                  newDrop == IF Mut = "reset_keeps_dropped" THEN dropped ELSE [s \in Sites |-> 0]
                  newSupp == IF Mut = "reset_keeps_flag" THEN suppActive ELSE FALSE
                  newEmitA == [s \in Sites |-> 0]
                  resetNow == IF MaxT = 0 THEN 0 ELSE nextNow
              IN
              /\ now' = resetNow
              /\ windowStart' = resetNow
              /\ avail' = newAvail
              /\ dropped' = newDrop
              /\ emittedAfterSupp' = newEmitA
              /\ suppActive' = newSupp
              /\ out' = RestartLines(dropped, newSupp)
              /\ resetOk' = (resetOk /\ ~newSupp /\ \A s \in Sites : newAvail[s] = MaxBytes /\ newDrop[s] = 0)
              /\ UNCHANGED <<boundaryOk, monoOk, isolOk>>
       ELSE
           /\ now' = nextNow
           /\ out' = <<>>
           /\ UNCHANGED <<windowStart, avail, dropped, emittedAfterSupp,
                          suppActive, boundaryOk, monoOk, isolOk, resetOk>>

Next ==
    \/ \E s \in Sites, sz \in MsgSizes : Consume(s, sz)
    \/ Tick

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(Tick)

TypeOK ==
    /\ now \in 0..(IF MaxT = 0 THEN WindowTicks - 1 ELSE MaxT)
    /\ windowStart \in 0..MaxT
    /\ avail \in [Sites -> 0..MaxBytes]
    /\ dropped \in [Sites -> 0..MaxDropped]
    /\ emittedAfterSupp \in [Sites -> Nat]
    /\ suppActive \in BOOLEAN
    /\ boundaryOk \in BOOLEAN
    /\ monoOk \in BOOLEAN
    /\ isolOk \in BOOLEAN
    /\ resetOk \in BOOLEAN
    /\ \A i \in DOMAIN out : out[i].k \in Kinds /\ out[i].s \in Sites /\ out[i].star \in BOOLEAN

PerSiteByteCapRespected ==
    boundaryOk

SuppressionMonotonicWithinWindow ==
    /\ monoOk
    /\ \A s \in Sites : dropped[s] > 0 => (avail[s] = 0 /\ emittedAfterSupp[s] = 0)

SiteIsolation ==
    isolOk

ResetRestoresBudget ==
    /\ resetOk
    /\ (out # <<>> /\ out[1].k = "restart") =>
       (~suppActive /\ \A s \in Sites : avail[s] = MaxBytes /\ dropped[s] = 0)

GlobalSuppressionFlagExact ==
    suppActive <=> (\E s \in Sites : dropped[s] > 0)

SuppressionEventuallyResets ==
    suppActive ~> ~suppActive

DroppedEventuallyCleared ==
    (\E s \in Sites : dropped[s] > 0) ~> (\A s \in Sites : dropped[s] = 0 /\ avail[s] = MaxBytes)

WNoSuppression ==
    ~(\E s \in Sites : dropped[s] > 0)

WNoStillSuppressed ==
    ~((\E s \in Sites : \A sz \in MsgSizes : dropped[s] > sz) /\ out = <<>>)

WNoSiteIsolation ==
    ~(NumSites >= 2 /\ dropped[1] > 0 /\ dropped[2] = 0 /\ avail[2] = 0)

WNoResetRecovery ==
    ~(windowStart >= WindowTicks /\ \E s \in Sites : avail[s] < MaxBytes /\ dropped[s] = 0)

====
