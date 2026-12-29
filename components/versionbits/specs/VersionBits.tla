---- MODULE VersionBits ----
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    Blocks,
    Par,
    Height,
    Period,
    Threshold,
    StartTime,
    Timeout,
    MinAct,
    BuriedH,
    TimeSteps,
    Mut

VARIABLES
    known,
    bTime,
    bSig,
    state,
    since,
    cache,
    obs

vars == <<known, bTime, bSig, state, since, cache, obs>>

NoBlk == -1
CacheKeys == Blocks \cup {NoBlk}
VBStates == {"DEFINED", "STARTED", "LOCKED_IN", "ACTIVE", "FAILED"}
CacheVals == VBStates \cup {"NONE"}
ObsKinds == {"none", "state", "deploy"}

EmptyCache == [k \in CacheKeys |-> "NONE"]

EmptyObs == [
    kind |-> "none",
    blk |-> NoBlk,
    st |-> "NONE",
    sh |-> -1,
    bip9At |-> FALSE,
    bip9After |-> FALSE,
    buriedAt |-> FALSE,
    buriedAfter |-> FALSE
]

GenState ==
    IF StartTime = -1 THEN "ACTIVE"
    ELSE IF StartTime = -2 THEN "FAILED"
    ELSE "DEFINED"

RECURSIVE Ancestor(_, _)
Ancestor(b, targetH) ==
    IF b = NoBlk \/ targetH < 0 THEN NoBlk
    ELSE IF Height[b] <= targetH THEN b
    ELSE Ancestor(Par[b], targetH)

PeriodBound(b) ==
    IF b = NoBlk THEN NoBlk
    ELSE Ancestor(b, Height[b] - ((Height[b] + 1) % Period))

PrevPeriodBound(p) ==
    Ancestor(p, Height[p] - Period)

RECURSIVE AncTimes(_, _, _)
AncTimes(bt, b, k) ==
    IF b = NoBlk \/ k = 0 THEN <<>>
    ELSE Append(AncTimes(bt, Par[b], k - 1), bt[b])

RECURSIVE InsertSorted(_, _)
InsertSorted(seq, x) ==
    IF Len(seq) = 0 THEN <<x>>
    ELSE IF x <= Head(seq) THEN <<x>> \o seq
    ELSE <<Head(seq)>> \o InsertSorted(Tail(seq), x)

RECURSIVE SortTimestamps(_)
SortTimestamps(seq) ==
    IF Len(seq) = 0 THEN <<>>
    ELSE InsertSorted(SortTimestamps(Tail(seq)), Head(seq))

MTP(bt, b) ==
    LET s == SortTimestamps(AncTimes(bt, b, 11))
    IN s[(Len(s) \div 2) + 1]

RECURSIVE CountSigN(_, _, _)
CountSigN(bs, b, k) ==
    IF b = NoBlk \/ k = 0 THEN 0
    ELSE (IF bs[b] THEN 1 ELSE 0) + CountSigN(bs, Par[b], k - 1)

StepState(bt, bs, prevSt, p) ==
    LET mtp == MTP(bt, p)
    IN CASE prevSt = "DEFINED" ->
              IF mtp >= StartTime THEN "STARTED" ELSE "DEFINED"
         [] prevSt = "STARTED" ->
              LET cnt == CountSigN(bs, p, Period)
              IN IF Mut = "timeout_before_lockin" THEN
                   IF mtp >= Timeout THEN "FAILED"
                   ELSE IF cnt >= Threshold THEN "LOCKED_IN"
                   ELSE "STARTED"
                 ELSE
                   IF cnt >= Threshold THEN "LOCKED_IN"
                   ELSE IF mtp >= Timeout THEN "FAILED"
                   ELSE "STARTED"
         [] prevSt = "LOCKED_IN" ->
              IF Mut = "ignore_min_act" \/ (Height[p] + 1) >= MinAct
              THEN "ACTIVE" ELSE "LOCKED_IN"
         [] OTHER -> prevSt

RECURSIVE UncachedBound(_, _, _)
UncachedBound(bt, bs, p) ==
    IF p = NoBlk THEN "DEFINED"
    ELSE IF MTP(bt, p) < StartTime THEN "DEFINED"
    ELSE StepState(bt, bs, UncachedBound(bt, bs, PrevPeriodBound(p)), p)

UncachedStateAt(bt, bs, b) ==
    IF StartTime = -1 THEN "ACTIVE"
    ELSE IF StartTime = -2 THEN "FAILED"
    ELSE UncachedBound(bt, bs, PeriodBound(b))

RECURSIVE UncachedSinceRec(_, _, _, _)
UncachedSinceRec(bt, bs, p, initSt) ==
    LET prevP == PrevPeriodBound(p)
    IN IF prevP /= NoBlk /\ UncachedBound(bt, bs, prevP) = initSt
       THEN UncachedSinceRec(bt, bs, prevP, initSt)
       ELSE Height[p] + 1

UncachedSinceAt(bt, bs, b) ==
    IF StartTime = -1 \/ StartTime = -2 THEN 0
    ELSE LET initSt == UncachedStateAt(bt, bs, b)
         IN IF initSt = "DEFINED" THEN 0
            ELSE UncachedSinceRec(bt, bs, PeriodBound(b), initSt)

StaleHit(c, p) ==
    {x \in known : x /= p /\ Height[x] = Height[p] /\ c[x] /= "NONE"}

RECURSIVE EvalBoundCached(_, _, _, _)
EvalBoundCached(bt, bs, c, p) ==
    IF c[p] /= "NONE" THEN [st |-> c[p], c |-> c]
    ELSE IF p = NoBlk THEN [st |-> "DEFINED", c |-> [c EXCEPT ![NoBlk] = "DEFINED"]]
    ELSE IF Mut = "stale_cache" /\ StaleHit(c, p) /= {} THEN
      LET x == CHOOSE y \in StaleHit(c, p) : TRUE
      IN [st |-> c[x], c |-> [c EXCEPT ![p] = c[x]]]
    ELSE IF MTP(bt, p) < StartTime THEN [st |-> "DEFINED", c |-> [c EXCEPT ![p] = "DEFINED"]]
    ELSE LET r == EvalBoundCached(bt, bs, c, PrevPeriodBound(p))
             ns == StepState(bt, bs, r.st, p)
         IN [st |-> ns, c |-> [r.c EXCEPT ![p] = ns]]

EvalStateCached(bt, bs, c, b) ==
    IF StartTime = -1 THEN [st |-> "ACTIVE", c |-> c]
    ELSE IF StartTime = -2 THEN [st |-> "FAILED", c |-> c]
    ELSE EvalBoundCached(bt, bs, c, PeriodBound(b))

RECURSIVE EvalSinceRec(_, _, _, _, _)
EvalSinceRec(bt, bs, c, p, initSt) ==
    LET prevP == PrevPeriodBound(p)
    IN IF prevP = NoBlk THEN [sh |-> Height[p] + 1, c |-> c]
       ELSE LET r == EvalBoundCached(bt, bs, c, prevP)
            IN IF r.st = initSt THEN EvalSinceRec(bt, bs, r.c, prevP, initSt)
               ELSE [sh |-> Height[p] + 1, c |-> r.c]

EvalSinceCached(bt, bs, c, b) ==
    IF StartTime = -1 \/ StartTime = -2 THEN [sh |-> 0, c |-> c]
    ELSE LET r == EvalStateCached(bt, bs, c, b)
         IN IF r.st = "DEFINED" THEN [sh |-> 0, c |-> r.c]
            ELSE EvalSinceRec(bt, bs, r.c, PeriodBound(b), r.st)

Init ==
    LET bt0 == [b \in Blocks |-> 0]
        bs0 == [b \in Blocks |-> FALSE]
    IN /\ known = {0}
       /\ bTime = bt0
       /\ bSig = bs0
       /\ state = [b \in Blocks |-> IF b = 0 THEN UncachedStateAt(bt0, bs0, 0) ELSE GenState]
       /\ since = [b \in Blocks |-> IF b = 0 THEN UncachedSinceAt(bt0, bs0, 0) ELSE 0]
       /\ cache = EmptyCache
       /\ obs = EmptyObs

MineBlock(b, sig, dt) ==
    /\ b \in Blocks \ known
    /\ Par[b] \in known
    /\ LET bt == [bTime EXCEPT ![b] = bTime[Par[b]] + dt]
           bs == [bSig EXCEPT ![b] = sig]
           st == UncachedStateAt(bt, bs, b)
           sh == UncachedSinceAt(bt, bs, b)
       IN /\ known' = known \cup {b}
          /\ bTime' = bt
          /\ bSig' = bs
          /\ state' = [state EXCEPT ![b] = st]
          /\ since' = [since EXCEPT ![b] = sh]
          /\ obs' = EmptyObs
    /\ UNCHANGED cache

QueryState(b) ==
    /\ b \in known
    /\ LET r == EvalStateCached(bTime, bSig, cache, b)
           rs == EvalSinceCached(bTime, bSig, r.c, b)
       IN /\ cache' = rs.c
          /\ obs' = [
               kind |-> "state",
               blk |-> b,
               st |-> r.st,
               sh |-> rs.sh,
               bip9At |-> FALSE,
               bip9After |-> FALSE,
               buriedAt |-> FALSE,
               buriedAfter |-> FALSE
             ]
    /\ UNCHANGED <<known, bTime, bSig, state, since>>

ClearCache ==
    /\ \E k \in CacheKeys : cache[k] /= "NONE"
    /\ cache' = EmptyCache
    /\ obs' = EmptyObs
    /\ UNCHANGED <<known, bTime, bSig, state, since>>

QueryDeployStatus(b) ==
    /\ b \in known
    /\ LET atArg == IF Mut = "active_at_self" THEN b ELSE Par[b]
           rAt == EvalStateCached(bTime, bSig, cache, atArg)
           rAft == EvalStateCached(bTime, bSig, rAt.c, b)
           uAt == (IF Mut = "active_at_self" THEN Height[b] + 1 ELSE Height[b]) >= BuriedH
           uAft == (Height[b] + 1) >= BuriedH
       IN /\ cache' = rAft.c
          /\ obs' = [
               kind |-> "deploy",
               blk |-> b,
               st |-> "NONE",
               sh |-> -1,
               bip9At |-> (rAt.st = "ACTIVE"),
               bip9After |-> (rAft.st = "ACTIVE"),
               buriedAt |-> uAt,
               buriedAfter |-> uAft
             ]
    /\ UNCHANGED <<known, bTime, bSig, state, since>>

Next ==
    \/ \E b \in Blocks \ known, sig \in BOOLEAN, dt \in TimeSteps : MineBlock(b, sig, dt)
    \/ \E b \in known : QueryState(b)
    \/ ClearCache
    \/ \E b \in known : QueryDeployStatus(b)

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ known \subseteq Blocks
    /\ 0 \in known
    /\ DOMAIN bTime = Blocks
    /\ \A b \in Blocks : bTime[b] >= 0
    /\ bSig \in [Blocks -> BOOLEAN]
    /\ state \in [Blocks -> VBStates]
    /\ DOMAIN since = Blocks
    /\ \A b \in Blocks : since[b] >= 0
    /\ cache \in [CacheKeys -> CacheVals]
    /\ obs.kind \in ObsKinds
    /\ obs.blk \in CacheKeys
    /\ obs.st \in CacheVals
    /\ obs.sh >= -1
    /\ obs.bip9At \in BOOLEAN
    /\ obs.bip9After \in BOOLEAN
    /\ obs.buriedAt \in BOOLEAN
    /\ obs.buriedAfter \in BOOLEAN

VBEdge(s1, s2) ==
    \/ s1 = s2
    \/ (s1 = "DEFINED" /\ s2 = "STARTED")
    \/ (s1 = "STARTED" /\ s2 \in {"LOCKED_IN", "FAILED"})
    \/ (s1 = "LOCKED_IN" /\ s2 = "ACTIVE")

MonotoneVB ==
    \A b \in known :
        LET ps == IF Par[b] = NoBlk THEN GenState ELSE state[Par[b]]
        IN /\ VBEdge(ps, state[b])
           /\ (ps \in {"ACTIVE", "FAILED"} => state[b] = ps)

CacheCoherent ==
    /\ \A k \in CacheKeys :
         cache[k] /= "NONE" =>
           IF k = NoBlk THEN cache[k] = GenState
           ELSE k \in known /\ cache[k] = state[k]
    /\ (obs.kind = "state") =>
         /\ obs.st = state[obs.blk]
         /\ obs.sh = since[obs.blk]

SinceHeightAligned ==
    /\ \A b \in known :
         /\ (since[b] % Period) = 0
         /\ since[b] >= 0
         /\ since[b] <= Height[b] + 1
         /\ IF StartTime \in {-1, -2} \/ state[b] = "DEFINED"
            THEN since[b] = 0
            ELSE LET entryP == Ancestor(b, since[b] - 1)
                     beforeP == PrevPeriodBound(entryP)
                     beforeSt == IF beforeP = NoBlk THEN GenState ELSE state[beforeP]
                 IN /\ since[b] >= Period
                    /\ entryP /= NoBlk
                    /\ state[entryP] = state[b]
                    /\ beforeSt /= state[b]
    /\ (obs.kind = "state") => obs.sh = since[obs.blk]

ActiveAtMatchesParent ==
    (obs.kind = "deploy") =>
      LET b == obs.blk
          expBip9At == IF Par[b] = NoBlk THEN GenState = "ACTIVE" ELSE state[Par[b]] = "ACTIVE"
          expBip9After == state[b] = "ACTIVE"
          expBuriedAt == IF Par[b] = NoBlk THEN 0 >= BuriedH ELSE Height[Par[b]] + 1 >= BuriedH
          expBuriedAfter == Height[b] + 1 >= BuriedH
      IN /\ obs.bip9At = expBip9At
         /\ obs.bip9After = expBip9After
         /\ obs.buriedAt = expBuriedAt
         /\ obs.buriedAfter = expBuriedAfter

MinActRespected ==
    StartTime >= 0 =>
        \A b \in known :
            state[b] = "ACTIVE" => Height[b] + 1 >= MinAct

LockInBeatsTimeout ==
    StartTime >= 0 =>
        \A b \in known :
            ((Height[b] + 1) % Period = 0) =>
              LET prevP == PrevPeriodBound(b)
                  prevSt == IF prevP = NoBlk THEN GenState ELSE state[prevP]
              IN (prevSt = "STARTED" /\ CountSigN(bSig, b, Period) >= Threshold) =>
                   state[b] = "LOCKED_IN"

WNoActive ==
    ~(\E b \in known : state[b] = "ACTIVE")

WNoFailed ==
    ~(\E b \in known : state[b] = "FAILED")

WNoForkDiverge ==
    ~(\E b1, b2 \in known : Height[b1] = Height[b2] /\ state[b1] /= state[b2])

WNoDelayedMinAct ==
    ~(\E b \in known :
        /\ (Height[b] + 1) % Period = 0
        /\ PrevPeriodBound(b) /= NoBlk
        /\ state[PrevPeriodBound(b)] = "LOCKED_IN"
        /\ state[b] = "LOCKED_IN")

====
