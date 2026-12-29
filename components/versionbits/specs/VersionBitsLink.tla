---- MODULE VersionBitsLink ----
EXTENDS VersionBits

VARIABLE linkStats

lvars == <<vars, linkStats>>

EmptyLinkStats == [
    elapsed |-> 0,
    count |-> 0,
    possible |-> FALSE,
    sigNext |-> FALSE,
    infoCur |-> "NONE",
    infoNext |-> "NONE",
    infoSince |-> -1,
    infoActSince |-> -1
]

LinkInit ==
    /\ Init
    /\ linkStats = EmptyLinkStats

LMineBlock(b, sig, dt) ==
    /\ MineBlock(b, sig, dt)
    /\ linkStats' = EmptyLinkStats

LQueryState(b) ==
    /\ QueryState(b)
    /\ LET el == 1 + (Height[b] % Period)
           cnt == CountSigN(bSig, b, el)
           poss == (Period - Threshold) >= (el - cnt)
           r == EvalStateCached(bTime, bSig, cache, b)
       IN linkStats' = [
            elapsed |-> el,
            count |-> cnt,
            possible |-> poss,
            sigNext |-> (r.st \in {"STARTED", "LOCKED_IN"}),
            infoCur |-> "NONE",
            infoNext |-> "NONE",
            infoSince |-> -1,
            infoActSince |-> -1
          ]

LClearCache ==
    /\ ClearCache
    /\ linkStats' = EmptyLinkStats

LQueryDeployStatus(b) ==
    /\ QueryDeployStatus(b)
    /\ LET el == 1 + (Height[b] % Period)
           cnt == CountSigN(bSig, b, el)
           poss == (Period - Threshold) >= (el - cnt)
           atArg == IF Mut = "active_at_self" THEN b ELSE Par[b]
           rAt == EvalStateCached(bTime, bSig, cache, atArg)
           rAft == EvalStateCached(bTime, bSig, rAt.c, b)
           rSh == EvalSinceCached(bTime, bSig, rAft.c, atArg)
           actSince == IF rAt.st = "ACTIVE" THEN rSh.sh
                       ELSE IF rAft.st = "ACTIVE" THEN Height[b] + 1
                       ELSE -1
       IN linkStats' = [
            elapsed |-> el,
            count |-> cnt,
            possible |-> poss,
            sigNext |-> (rAft.st \in {"STARTED", "LOCKED_IN"}),
            infoCur |-> rAt.st,
            infoNext |-> rAft.st,
            infoSince |-> rSh.sh,
            infoActSince |-> actSince
          ]

LinkTypeOK ==
    /\ TypeOK
    /\ linkStats.elapsed \in 0..Period
    /\ linkStats.count \in 0..Period
    /\ linkStats.possible \in BOOLEAN
    /\ linkStats.sigNext \in BOOLEAN
    /\ linkStats.infoCur \in CacheVals
    /\ linkStats.infoNext \in CacheVals
    /\ linkStats.infoSince >= -1
    /\ linkStats.infoActSince >= -1

====
