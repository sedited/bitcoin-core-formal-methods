---- MODULE AddrMan_If ----
EXTENDS Naturals, Integers, FiniteSets

CONSTANTS Addrs, MaxColl, Retries

VARIABLES absNew, absTried, absCollisions, absDeadColl

absVars == <<absNew, absTried, absCollisions, absDeadColl>>

CollisionDecision(oldFresh, oldTriedRecent, oldTryPastGrace, newPastGrace) ==
    IF oldFresh THEN "keep"
    ELSE IF oldTriedRecent THEN (IF oldTryPastGrace THEN "replace" ELSE "defer")
    ELSE IF newPastGrace THEN "replace"
    ELSE "defer"

IsTerribleRule(now, nTime, lastTry, lastSuccess, attempts) ==
    IF lastTry > 0 /\ now - lastTry = 0 THEN FALSE
    ELSE IF nTime > now THEN TRUE
    ELSE IF now - nTime > 720 THEN TRUE
    ELSE IF lastSuccess = 0 /\ attempts >= Retries THEN TRUE
    ELSE IF (lastSuccess = 0 \/ now - lastSuccess > 168) /\ attempts >= 10 THEN TRUE
    ELSE FALSE

ShouldCountAttempt(countFail, lastCountAtt, lastGood) ==
    countFail /\ lastCountAtt < lastGood

AbsInit ==
    /\ absNew = {}
    /\ absTried = {}
    /\ absCollisions = {}
    /\ absDeadColl = 0

AbsTypeOK ==
    /\ absNew \subseteq Addrs
    /\ absTried \subseteq Addrs
    /\ absCollisions \subseteq Addrs
    /\ absDeadColl \in 0..MaxColl

AbsDisjointTables ==
    absNew \cap absTried = {}

AbsCollisionBounds ==
    /\ Cardinality(absCollisions) + absDeadColl <= MaxColl
    /\ absCollisions \subseteq absNew

AbsAdd(a) ==
    /\ a \in Addrs
    /\ a \notin (absNew \cup absTried)
    /\ \E ev \in SUBSET absNew :
         /\ Cardinality(ev) <= 1
         /\ absNew' = (absNew \ ev) \cup {a}
         /\ absCollisions' = absCollisions \ ev
         /\ absDeadColl' = absDeadColl + Cardinality(absCollisions \cap ev)
    /\ UNCHANGED absTried

AbsGoodDirect(a) ==
    /\ a \in absNew
    /\ a \notin absCollisions
    /\ absTried' = absTried \cup {a}
    /\ absNew' = absNew \ {a}
    /\ UNCHANGED <<absCollisions, absDeadColl>>

AbsGoodCollide(a) ==
    /\ a \in absNew
    /\ absTried # {}
    /\ absCollisions' = IF a \notin absCollisions /\ Cardinality(absCollisions) + absDeadColl < MaxColl
                        THEN absCollisions \cup {a} ELSE absCollisions
    /\ UNCHANGED <<absNew, absTried, absDeadColl>>

AbsReplaceTried(a, old) ==
    /\ a \in absCollisions
    /\ a \in absNew
    /\ old \in absTried
    /\ \E ev \in SUBSET (absNew \ {a}) :
         /\ Cardinality(ev) <= 1
         /\ absTried' = (absTried \ {old}) \cup {a}
         /\ absNew' = ((absNew \ {a}) \ ev) \cup {old}
         /\ absCollisions' = (absCollisions \ {a}) \ ev
         /\ absDeadColl' = absDeadColl + Cardinality((absCollisions \ {a}) \cap ev)

AbsResolveKeep(a) ==
    /\ a \in absCollisions
    /\ absCollisions' = absCollisions \ {a}
    /\ UNCHANGED <<absNew, absTried, absDeadColl>>

AbsResolveDead ==
    /\ absDeadColl > 0
    /\ absDeadColl' = absDeadColl - 1
    /\ UNCHANGED <<absNew, absTried, absCollisions>>

AbsResolvePass ==
    /\ absCollisions # {} \/ absDeadColl > 0
    /\ Cardinality(absTried') = Cardinality(absTried)
    /\ absTried' \ absTried \subseteq absCollisions
    /\ (absTried' \ absTried) \cap absCollisions' = {}
    /\ ((absTried \ absTried') # {} => (absTried \ absTried') \cap absNew' # {})
    /\ absCollisions' \subseteq absCollisions
    /\ absNew' \cup absTried' \subseteq absNew \cup absTried
    /\ absNew' \cap absTried' = {}
    /\ absCollisions' \subseteq absNew'
    /\ Cardinality((absNew \cup absTried) \ (absNew' \cup absTried')) <= Cardinality(absTried' \ absTried)
    /\ absDeadColl' >= 0
    /\ Cardinality(absCollisions') + absDeadColl' <= Cardinality(absCollisions) + absDeadColl

AbsNext ==
    \/ AbsResolveDead
    \/ AbsResolvePass
    \/ \E a \in Addrs :
         \/ AbsAdd(a)
         \/ AbsGoodDirect(a)
         \/ AbsGoodCollide(a)
         \/ AbsResolveKeep(a)
         \/ \E old \in Addrs : AbsReplaceTried(a, old)

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
