---- MODULE AddrManRef ----
EXTENDS AddrMan

AbsNew == {a \in Addrs : refCount[a] > 0}
AbsTried == {a \in Addrs : inTried[a]}

If == INSTANCE AddrMan_If WITH
    Addrs <- Addrs,
    MaxColl <- MaxColl,
    Retries <- Retries,
    absNew <- AbsNew,
    absTried <- AbsTried,
    absCollisions <- collisions,
    absDeadColl <- deadCollisions

RefTypeOK == If!AbsTypeOK
RefDisjointTables == If!AbsDisjointTables
RefCollisionBounds == If!AbsCollisionBounds

RefHelpers ==
    /\ \A a \in Addrs :
         /\ If!IsTerribleRule(now, nTime[a], lastTry[a], lastSuccess[a], attempts[a]) = IsTerrible(a)
         /\ (attempts[a] > 0 => lastCountAtt[a] >= 1)
    /\ \A a \in collisions :
         LET old == triedTbl[TSlot[a]]
             dec == If!CollisionDecision(
                        Since(lastSuccess[old]) < ReplaceWin,
                        lastTry[old] > 0 /\ Since(lastTry[old]) < ReplaceWin,
                        now - lastTry[old] >= 1,
                        Since(lastSuccess[a]) >= 1)
             res == ResolveAt(St, a)
         IN /\ dec \in {"keep", "replace", "defer"}
            /\ (dec = "keep" => ~res.inTried[a] /\ res.inTried[old] /\ a \notin res.coll)
            /\ (dec = "replace" => res.inTried[a] /\ ~res.inTried[old] /\ a \notin res.coll)
            /\ (dec = "defer" => res = St /\ a \in res.coll)

RefActionMatch ==
    /\ \A a \in Addrs, cf \in BOOLEAN :
         (Attempt(a, cf) /\ Present(a)) =>
           attempts'[a] = attempts[a] + (IF If!ShouldCountAttempt(cf, lastCountAtt[a], lastGood) THEN 1 ELSE 0)
    /\ \A a \in Addrs, d \in AddOffs, sv \in AddSvc :
         Add(a, d, sv) => (If!AbsAdd(a) \/ UNCHANGED If!absVars)
    /\ \A a \in Addrs :
         Good(a) => (If!AbsGoodDirect(a) \/ If!AbsGoodCollide(a) \/ UNCHANGED If!absVars)
    /\ (Resolve => If!AbsResolvePass)

RefSpec == If!AbsSpec /\ [][RefActionMatch]_vars

====
