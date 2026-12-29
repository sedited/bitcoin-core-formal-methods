---- MODULE OutboundRef ----
EXTENDS Outbound

If == INSTANCE Outbound_If WITH
    Peers <- Peers,
    MaxFull <- MaxFull,
    MaxBlock <- MaxBlock,
    MaxProtect <- MaxProtect,
    absSt <- st,
    absProt <- prot,
    absNProt <- nprot,
    absTryNew <- tryNew,
    absCause <- cause

RefTypeOK == If!AbsTypeOK
RefProtCount == If!AbsProtCount
RefProtectedNotEvicted == If!AbsProtectedNotEvicted
RefHelpers ==
    /\ (Act(Blk) # {} => If!YoungestById(Act(Blk), cid) = Youngest(Act(Blk)))
    /\ (Cardinality(Act(Blk)) > MaxBlock =>
          If!PickExtraBlockVictim(Act(Blk), cid, btime, BlockTimeOn) =
            (LET y == Youngest(Act(Blk))
             IN IF Cardinality(Act(Blk)) = 1 THEN (IF BlockTimeOn /\ btime[y] > 0 THEN "none" ELSE y)
                ELSE LET n == Youngest(Act(Blk) \ {y})
                     IN IF BlockTimeOn /\ btime[y] > btime[n] THEN n ELSE y))
    /\ (Act(Full) # {} =>
          If!PickExtraFullVictim(Act(Full), ann, cid) =
            (CHOOSE q \in Act(Full) : \A r \in Act(Full) : ann[q] < ann[r] \/ (ann[q] = ann[r] /\ cid[q] >= cid[r])))
    /\ \A p \in Peers :
         If!CanProtectPeer(Kind[p] = "full", nprot, MaxProtect, best[p], tip, prot[p])
           = (Kind[p] = "full" /\ nprot < MaxProtect /\ best[p] >= tip /\ ~prot[p])
    /\ \A p \in Peers : If!ChainSyncBehind(best[p], tip) = (best[p] < tip)
    /\ If!NormRank(Peers, ann) = Norm(ann)
RefSpec == If!AbsSpec

====
