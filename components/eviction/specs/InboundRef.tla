---- MODULE InboundRef ----
EXTENDS Inbound

If == INSTANCE Inbound_If WITH
    Peers <- Peers,
    MaxIn <- MaxIn,
    absPhase <- ph,
    absEligible <- e0,
    absRemaining <- rest,
    absVictim <- res,
    absCount <- Len(order)

InbMap == [p \in Peers |-> A(p).inb]
NoBanMap == [p \in Peers |-> A(p).noban]
PrefMap == [p \in Peers |-> A(p).pref]

RefTypeOK == If!AbsTypeOK
RefVictimEligible == If!AbsVictimEligible
RefHelpers ==
    /\ If!EligibleCandidates(Range(order), InbMap, NoBanMap) = Eligible
    /\ (rest # {} => If!PreferEvictPool(rest, PrefMap, PreferOn) = Final(rest, PreferOn))
    /\ (rest # {} => If!OldestByPos(rest, pos) = Oldest(rest))
    /\ (rest # {} => If!YoungestByPos(rest, pos) = Young(rest))
RefSpec == If!AbsSpec

====
