---- MODULE CmpctBlockRef ----
EXTENDS CmpctBlock

AbsInflight == Elems(inflight)
AbsPbPeers == {p \in Peers : entry[p] = "pb"}

If == INSTANCE CmpctBlock_If WITH
    Peers <- Peers,
    MaxInflight <- MaxInflight,
    absHave <- have,
    absInflight <- AbsInflight,
    absPbPeers <- AbsPbPeers,
    absPunished <- punished,
    absWrong <- wrong

RefTypeOK == If!AbsTypeOK
RefInflightBound == If!AbsInflightBound
RefNoWrongBlock == If!AbsNoWrongBlock
RefHaveClearsInflight == If!AbsHaveClearsInflight
RefHelpers ==
    /\ \A p \in Peers :
         If!EqualWorkFallback(EqWorkCheckOn /\ EqualWork, entry[p] /= "none")
           = (EqWorkCheckOn /\ EqualWork /\ entry[p] /= "none")
    /\ \A p \in Peers :
         If!CanUseCmpctRecon(have, EqWorkCheckOn /\ EqualWork, entry[p] /= "none", p \in HB)
           = (~have /\ ~(EqWorkCheckOn /\ EqualWork) /\ (entry[p] /= "none" \/ p \in HB))
    /\ If!InitOutcomeAction("INVALID", TRUE, FallbackOn, FailedBenignOn) = "punish"
    /\ If!InitOutcomeAction("FAILED", TRUE, FallbackOn, FailedBenignOn)
         = (IF ~FailedBenignOn THEN "punish" ELSE IF FallbackOn THEN "fallback" ELSE "drop")
    /\ If!FillOutcomeAction("FAILED", TRUE, FallbackOn, FailedBenignOn)
         = (IF ~FailedBenignOn THEN "punish" ELSE IF FallbackOn THEN "fallback" ELSE "drop")
    /\ If!ExtraPoolNextIdx(exIt, MaxExtra) = (IF MaxExtra = 0 THEN 0 ELSE (exIt + 1) % MaxExtra)
RefSpec == If!AbsSpec

====
