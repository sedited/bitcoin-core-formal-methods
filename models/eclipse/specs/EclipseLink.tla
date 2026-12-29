---- MODULE EclipseLink ----
EXTENDS Eclipse

VARIABLE act

LinkInit == Init /\ act = <<"init">>

LinkRestart ==
    \/ (ShutdownSaveAnchors /\ act' = <<"ShutdownSaveAnchors">>)
    \/ (RestartLoadAnchors /\ act' = <<"RestartLoadAnchors">>)
    \/ \E a \in AdvPeers :
        \/ (AdvAddrFlood(a) /\ act' = <<"AdvAddrFlood", a>>)
        \/ (FeelerGood(a) /\ act' = <<"FeelerGood", a>>)
        \/ (FeelerCollide(a) /\ act' = <<"FeelerCollide", a>>)
        \/ (ResolveTriedCollision(a) /\ act' = <<"ResolveTriedCollision", a>>)
    \/ \E p \in Peers :
        \/ (OpenAnchor(p) /\ act' = <<"OpenAnchor", p>>)
        \/ (OpenFull(p) /\ act' = <<"OpenFull", p>>)
        \/ (OpenBlockRelay(p) /\ act' = <<"OpenBlockRelay", p>>)
        \/ (DropFullPeer(p) /\ act' = <<"DropFullPeer", p>>)

LinkRotation ==
    \/ (RotMarkStale /\ act' = <<"RotMarkStale">>)
    \/ (RotCheckStaleTip /\ act' = <<"RotCheckStaleTip">>)
    \/ (RotEvictExtraFull /\ act' = <<"RotEvictExtraFull">>)
    \/ (RotEvictExtraBlock /\ act' = <<"RotEvictExtraBlock">>)
    \/ \E p \in Peers :
        \/ (RotAnnounceTip(p) /\ act' = <<"RotAnnounceTip", p>>)
        \/ (RotAnnounceNext(p) /\ act' = <<"RotAnnounceNext", p>>)
        \/ (RotRequestBlock(p) /\ act' = <<"RotRequestBlock", p>>)
        \/ (RotDeliverHonestBlock(p) /\ act' = <<"RotDeliverHonestBlock", p>>)
        \/ (RotHbDeliver(p) /\ act' = <<"RotHbDeliver", p>>)
        \/ (RotArmStall(p) /\ act' = <<"RotArmStall", p>>)
        \/ (RotStallDisconnect(p) /\ act' = <<"RotStallDisconnect", p>>)
        \/ (RotOpenFullRegular(p) /\ act' = <<"RotOpenFullRegular", p>>)
        \/ (RotOpenFullExtra(p) /\ act' = <<"RotOpenFullExtra", p>>)
        \/ (RotOpenBlock(p) /\ act' = <<"RotOpenBlock", p>>)
        \/ (RotChainSyncEvict(p) /\ act' = <<"RotChainSyncEvict", p>>)
        \/ (RotFinalizeDisconnect(p) /\ act' = <<"RotFinalizeDisconnect", p>>)

LinkHbStall ==
    \/ (HbArmHdrTimeout /\ act' = <<"HbArmHdrTimeout">>)
    \/ (HbTimeoutHeadersSync /\ act' = <<"HbTimeoutHeadersSync">>)
    \/ (HbStartInbEvict /\ act' = <<"HbStartInbEvict">>)
    \/ (HbApplyInbEvict /\ act' = <<"HbApplyInbEvict">>)
    \/ \E p \in Peers :
        \/ (HbStartHeadersSync(p) /\ act' = <<"HbStartHeadersSync", p>>)
        \/ (HbAdvLowWorkHeaders(p) /\ act' = <<"HbAdvLowWorkHeaders", p>>)
        \/ (HbHonestPreSync(p) /\ act' = <<"HbHonestPreSync", p>>)
        \/ (HbHonestRedownload(p) /\ act' = <<"HbHonestRedownload", p>>)
        \/ (HbAdvDeliverBlock(p) /\ act' = <<"HbAdvDeliverBlock", p>>)
        \/ (HbAdvCmpctWithhold(p) /\ act' = <<"HbAdvCmpctWithhold", p>>)
        \/ (HbHonestCmpct(p) /\ act' = <<"HbHonestCmpct", p>>)
        \/ (HbCmpctFailFallback(p) /\ act' = <<"HbCmpctFailFallback", p>>)
        \/ (HbRequestFullBlock(p) /\ act' = <<"HbRequestFullBlock", p>>)
        \/ (HbHonestDeliverBlock(p) /\ act' = <<"HbHonestDeliverBlock", p>>)
        \/ (HbArmStall(p) /\ act' = <<"HbArmStall", p>>)
        \/ (HbStallDisconnect(p) /\ act' = <<"HbStallDisconnect", p>>)
        \/ (HbAdvConnectInb(p) /\ act' = <<"HbAdvConnectInb", p>>)
        \/ (HbPickInbEvict(p) /\ act' = <<"HbPickInbEvict", p>>)

LinkNext ==
    \/ LinkRestart
    \/ LinkRotation
    \/ LinkHbStall

LinkRotStale ==
    \/ (RotMarkStale /\ act' = <<"RotMarkStale">>)
    \/ (RotCheckStaleTip /\ act' = <<"RotCheckStaleTip">>)
    \/ (RotEvictExtraFull /\ act' = <<"RotEvictExtraFull">>)
    \/ (RotEvictExtraBlock /\ act' = <<"RotEvictExtraBlock">>)
    \/ \E p \in {"a1", "a2", "a3"} :
        \/ (RotAnnounceTip(p) /\ act' = <<"RotAnnounceTip", p>>)
    \/ \E p \in {"a1", "h1"} :
        \/ (RotAnnounceNext(p) /\ act' = <<"RotAnnounceNext", p>>)
    \/ \E p \in HonPeers :
        \/ (RotOpenFullExtra(p) /\ act' = <<"RotOpenFullExtra", p>>)
        \/ (RotRequestBlock(p) /\ act' = <<"RotRequestBlock", p>>)
        \/ (RotDeliverHonestBlock(p) /\ act' = <<"RotDeliverHonestBlock", p>>)
    \/ \E p \in Peers :
        \/ (RotOpenBlock(p) /\ act' = <<"RotOpenBlock", p>>)
        \/ (RotFinalizeDisconnect(p) /\ act' = <<"RotFinalizeDisconnect", p>>)

LinkRotStall ==
    \/ \E p \in {"a1", "a3", "h1"} :
        \/ (RotAnnounceNext(p) /\ act' = <<"RotAnnounceNext", p>>)
        \/ (RotRequestBlock(p) /\ act' = <<"RotRequestBlock", p>>)
        \/ (RotFinalizeDisconnect(p) /\ act' = <<"RotFinalizeDisconnect", p>>)
    \/ \E p \in {"a1", "a3"} :
        \/ (RotArmStall(p) /\ act' = <<"RotArmStall", p>>)
        \/ (RotStallDisconnect(p) /\ act' = <<"RotStallDisconnect", p>>)
    \/ \E p \in HonPeers :
        \/ (RotOpenFullRegular(p) /\ act' = <<"RotOpenFullRegular", p>>)
        \/ (RotOpenBlock(p) /\ act' = <<"RotOpenBlock", p>>)
        \/ (RotDeliverHonestBlock(p) /\ act' = <<"RotDeliverHonestBlock", p>>)

LinkRotChainSync ==
    \/ \E p \in {"a1", "a2", "a3"} :
        \/ (RotAnnounceTip(p) /\ act' = <<"RotAnnounceTip", p>>)
        \/ (RotChainSyncEvict(p) /\ act' = <<"RotChainSyncEvict", p>>)
        \/ (RotFinalizeDisconnect(p) /\ act' = <<"RotFinalizeDisconnect", p>>)
    \/ \E p \in HonPeers :
        \/ (RotOpenFullRegular(p) /\ act' = <<"RotOpenFullRegular", p>>)
        \/ (RotOpenBlock(p) /\ act' = <<"RotOpenBlock", p>>)
        \/ (RotAnnounceNext(p) /\ act' = <<"RotAnnounceNext", p>>)
        \/ (RotRequestBlock(p) /\ act' = <<"RotRequestBlock", p>>)
        \/ (RotDeliverHonestBlock(p) /\ act' = <<"RotDeliverHonestBlock", p>>)

LinkSpec == LinkInit /\ [][LinkNext]_<<vars, act>>
LinkRotStaleSpec == LinkInit /\ [][LinkRotStale]_<<vars, act>>
LinkRotStallSpec == LinkInit /\ [][LinkRotStall]_<<vars, act>>
LinkRotChainSyncSpec == LinkInit /\ [][LinkRotChainSync]_<<vars, act>>

====
