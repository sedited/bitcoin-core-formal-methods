---- MODULE TransportConn ----
EXTENDS Naturals, FiniteSets

CONSTANTS
    PeerProto,
    ConnTypes,
    ProxyModes,
    AllowNetToggle,
    AllowEarlyBytes,
    AllowPostDisc,
    AllowFeatureNeg,
    Mut

VARIABLES
    netActive,
    connState,
    proto,
    connType,
    proxyMode,
    tStage,
    reconnType,
    reconnProxy,
    reconnUseV2,
    grantHeld,
    hsPhase,
    hsWtx,
    hsA2,
    origType,
    origProxy,
    hadV2Ready,
    hadRecvBytes,
    wasV1,
    connWasActive,
    reconnWasActive

vars == <<
    netActive, connState, proto, connType, proxyMode, tStage,
    reconnType, reconnProxy, reconnUseV2, grantHeld,
    hsPhase, hsWtx, hsA2,
    origType, origProxy, hadV2Ready, hadRecvBytes, wasV1,
    connWasActive, reconnWasActive
>>

HS == INSTANCE Handshake_If WITH
    Endpoints <- {"p1"},
    absPhase <- [e \in {"p1"} |-> hsPhase],
    absWtx <- [e \in {"p1"} |-> hsWtx],
    absA2 <- [e \in {"p1"} |-> hsA2],
    absRc <- [e \in {"p1"} |-> "none"]

TransportReady ==
    connState = "OPEN" /\ tStage \in {"V2_READY", "V1_READY"}

ShouldReconnV1 ==
    CASE Mut = "ignore_recv_empty" -> (proto = "V2" /\ tStage \in {"V2_SENT", "V2_PARTIAL"})
      [] Mut = "downgrade_after_v2" -> (proto = "V2" /\ tStage \in {"V2_SENT", "V2_READY"})
      [] Mut = "v1_reconn_loop" -> ((proto = "V2" /\ tStage = "V2_SENT") \/ proto = "V1")
      [] Mut = "drop_v1_reconn" -> FALSE
      [] OTHER -> (proto = "V2" /\ tStage = "V2_SENT")

Init ==
    /\ netActive = TRUE
    /\ connState = "NONE"
    /\ proto = "NONE"
    /\ connType = "NONE"
    /\ proxyMode = "NONE"
    /\ tStage = "NONE"
    /\ reconnType = "NONE"
    /\ reconnProxy = "NONE"
    /\ reconnUseV2 = FALSE
    /\ grantHeld = FALSE
    /\ hsPhase = "init"
    /\ hsWtx = FALSE
    /\ hsA2 = FALSE
    /\ origType = "NONE"
    /\ origProxy = "NONE"
    /\ hadV2Ready = FALSE
    /\ hadRecvBytes = FALSE
    /\ wasV1 = FALSE
    /\ connWasActive = FALSE
    /\ reconnWasActive = FALSE

OpenOutbound(ct, px) ==
    /\ ct \in ConnTypes
    /\ px \in ProxyModes
    /\ netActive
    /\ connState = "NONE"
    /\ reconnType = "NONE"
    /\ connState' = "OPEN"
    /\ proto' = "V2"
    /\ connType' = ct
    /\ proxyMode' = px
    /\ tStage' = "V2_WAIT"
    /\ grantHeld' = TRUE
    /\ hsPhase' = "init"
    /\ hsWtx' = FALSE
    /\ hsA2' = FALSE
    /\ origType' = ct
    /\ origProxy' = px
    /\ hadV2Ready' = FALSE
    /\ hadRecvBytes' = FALSE
    /\ wasV1' = FALSE
    /\ connWasActive' = netActive
    /\ UNCHANGED <<netActive, reconnType, reconnProxy, reconnUseV2, reconnWasActive>>

SendV2Handshake ==
    /\ connState = "OPEN"
    /\ proto = "V2"
    /\ tStage = "V2_WAIT"
    /\ tStage' = "V2_SENT"
    /\ UNCHANGED <<netActive, connState, proto, connType, proxyMode,
                   reconnType, reconnProxy, reconnUseV2, grantHeld,
                   hsPhase, hsWtx, hsA2,
                   origType, origProxy, hadV2Ready, hadRecvBytes, wasV1,
                   connWasActive, reconnWasActive>>

RecvEarlyBytes ==
    /\ AllowEarlyBytes
    /\ connState = "OPEN"
    /\ proto = "V2"
    /\ tStage = "V2_SENT"
    /\ tStage' = "V2_PARTIAL"
    /\ hadRecvBytes' = TRUE
    /\ UNCHANGED <<netActive, connState, proto, connType, proxyMode,
                   reconnType, reconnProxy, reconnUseV2, grantHeld,
                   hsPhase, hsWtx, hsA2,
                   origType, origProxy, hadV2Ready, wasV1,
                   connWasActive, reconnWasActive>>

CompleteV2Handshake ==
    /\ PeerProto = "v2"
    /\ connState = "OPEN"
    /\ proto = "V2"
    /\ tStage \in {"V2_SENT", "V2_PARTIAL"}
    /\ tStage' = "V2_READY"
    /\ hadV2Ready' = TRUE
    /\ hadRecvBytes' = TRUE
    /\ UNCHANGED <<netActive, connState, proto, connType, proxyMode,
                   reconnType, reconnProxy, reconnUseV2, grantHeld,
                   hsPhase, hsWtx, hsA2,
                   origType, origProxy, wasV1,
                   connWasActive, reconnWasActive>>

PeerCloseOnV2 ==
    /\ connState = "OPEN"
    /\ proto = "V2"
    /\ \/ (PeerProto = "v1" /\ tStage \in {"V2_SENT", "V2_PARTIAL"})
       \/ (AllowPostDisc /\ tStage \in {"V2_WAIT", "V2_SENT", "V2_PARTIAL", "V2_READY"})
    /\ connState' = "MARKED"
    /\ hsPhase' = "disc"
    /\ UNCHANGED <<netActive, proto, connType, proxyMode, tStage,
                   reconnType, reconnProxy, reconnUseV2, grantHeld,
                   hsWtx, hsA2,
                   origType, origProxy, hadV2Ready, hadRecvBytes, wasV1,
                   connWasActive, reconnWasActive>>

PeerCloseOnV1 ==
    /\ AllowPostDisc
    /\ connState = "OPEN"
    /\ proto = "V1"
    /\ connState' = "MARKED"
    /\ hsPhase' = "disc"
    /\ UNCHANGED <<netActive, proto, connType, proxyMode, tStage,
                   reconnType, reconnProxy, reconnUseV2, grantHeld,
                   hsWtx, hsA2,
                   origType, origProxy, hadV2Ready, hadRecvBytes, wasV1,
                   connWasActive, reconnWasActive>>

RecvVersion ==
    /\ TransportReady
    /\ hsPhase = "init"
    /\ hsPhase' = "ver"
    /\ UNCHANGED <<netActive, connState, proto, connType, proxyMode, tStage,
                   reconnType, reconnProxy, reconnUseV2, grantHeld,
                   hsWtx, hsA2,
                   origType, origProxy, hadV2Ready, hadRecvBytes, wasV1,
                   connWasActive, reconnWasActive>>

RecvWtxidRelay ==
    /\ AllowFeatureNeg
    /\ TransportReady
    /\ HS!CanAcceptNeg(hsPhase)
    /\ ~hsWtx
    /\ hsWtx' = TRUE
    /\ UNCHANGED <<netActive, connState, proto, connType, proxyMode, tStage,
                   reconnType, reconnProxy, reconnUseV2, grantHeld,
                   hsPhase, hsA2,
                   origType, origProxy, hadV2Ready, hadRecvBytes, wasV1,
                   connWasActive, reconnWasActive>>

RecvSendAddrV2 ==
    /\ AllowFeatureNeg
    /\ TransportReady
    /\ HS!CanAcceptNeg(hsPhase)
    /\ ~hsA2
    /\ hsA2' = TRUE
    /\ UNCHANGED <<netActive, connState, proto, connType, proxyMode, tStage,
                   reconnType, reconnProxy, reconnUseV2, grantHeld,
                   hsPhase, hsWtx,
                   origType, origProxy, hadV2Ready, hadRecvBytes, wasV1,
                   connWasActive, reconnWasActive>>

RecvVerack ==
    /\ TransportReady
    /\ HS!CanAcceptNeg(hsPhase)
    /\ hsPhase' = "conn"
    /\ UNCHANGED <<netActive, connState, proto, connType, proxyMode, tStage,
                   reconnType, reconnProxy, reconnUseV2, grantHeld,
                   hsWtx, hsA2,
                   origType, origProxy, hadV2Ready, hadRecvBytes, wasV1,
                   connWasActive, reconnWasActive>>

RecvPostVerackFeature ==
    /\ AllowFeatureNeg
    /\ AllowPostDisc
    /\ TransportReady
    /\ HS!CanAcceptPostVerack(hsPhase)
    /\ connState' = "MARKED"
    /\ hsPhase' = "disc"
    /\ UNCHANGED <<netActive, proto, connType, proxyMode, tStage,
                   reconnType, reconnProxy, reconnUseV2, grantHeld,
                   hsWtx, hsA2,
                   origType, origProxy, hadV2Ready, hadRecvBytes, wasV1,
                   connWasActive, reconnWasActive>>

ToggleNetworkActive ==
    /\ AllowNetToggle
    /\ netActive' = ~netActive
    /\ UNCHANGED <<connState, proto, connType, proxyMode, tStage,
                   reconnType, reconnProxy, reconnUseV2, grantHeld,
                   hsPhase, hsWtx, hsA2,
                   origType, origProxy, hadV2Ready, hadRecvBytes, wasV1,
                   connWasActive, reconnWasActive>>

DisconnectNodes ==
    /\ (connState = "MARKED" \/ (~netActive /\ connState = "OPEN"))
    /\ LET doReconn ==
               IF Mut = "reconn_when_inactive" THEN ShouldReconnV1
               ELSE (netActive /\ ShouldReconnV1)
       IN /\ connState' = "NONE"
          /\ proto' = "NONE"
          /\ connType' = "NONE"
          /\ proxyMode' = "NONE"
          /\ tStage' = "NONE"
          /\ hsPhase' = "init"
          /\ hsWtx' = FALSE
          /\ hsA2' = FALSE
          /\ connWasActive' = FALSE
          /\ IF doReconn THEN
                 /\ reconnType' = IF Mut = "lose_conn_type" THEN "FULL" ELSE connType
                 /\ reconnProxy' = IF Mut = "drop_proxy_override" THEN "DIRECT" ELSE proxyMode
                 /\ reconnUseV2' = (Mut = "reconn_stays_v2")
                 /\ reconnWasActive' = netActive
                 /\ grantHeld' = TRUE
                 /\ UNCHANGED <<netActive, origType, origProxy, hadV2Ready, hadRecvBytes, wasV1>>
             ELSE
                 /\ reconnType' = "NONE"
                 /\ reconnProxy' = "NONE"
                 /\ reconnUseV2' = FALSE
                 /\ reconnWasActive' = FALSE
                 /\ grantHeld' = FALSE
                 /\ origType' = "NONE"
                 /\ origProxy' = "NONE"
                 /\ hadV2Ready' = FALSE
                 /\ hadRecvBytes' = FALSE
                 /\ wasV1' = FALSE
                 /\ UNCHANGED netActive

PerformReconnections ==
    /\ reconnType # "NONE"
    /\ connState = "NONE"
    /\ reconnType' = "NONE"
    /\ reconnProxy' = "NONE"
    /\ reconnUseV2' = FALSE
    /\ reconnWasActive' = FALSE
    /\ IF netActive \/ Mut = "open_when_inactive" THEN
           /\ connState' = "OPEN"
           /\ proto' = IF reconnUseV2 THEN "V2" ELSE "V1"
           /\ connType' = reconnType
           /\ proxyMode' = reconnProxy
           /\ tStage' = IF reconnUseV2 THEN "V2_WAIT" ELSE "V1_READY"
           /\ grantHeld' = TRUE
           /\ hsPhase' = "init"
           /\ hsWtx' = FALSE
           /\ hsA2' = FALSE
           /\ wasV1' = IF reconnUseV2 THEN wasV1 ELSE TRUE
           /\ connWasActive' = netActive
           /\ UNCHANGED <<netActive, origType, origProxy, hadV2Ready, hadRecvBytes>>
       ELSE
           /\ connState' = "NONE"
           /\ proto' = "NONE"
           /\ connType' = "NONE"
           /\ proxyMode' = "NONE"
           /\ tStage' = "NONE"
           /\ grantHeld' = FALSE
           /\ hsPhase' = "init"
           /\ hsWtx' = FALSE
           /\ hsA2' = FALSE
           /\ origType' = "NONE"
           /\ origProxy' = "NONE"
           /\ hadV2Ready' = FALSE
           /\ hadRecvBytes' = FALSE
           /\ wasV1' = FALSE
           /\ connWasActive' = FALSE
           /\ UNCHANGED netActive

Next ==
    \/ \E ct \in ConnTypes, px \in ProxyModes : OpenOutbound(ct, px)
    \/ SendV2Handshake
    \/ RecvEarlyBytes
    \/ CompleteV2Handshake
    \/ PeerCloseOnV2
    \/ PeerCloseOnV1
    \/ RecvVersion
    \/ RecvWtxidRelay
    \/ RecvSendAddrV2
    \/ RecvVerack
    \/ RecvPostVerackFeature
    \/ ToggleNetworkActive
    \/ DisconnectNodes
    \/ PerformReconnections

Spec == Init /\ [][Next]_vars

LiveSpec ==
    Spec
    /\ WF_vars(\E ct \in ConnTypes, px \in ProxyModes : OpenOutbound(ct, px))
    /\ WF_vars(SendV2Handshake)
    /\ WF_vars(CompleteV2Handshake)
    /\ WF_vars(PeerCloseOnV2)
    /\ WF_vars(RecvVersion)
    /\ WF_vars(RecvVerack)
    /\ WF_vars(DisconnectNodes)
    /\ WF_vars(PerformReconnections)

TypeOK ==
    /\ netActive \in BOOLEAN
    /\ connState \in {"NONE", "OPEN", "MARKED"}
    /\ proto \in {"NONE", "V2", "V1"}
    /\ connType \in {"NONE", "FULL", "BLOCK"}
    /\ proxyMode \in {"NONE", "DIRECT", "PROXY"}
    /\ tStage \in {"NONE", "V2_WAIT", "V2_SENT", "V2_PARTIAL", "V2_READY", "V1_READY"}
    /\ reconnType \in {"NONE", "FULL", "BLOCK"}
    /\ reconnProxy \in {"NONE", "DIRECT", "PROXY"}
    /\ reconnUseV2 \in BOOLEAN
    /\ grantHeld \in BOOLEAN
    /\ hsPhase \in {"init", "ver", "conn", "disc"}
    /\ hsWtx \in BOOLEAN
    /\ hsA2 \in BOOLEAN
    /\ origType \in {"NONE", "FULL", "BLOCK"}
    /\ origProxy \in {"NONE", "DIRECT", "PROXY"}
    /\ hadV2Ready \in BOOLEAN
    /\ hadRecvBytes \in BOOLEAN
    /\ wasV1 \in BOOLEAN
    /\ connWasActive \in BOOLEAN
    /\ reconnWasActive \in BOOLEAN

NoDowngradeAfterV2Handshake ==
    hadV2Ready => (reconnType = "NONE" /\ proto # "V1")

NoDowngradeAfterAnyRecv ==
    hadRecvBytes => (reconnType = "NONE" /\ proto # "V1")

ReconnectPreservesConnTypeAndProxy ==
    /\ (reconnType # "NONE") => (reconnType = origType /\ reconnProxy = origProxy /\ ~reconnUseV2)
    /\ (proto = "V1") => (connType = origType /\ proxyMode = origProxy)

NoReconnectWhenNetworkInactive ==
    /\ (reconnType # "NONE") => reconnWasActive
    /\ (connState # "NONE") => connWasActive

NoV1ReconnectLoop ==
    wasV1 => (reconnType = "NONE")

GrantConserved ==
    /\ (grantHeld <=> (connState # "NONE" \/ reconnType # "NONE"))
    /\ ~(connState # "NONE" /\ reconnType # "NONE")

HandshakeRequiresReadyTransport ==
    (hsPhase \in {"ver", "conn"}) => (connState = "OPEN" /\ tStage \in {"V2_READY", "V1_READY"})

FeatureNegRequiresVersion ==
    (hsWtx \/ hsA2) => (hsPhase # "init")

EventuallyHandshaked ==
    <>(HS!IsHandshaked(hsPhase))

ReconnAlwaysDrained ==
    [](reconnType # "NONE" => <>(reconnType = "NONE"))

WNoV1BlockProxyHandshake ==
    ~(HS!IsHandshaked(hsPhase) /\ proto = "V1" /\ connType = "BLOCK" /\ proxyMode = "PROXY" /\ hsWtx /\ hsA2)

WNoV2FullProxyHandshake ==
    ~(HS!IsHandshaked(hsPhase) /\ proto = "V2" /\ connType = "FULL" /\ proxyMode = "PROXY" /\ hsWtx /\ hsA2)

====
