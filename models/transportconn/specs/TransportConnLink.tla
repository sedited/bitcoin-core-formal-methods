---- MODULE TransportConnLink ----
EXTENDS TransportConn

VARIABLE act

linkVars == <<vars, act>>

LinkInit == Init /\ act = <<"init">>

LinkNext ==
    \/ \E ct \in ConnTypes, px \in ProxyModes : OpenOutbound(ct, px) /\ act' = <<"OpenOutbound", ct, px>>
    \/ (SendV2Handshake /\ act' = <<"SendV2Handshake">>)
    \/ (RecvEarlyBytes /\ act' = <<"RecvEarlyBytes">>)
    \/ (CompleteV2Handshake /\ act' = <<"CompleteV2Handshake">>)
    \/ (PeerCloseOnV2 /\ act' = <<"PeerCloseOnV2">>)
    \/ (PeerCloseOnV1 /\ act' = <<"PeerCloseOnV1">>)
    \/ (RecvVersion /\ act' = <<"RecvVersion">>)
    \/ (RecvWtxidRelay /\ act' = <<"RecvWtxidRelay">>)
    \/ (RecvSendAddrV2 /\ act' = <<"RecvSendAddrV2">>)
    \/ (RecvVerack /\ act' = <<"RecvVerack">>)
    \/ (RecvPostVerackFeature /\ act' = <<"RecvPostVerackFeature">>)
    \/ (ToggleNetworkActive /\ act' = <<"ToggleNetworkActive">>)
    \/ (DisconnectNodes /\ act' = <<"DisconnectNodes">>)
    \/ (PerformReconnections /\ act' = <<"PerformReconnections">>)

LinkSpec == LinkInit /\ [][LinkNext]_linkVars

====
