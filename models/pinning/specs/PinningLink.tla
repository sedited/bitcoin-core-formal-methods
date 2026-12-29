---- MODULE PinningLink ----
EXTENDS Pinning

BusyA == "A" \in cOrph /\ cRecon # {}

LinkHAnnounceP == TRUE /\ HAnnounceP
LinkAAnnounceP == ~BusyA /\ AAnnounceP("A")
LinkAAnnounceC == ~BusyA /\ AAnnounceC("A")
LinkGetReqH == TRUE /\ GetReq("H")
LinkGetReqA == TRUE /\ GetReq("A")
LinkTickReqTimeout == TRUE /\ TickReqTimeout
LinkANotFoundP == ~BusyA /\ ANotFoundP("A")
LinkASendPmal == ~BusyA /\ ASendPmal("A")
LinkHSendC == TRUE /\ HSendC
LinkReconsiderC == TRUE /\ ReconsiderC
LinkSendPH == TRUE /\ SendP("H")
LinkSendPA == ~BusyA /\ SendP("A")
LinkAFloodOrph == ~BusyA /\ AFloodOrph("A")
LinkASendPJ == TRUE /\ ASendPJ
LinkASendJDiag == TRUE /\ ASendJDiag
LinkASendF1 == TRUE /\ ASendFiller("F1")
LinkASendF2 == TRUE /\ ASendFiller("F2")
LinkASendEphemeralBad == TRUE /\ ASendEphemeralBad
LinkHSendEphemeralOk == TRUE /\ HSendEphemeralOk
LinkRebuildTemplate == TRUE /\ RebuildTemplate
LinkConnectBlkA == TRUE /\ ConnectBlkA
LinkASendJ2 == TRUE /\ ASendJ2
LinkReorgToBlkB2 == TRUE /\ ReorgToBlkB2
LinkConnectBlkB3 == TRUE /\ ConnectBlkB3

LinkNext ==
    \/ LinkHAnnounceP
    \/ LinkAAnnounceP
    \/ LinkAAnnounceC
    \/ LinkGetReqH
    \/ LinkGetReqA
    \/ LinkTickReqTimeout
    \/ LinkANotFoundP
    \/ LinkASendPmal
    \/ LinkHSendC
    \/ LinkReconsiderC
    \/ LinkSendPH
    \/ LinkSendPA
    \/ LinkAFloodOrph
    \/ LinkASendPJ
    \/ LinkASendJDiag
    \/ LinkASendF1
    \/ LinkASendF2
    \/ LinkASendEphemeralBad
    \/ LinkHSendEphemeralOk
    \/ LinkRebuildTemplate
    \/ LinkConnectBlkA
    \/ LinkASendJ2
    \/ LinkReorgToBlkB2
    \/ LinkConnectBlkB3

LinkMainNext ==
    \/ LinkHAnnounceP
    \/ LinkAAnnounceP
    \/ LinkAAnnounceC
    \/ LinkGetReqH
    \/ LinkGetReqA
    \/ LinkTickReqTimeout
    \/ LinkANotFoundP
    \/ LinkASendPmal
    \/ LinkHSendC
    \/ LinkReconsiderC
    \/ LinkSendPH
    \/ LinkSendPA
    \/ LinkAFloodOrph
    \/ LinkASendPJ
    \/ LinkASendJDiag
    \/ LinkASendF1
    \/ LinkRebuildTemplate

LinkDustNext ==
    \/ LinkASendPJ
    \/ LinkHSendC
    \/ LinkASendF1
    \/ LinkASendEphemeralBad
    \/ LinkHSendEphemeralOk
    \/ LinkRebuildTemplate

LinkTrimNext ==
    \/ LinkHAnnounceP
    \/ LinkAAnnounceP
    \/ LinkAAnnounceC
    \/ LinkGetReqH
    \/ LinkGetReqA
    \/ LinkHSendC
    \/ LinkReconsiderC
    \/ LinkSendPH
    \/ LinkSendPA
    \/ LinkASendPJ
    \/ LinkASendJDiag
    \/ LinkASendF1
    \/ LinkASendF2
    \/ LinkRebuildTemplate

LinkSpec == Init /\ [][LinkNext]_vars
LinkMainSpec == Init /\ [][LinkMainNext]_vars
LinkDustSpec == Init /\ [][LinkDustNext]_vars
LinkTrimSpec == Init /\ [][LinkTrimNext]_vars

====
