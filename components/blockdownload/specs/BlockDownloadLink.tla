---- MODULE BlockDownloadLink ----
EXTENDS BlockDownload

CONSTANT MutFetchFail

VARIABLE act

linkVars == <<vars, act>>

LinkInit == Init /\ act = [k |-> "Init", p |-> "", b |-> 0, o |-> "", ok |-> TRUE]

Did(k, p, b, o) == act' = [k |-> k, p |-> p, b |-> b, o |-> o, ok |-> TRUE]

DoRequest(p) == (Request(p) \/ RequestIdle(p)) /\ Did("Request", p, 0, "")
DoDeliver(p, b) == Deliver(p, b) /\ Did("Deliver", p, b, "")
DoCmpct(p, b, o) == CmpctOutcome(p, b, o) /\ Did("Cmpct", p, b, o)
DoUnsolicited(p, b) == Unsolicited(p, b) /\ Did("Unsolicited", p, b, "")
DoDirectFetch(p, b) == DirectFetch(p, b) /\ Did("DirectFetch", p, b, "")
DoAnnounce(p, b) == Announce(p, b) /\ Did("Announce", p, b, "")
DoInv(p, b) == Inv(p, b) /\ Did("Inv", p, b, "")
DoReject(p, b) == Reject(p, b) /\ Did("Reject", p, b, "")
DoFetchBlock(p, b) == FetchBlock(p, b) /\ act' = [k |-> "FetchBlock", p |-> p, b |-> b, o |-> "", ok |-> IF MutFetchFail THEN FALSE ELSE (conn[p] /\ ready[p])]
DoCompleteHandshake(p) == CompleteHandshake(p) /\ Did("CompleteHandshake", p, 0, "")
DoStallTimeout(p) == StallTimeout(p) /\ Did("StallTimeout", p, 0, "")
DoDlTimeout(p) == DlTimeout(p) /\ Did("DlTimeout", p, 0, "")
DoLeave(p) == Leave(p) /\ Did("Leave", p, 0, "")

LinkNext ==
    \E p \in Peers :
        \/ DoRequest(p) \/ DoStallTimeout(p) \/ DoDlTimeout(p) \/ DoLeave(p) \/ DoCompleteHandshake(p)
        \/ \E b \in Blocks : DoFetchBlock(p, b)
        \/ \E b \in Blocks : \/ DoDeliver(p, b) \/ DoUnsolicited(p, b)
                             \/ DoDirectFetch(p, b) \/ DoAnnounce(p, b) \/ DoInv(p, b) \/ DoReject(p, b)
        \/ \E b \in Blocks, o \in CmpctOutcomes : DoCmpct(p, b, o)

LinkSpec == LinkInit /\ [][LinkNext]_linkVars

====
