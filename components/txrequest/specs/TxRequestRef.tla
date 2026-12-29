------------------------------- MODULE TxRequestRef -------------------------------
EXTENDS TxRequest

AbsMap(s) ==
    CASE s = "-" -> "-"
      [] s \in {"D", "R", "B"} -> "CAND"
      [] s = "Q" -> "REQ"
      [] OTHER -> "COMP"

AbsAnn == [k \in Keys |-> AbsMap(ann[k].st)]
AbsNone == [st |-> "-", t |-> 0, pref |-> FALSE]
AbsEntriesOf(e) == [k \in Keys |-> [st |-> AbsMap(e[k].st), t |-> e[k].t, pref |-> e[k].pref]]
AbsEntries == AbsEntriesOf(ann)

If == INSTANCE TxRequest_If WITH
    ReqPeers <- Peers,
    ReqHashes <- Hashes,
    MaxPeerAnn <- 5000,
    MaxPeerInFlight <- 100,
    absSt <- AbsAnn

RefTypeOK == If!AbsTypeOK
RefOneInFlight == phase = "idle" => If!AbsOneInFlight
RefNoOnlyCompleted == phase = "idle" => If!AbsNoOnlyCompleted
RefReqBool == \A p \in Peers, h \in Hashes : If!IsRequested(AbsAnn, p, h) <=> (St(ann, p, h) = "Q")
RefStateMap == \A k \in Keys : If!AbsStateOf(ann[k].st) = AbsAnn[k]
RefBounds ==
    /\ \A p \in Peers : If!PeerAnnBounded(Cardinality({h \in Hashes : ann[<<p, h>>].st # "-"}))
    /\ \A p \in Peers : If!PeerInFlightBounded(Cardinality({h \in Hashes : ann[<<p, h>>].st = "Q"}))
    /\ If!GlobalAnnBounded(Cardinality({k \in Keys : ann[k].st # "-"}))
RefHelpers ==
    /\ \A p \in Peers, h \in Hashes :
        /\ If!St(ann, p, h) = St(ann, p, h)
        /\ If!Prio(ann, rank, p, h) = Prio(ann, p, h)
        /\ If!DelAll(ann, h, None) = DelAll(ann, h)
        /\ If!InSt(ann, h, {"Q"}) = InSt(ann, h, {"Q"})
        /\ If!AnnounceEntry(AbsEntries, p, h, now, FALSE) = AbsEntriesOf(IF Has(ann, p, h) THEN ann ELSE [ann EXCEPT ![<<p, h>>] = [st |-> "D", t |-> now, pref |-> FALSE, wtxid |-> FALSE]])
        /\ (DeleteCompletedOn => If!Complete(AbsEntries, p, h, TRUE, AbsNone) = AbsEntriesOf(MakeCompleted(ann, p, h)))
        /\ (phase = "pick" => (If!RequestableEntry(AbsEntries, rank, now, p, h, TRUE) <=> St(ann, p, h) = "B"))
    /\ \A p, q \in Peers :
        LET h0 == CHOOSE h \in Hashes : TRUE
        IN If!HigherPrioPeer({}, rank[h0], p, q) = (rank[h0][p] > rank[h0][q])
    /\ LET ts == [p \in Peers |-> "-"]
       IN If!CleanPeerState(ts, "-", "C") = ts
    /\ LET dom == {<<"n", p, h>> : p \in Peers, h \in Hashes}
           emp == [s |-> "-", c |-> 0]
           r0 == [x \in dom |-> emp]
           p0 == CHOOSE p \in Peers : TRUE
           h0 == CHOOSE h \in Hashes : TRUE
           r1 == If!AnnounceNode(r0, "n", p0, h0, 0)
       IN /\ If!CompleteNode(r1, dom, Peers, "n", p0, h0, emp) = r0
          /\ If!ForgetNode(r1, dom, "n", h0, emp) = r0

RefSpec == If!AbsSpec

=============================================================================
