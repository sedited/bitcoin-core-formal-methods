----------------------------- MODULE OrphanageLink -----------------------------
EXTENDS Orphanage

VARIABLES act, obs

FirstOf(s, g) == SeqSum(s.gs, 1) - SeqSum(s.gs, g) + 1
NoRuns(s) == [i \in 1..Len(s.sl) |-> <<>>]
Open(s, P, f) == {i \in Slots(s) : Markable(s, i, P) /\ RunTotal(f[i]) < s.sl[i].n}
Current(s, P, f) == LET I == Open(s, P, f) IN IF I = {} THEN 0 ELSE CHOOSE i \in I : \A j \in I : i <= j
AddRun(r, q) ==
    IF r # <<>> /\ r[Len(r)][2] = q THEN [r EXCEPT ![Len(r)] = <<r[Len(r)][1] + 1, q>>] ELSE Append(r, <<1, q>>)
Give(f, i, q) == [f EXCEPT ![i] = AddRun(f[i], q)]
Place(s, i, j) ==
    LET g == Heir(s.sl[i].at)
    IN <<FirstOf(s, g), j + SeqSum([x \in 1..Len(s.sl) |-> IF s.sl[x].at[g] > 0 /\ s.sl[x].at[g] < s.sl[i].at[g] THEN s.sl[x].n ELSE 0], 1)>>
Where(s, P, f) == LET i == Current(s, P, f) IN IF i = 0 THEN <<>> ELSE <<Place(s, i, RunTotal(f[i]) + 1)>>

RECURSIVE EvictOrder(_, _)
EvictOrder(s, g) ==
    IF \A i \in Slots(s) : s.sl[i].at[g] = 0 THEN <<>>
    ELSE LET i == Oldest(s, g) IN <<i>> \o EvictOrder([s EXCEPT !.sl[i].at[g] = 0], g)
Children(s, g, P) == {i \in Slots(s) : s.sl[i].at[g] > 0 /\ ChildOf(s.sl[i].k, P)}
Observed(s) == [
    g |-> G,
    r |-> R,
    lat |-> TotalLat(s),
    mem |-> TotalUsage(s),
    anns |-> NAnn(s),
    orphans |-> NOrphans(s),
    peer_lat |-> G \div NPeers(s),
    max_mem |-> R * NPeers(s),
    peers |-> [g \in 1..Len(s.gs) |-> [
        lat |-> PeerLat(s, g),
        mem |-> PeerMem(s, g),
        evict |-> EvictOrder(s, g),
        children |-> [P \in Parents |-> Children(s, g, P)]]]]

NoKind == [nin |-> 0, nout |-> 0, spk |-> 0, wit |-> 0, on |-> {}]
Idle == [op |-> "Idle", need |-> "op", new |-> FALSE, q |-> 0, i |-> 0, j |-> 0, k |-> NoKind,
         on |-> {}, hits |-> {}, parent |-> "", runs |-> <<>>, refs |-> <<>>, ret |-> 0]
Same == UNCHANGED st
OwnSlots == {i \in Slots(st) : OwnParent(st.sl[i].k)}

Adding == {"Arrive", "AddTx", "AddAnnouncer"}
Asking == {"AddUnknown", "EraseForPeer", "GetTxToReconsider"}
OnOrphan == {"AddTx", "AddAnnouncer", "EraseTx"}
Ops ==
    {"Arrive", "EraseUnknown", "EraseForBlock"} \cup Asking
    \cup (IF st.sl = <<>> THEN {} ELSE OnOrphan)
    \cup (IF OwnSlots = {} THEN {} ELSE {"MarkOwn"})
    \cup (IF Parents = {} THEN {} ELSE {"MarkChildren"})
FirstNeed(op) ==
    IF op \in Adding \cup Asking THEN "new"
    ELSE IF op \in {"EraseTx", "MarkOwn"} THEN "slot"
    ELSE IF op = "EraseForBlock" THEN "on"
    ELSE IF op = "MarkChildren" THEN "parent"
    ELSE "go"
AfterPeer(op) == IF op = "Arrive" THEN "kind" ELSE IF op \in Adding THEN "slot" ELSE "go"
Result(op, q, new) ==
    IF op = "GetTxToReconsider" THEN (IF new THEN 0 ELSE B2I(ReadyOf(st, q) # {})) ELSE B2I(op \in {"Arrive", "AddAnnouncer"})

Need(x) == act.need = x /\ UNCHANGED <<st, obs>>
PickOp == Need("op") /\ \E op \in Ops : act' = [Idle EXCEPT !.op = op, !.need = FirstNeed(op), !.ret = B2I(op \in {"EraseTx", "MarkOwn"})]
PickNew ==
    /\ Need("new")
    /\ \E new \in BOOLEAN :
        /\ IF new THEN act.op \in Asking \/ PeerCount(st) < MaxPeers ELSE PeerCount(st) > 0
        /\ act' = [act EXCEPT !.new = new, !.need = "peer"]
PickPeer ==
    /\ Need("peer")
    /\ \E q \in (IF act.new THEN 0 ELSE 1)..PeerCount(st) :
        act' = [act EXCEPT !.q = q, !.need = AfterPeer(act.op), !.ret = Result(act.op, q, act.new)]
PickKind == Need("kind") /\ \E k \in Kinds : act' = [act EXCEPT !.k = k, !.need = "go", !.ret = B2I(~TooBig(k))]
PickSlot ==
    /\ Need("slot")
    /\ \E i \in IF act.op = "MarkOwn" THEN OwnSlots ELSE Slots(st) :
        act' = [act EXCEPT !.i = i, !.need = "orphan",
                           !.ret = IF act.op = "AddAnnouncer" THEN B2I(CanAnnounce(st, i, act.q, act.new))
                                   ELSE IF act.op = "MarkOwn" THEN B2I(st.sl[i].rdy = 0) ELSE @]
PickOrphan ==
    /\ Need("orphan")
    /\ \E j \in 1..st.sl[act.i].n :
        act' = [act EXCEPT !.j = j, !.refs = <<Place(st, act.i, j)>>, !.need = IF act.op = "MarkOwn" /\ act.ret = 1 THEN "holder" ELSE "go"]
PickHolder == Need("holder") /\ \E q \in Holders(st, act.i) : act' = [act EXCEPT !.q = q, !.need = "go"]
PickSpent == Need("on") /\ \E B \in Spends : act' = [act EXCEPT !.on = B, !.need = "hit"]
PickHit ==
    /\ Need("hit")
    /\ \/ act' = [act EXCEPT !.i = 0, !.j = 0, !.need = "go"]
       \/ \E i \in Slots(st) :
            /\ Private(st.sl[i].k)
            /\ i > act.i \/ (i = act.i /\ act.j < st.sl[i].n)
            /\ act' = [act EXCEPT !.i = i, !.j = IF i = act.i THEN @ ELSE 0, !.need = "hitorphan"]
PickHitOrphan ==
    /\ Need("hitorphan")
    /\ \E j \in act.j + 1..st.sl[act.i].n :
        act' = [act EXCEPT !.j = j, !.hits = @ \cup {<<act.i, j>>}, !.refs = Append(@, Place(st, act.i, j)), !.need = "hit"]
Marking(a, f) == [a EXCEPT !.runs = f, !.refs = Where(st, a.parent, f), !.need = IF Current(st, a.parent, f) = 0 THEN "go" ELSE "assign"]
PickParent ==
    /\ Need("parent")
    /\ \E P \in Parents :
        act' = Marking([act EXCEPT !.parent = P, !.ret = SeqSum([i \in 1..Len(st.sl) |-> IF Markable(st, i, P) THEN st.sl[i].n ELSE 0], 1)], NoRuns(st))
Assign ==
    /\ Need("assign")
    /\ \E q \in Holders(st, Current(st, act.parent, act.runs)) :
        act' = Marking([act EXCEPT !.q = q], Give(act.runs, Current(st, act.parent, act.runs), q))

Hit == [i \in 1..Len(st.sl) |-> Cardinality({h \in act.hits : h[1] = i})]
Do ==
    \/ act.op = "Arrive" /\ Arrive(act.k, act.q, act.new)
    \/ act.op \in {"AddTx", "AddAnnouncer"} /\ (IF CanAnnounce(st, act.i, act.q, act.new) THEN Announce(act.i, act.j, act.q, act.new) ELSE Same)
    \/ act.op \in {"AddUnknown", "EraseUnknown"} /\ Same
    \/ act.op = "EraseTx" /\ EraseTx(act.i)
    \/ act.op = "EraseForPeer" /\ (IF act.new THEN Same ELSE EraseForPeer(act.q))
    \/ act.op = "EraseForBlock" /\ EraseForBlock(act.on, Hit)
    \/ act.op = "GetTxToReconsider" /\ (IF act.ret = 1 THEN TakeReady(act.q) ELSE Same)
    \/ act.op = "MarkOwn" /\ (IF act.ret = 1 THEN MarkOwn(act.i, act.j, act.q) ELSE Same)
    \/ act.op = "MarkChildren" /\ (IF act.ret > 0 THEN MarkWith(act.parent, act.runs) ELSE Same)
Commit == act.need = "go" /\ Do /\ act' = Idle /\ obs' = Observed(st')

Fits(e) == DOMAIN e = Slots(st) /\ \A i \in Slots(st) : e[i] \in 0..(IF Private(st.sl[i].k) THEN st.sl[i].n ELSE 0)
HitAllowed == act.op = "EraseForBlock" /\ act.need = "go" => Fits(Hit)
FitsIsHits == act.need = "op" =>
    \A e \in [1..Len(st.sl) -> 0..1 + MaxOr0({st.sl[i].n : i \in Slots(st)})] : Fits(e) = (e \in Hits(st))

LinkInit == Init /\ act = Idle /\ obs = Observed(st)
LinkNext ==
    \/ PickOp \/ PickNew \/ PickPeer \/ PickKind \/ PickSlot \/ PickOrphan \/ PickHolder
    \/ PickSpent \/ PickHit \/ PickHitOrphan \/ PickParent \/ Assign \/ Commit
LinkSpec == LinkInit /\ [][LinkNext]_<<st, act, obs>>
=============================================================================
