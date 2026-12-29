------------------------------- MODULE OrphanageRef -------------------------------
EXTENDS Orphanage

VARIABLES lone, who, tag

PeerNames == 1..MaxPeers
TxNames == 1..G + 1
Fresh(S, q) == CHOOSE x \in S \ Range(q) : \A y \in S \ Range(q) : x <= y
WhoAfter(q, new) ==
    IF ~new THEN who
    ELSE [h \in 1..Len(who) + 1 |-> IF h <= q THEN who[h] ELSE IF h = q + 1 THEN Fresh(PeerNames, who) ELSE who[h - 1]]
Slot(u, x) == CHOOSE i \in DOMAIN u : u[i] = x
KeptTags(z, u) == Ascending({u[i] : i \in {j \in Slots(z) : z.sl[j].n > 0}})
KeptSlots(z, u) == LET x == KeptTags(z, u) IN [n \in 1..Len(x) |-> Slot(u, x[n])]
KeptGroups(z) == {g \in Groups(z) : z.gs[g] > 0}
Compact(z, u) ==
    LET U == KeptGroups(z) IN Ranked(KeepUsed([z EXCEPT !.sl = Pick(@, KeptSlots(z, u))], U, Ascending(U)))
Settle(z, w, u) ==
    /\ lone' = Compact(z, u)
    /\ who' = Pick(w, Ascending(KeptGroups(z)))
    /\ tag' = KeptTags(z, u)
    /\ st' = Join(lone')
Trimmed(t) == SingleTrim(t, Share(t))
Call(s, w, u) == Settle(Trimmed(Swept(s)), w, u)

RefInit == Init /\ lone = Empty /\ who = <<>> /\ tag = <<>>
RefNext ==
    \/ \E new \in BOOLEAN : \E q \in Entries(lone, new) :
        \/ \E k \in Kinds : IF TooBig(k) THEN UNCHANGED <<st, lone, who, tag>>
                            ELSE Call(Arrived(lone, k, q, new), WhoAfter(q, new), Append(tag, Fresh(TxNames, tag)))
        \/ \E i \in Slots(lone) : CanAnnounce(lone, i, q, new) /\ Call(Announced(lone, i, 1, q, new), WhoAfter(q, new), tag)
    \/ \E s \in Shrunk(lone) \cup Reflagged(lone) : Call(s, who, tag)
RefSpec == RefInit /\ [][RefNext]_<<st, lone, who, tag>>

HoldersOf(t) == {who[g] : g \in {h \in Groups(lone) : \E i \in Slots(lone) : tag[i] = t /\ lone.sl[i].at[h] > 0}}
ReadyHolders(t) == {who[g] : g \in {h \in Groups(lone) : \E i \in Slots(lone) : tag[i] = t /\ lone.sl[i].rdy = h}}
AbsOrph == [t \in TxNames |-> HoldersOf(t)]
AbsRecon == [t \in TxNames |-> ReadyHolders(t)]

If == INSTANCE Orphanage_If WITH
    OrphPeers <- PeerNames,
    OrphTxs <- TxNames,
    MaxLatScore <- G,
    MaxMemPerPeer <- R,
    absOrph <- AbsOrph,
    absRecon <- AbsRecon

RefTypeOK == If!AbsTypeOK
RefReconSubset == If!AbsReconSubset
RefOneReconPerTx == If!AbsOneReconPerTx
RefHelpers ==
    /\ If!LimitsPositive
    /\ If!OrphanTxSet(AbsOrph) = Range(tag)
    /\ \A t \in TxNames, p \in PeerNames :
        /\ p \in If!AddOrphAnnouncer(AbsOrph, t, p)[t]
        /\ If!EraseOrphTx(AbsOrph, t)[t] = {}
        /\ p \notin If!EraseOrphPeer(AbsOrph, p)[t]
    /\ \A p \in PeerNames :
        LET ws == {<<t, AbsOrph[t]>> : t \in {x \in TxNames : AbsRecon[x] # {}}}
            t0 == CHOOSE t \in TxNames : TRUE
        IN /\ \A w \in If!HandoffWorksetPeer(AbsOrph, ws, p) : p \notin w[2]
           /\ \A w \in If!HandoffWorksetTx(AbsOrph, ws, t0, p) : w[1] = t0 => p \notin w[2]

RefAbs == If!AbsSpec
RefSteps == [][Next]_st

=============================================================================
