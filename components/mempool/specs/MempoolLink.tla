----------------------------- MODULE MempoolLink -----------------------------
EXTENDS ClusterMempool

CONSTANTS TrackReasons, AllowNoReadd

VARIABLES lbl, acc, chk, ages

ASSUME FeeMode

Cands == {{t} : t \in Txs} \cup {Range(p) : p \in Packages}
ProbeOk(A, P, D, C) == IF FeeMode /\ Cardinality(A) = 1 THEN LET t == CHOOSE t \in A : TRUE IN SingleHard(t, P, D, C) /\ DustOf(t) = {} ELSE AcceptOkIn(A, P, D, C)
ChunkObs(P, D, g) == IF FeeMode THEN {<<t, FR(ChunkOf(t, P, D, g), g)[1], FR(ChunkOf(t, P, D, g), g)[2]>> : t \in P} ELSE {}

AccAt(P, D, C) == {A \in Cands : ProbeOk(A, P, D, C)}
Restr(q, P) == SelectSeq([i \in 1..Len(q) |-> q[i] \cap P], LAMBDA x : x # {})
NoAges == [old |-> <<>>, cur |-> {}]
KeptAges == [old |-> Restr(ages.old, mp'), cur |-> ages.cur \cap mp']
NewBatch == IF ~ExpiryOn THEN NoAges
            ELSE IF mp' \ mp = {} THEN KeptAges
            ELSE [KeptAges EXCEPT !.old = Append(@, mp' \ mp)]
ReAddBatch == IF ~ExpiryOn THEN NoAges ELSE [KeptAges EXCEPT !.cur = @ \cup (mp' \ mp)]
DecayAges == IF ~ExpiryOn THEN NoAges
             ELSE [old |-> Restr(ages.old \o <<ages.cur>>, mp'), cur |-> {}]
KeepAges == ages' = IF ExpiryOn THEN KeptAges ELSE NoAges
Oldest == IF ages.old # <<>> THEN ages.old[1] ELSE ages.cur
LinkInit == Init /\ lbl = <<"init", Rank>> /\ acc = {A \in Cands : ProbeOk(A, mp, deps, chain)} /\ chk = ChunkObs(mp, deps, gfee) /\ ages = NoAges
SyncObs == acc' = AccAt(mp', deps', chain') /\ chk' = ChunkObs(mp', deps', gfee')

AtmpReasons(t, mp0, deps0, g0, mp1) ==
    LET s == Single(t, mp0, deps0, g0, chain)
        pre == IF FeeMode THEN (IF s.ok THEN s.mp ELSE mp0) ELSE Accepted({t}).mp
        rep == mp0 \ pre
        trm == pre \ mp1
    IN {<<x, "REPLACED">> : x \in rep} \cup {<<x, "SIZELIMIT">> : x \in trm}

PkgReasons(p, mp0, deps0, g0, mp1) ==
    LET r == PkgResSeq(p, mp0, deps0, g0)
        pre == IF FeeMode THEN r.mp ELSE Accepted(Range(p)).mp
        rep == mp0 \ pre
        trm == pre \ mp1
    IN {<<x, "REPLACED">> : x \in rep} \cup {<<x, "SIZELIMIT">> : x \in trm}

ConnReasons(b, mp0, mp1) ==
    LET rem == mp0 \ mp1
        blk == Range(BTx[b])
    IN {<<x, IF x \in blk THEN (IF Cal = "badreason" THEN "CONFLICT" ELSE "BLOCK") ELSE "CONFLICT">> : x \in rem}

ExpReasons(mp0, mp1) ==
    LET rem == mp0 \ mp1
    IN {<<x, IF Cal = "badreason" THEN "REORG" ELSE "EXPIRY">> : x \in rem}

ActAtmp(t) ==
    /\ FTx(t) /\ ages' = NewBatch
    /\ lbl' = IF TrackReasons THEN <<"atmp", t, AtmpReasons(t, mp, deps, gfee, mp')>> ELSE <<"atmp", t>>
    /\ SyncObs
ActPkg(p) ==
    /\ FPkg(p) /\ ages' = NewBatch
    /\ lbl' = IF Len(p) = 3 THEN <<"pkg3", p[1], p[2], p[3]>>
              ELSE IF TrackReasons THEN <<"pkg", p[1], p[2], PkgReasons(p, mp, deps, gfee, mp')>> ELSE <<"pkg", p[1], p[2]>>
    /\ SyncObs
ActConnect(b) ==
    /\ Connect(b) /\ KeepAges
    /\ lbl' = IF TrackReasons THEN <<"connect", b, ConnReasons(b, mp, mp')>> ELSE <<"connect", b>>
    /\ SyncObs
ActReorg(b) == ReorgStart(b) /\ (rAdd' \/ (AllowNoReadd /\ rInv')) /\ (rInv' \/ ~OnPath(b, Tip)) /\ lbl' = (IF AllowNoReadd THEN <<"reorg", b, rInv', rAdd'>> ELSE <<"reorg", b, rInv'>>) /\ KeepAges /\ SyncObs
ActDisc == Disc /\ lbl' = <<"disc">> /\ KeepAges /\ SyncObs
ActConn == Conn /\ lbl' = <<"conn">> /\ KeepAges /\ SyncObs
ActReAdd == ReAdd /\ lbl' = <<"readd">> /\ ages' = ReAddBatch /\ SyncObs
ActUpdate == Update /\ lbl' = <<"update">> /\ KeepAges /\ SyncObs
ActRmReorg == RmReorg /\ lbl' = <<"rmreorg">> /\ KeepAges /\ SyncObs
ActLimit == Limit /\ lbl' = <<"limit">> /\ KeepAges /\ SyncObs
ActResume == Resume /\ rAdd' /\ lbl' = <<"resume">> /\ KeepAges /\ SyncObs
ActPrio(t, d) == Prioritise(t, d) /\ lbl' = <<"prio", t, d>> /\ KeepAges /\ SyncObs
ActDecay == DecayFee /\ lbl' = <<"decay">> /\ ages' = DecayAges /\ SyncObs
ActExpire ==
    /\ Expire(Oldest) /\ KeepAges
    /\ lbl' = IF TrackReasons THEN <<"expire", ExpReasons(mp, mp')>> ELSE <<"expire">>
    /\ SyncObs

LinkNext ==
    \/ \E t \in Txs : ActAtmp(t)
    \/ \E p \in Packages : ActPkg(p)
    \/ \E b \in Blocks : ActConnect(b)
    \/ \E b \in Blocks : ActReorg(b)
    \/ ActDisc
    \/ ActConn
    \/ ActReAdd
    \/ ActUpdate
    \/ ActRmReorg
    \/ ActLimit
    \/ ActResume
    \/ \E t \in Txs, d \in {-1, 1} : ActPrio(t, d)
    \/ ActDecay
    \/ ActExpire

LinkSpec == LinkInit /\ [][LinkNext]_<<vars, lbl, acc, chk, ages>>
=============================================================================
