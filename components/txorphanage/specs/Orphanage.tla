------------------------------- MODULE Orphanage -------------------------------
EXTENDS Integers, Sequences, FiniteSets, Util, FeeFrac, TxWeight

CONSTANTS MaxPeers, Kinds, Parents, G, R

VARIABLE st

Empty == [sl |-> <<>>, gs |-> <<>>]

MinOf(S) == CHOOSE x \in S : \A y \in S : x <= y
RECURSIVE SeqSum(_, _)
SeqSum(q, i) == IF i > Len(q) THEN 0 ELSE q[i] + SeqSum(q, i + 1)

Slots(s) == DOMAIN s.sl
Groups(s) == DOMAIN s.gs
WeightOf(k) == TxWeightOf(k.nin, k.nout, k.spk, k.wit)
MaxStandardTxWeight == 400000
TooBig(k) == WeightOf(k) > MaxStandardTxWeight
LatOf(k) == OrphanLatScore(k.nin)
Announcers(s, i) == SeqSum([g \in 1..Len(s.gs) |-> IF s.sl[i].at[g] > 0 THEN s.gs[g] ELSE 0], 1)
PeerCount(s) == SeqSum(s.gs, 1)
NPeers(s) == Max(1, PeerCount(s))
Share(s) == G \div NPeers(s)
NAnn(s) == SeqSum([i \in 1..Len(s.sl) |-> s.sl[i].n * Announcers(s, i)], 1)
NOrphans(s) == SeqSum([i \in 1..Len(s.sl) |-> s.sl[i].n], 1)
TotalLat(s) == SeqSum([i \in 1..Len(s.sl) |-> s.sl[i].n * (Announcers(s, i) + LatOf(s.sl[i].k) - 1)], 1)
TotalUsage(s) == SeqSum([i \in 1..Len(s.sl) |-> s.sl[i].n * WeightOf(s.sl[i].k)], 1)
NeedsTrim(s) == TotalLat(s) > G \/ TotalUsage(s) > R * NPeers(s)

PeerLat(s, g) == SeqSum([i \in 1..Len(s.sl) |-> IF s.sl[i].at[g] > 0 THEN s.sl[i].n * LatOf(s.sl[i].k) ELSE 0], 1)
PeerMem(s, g) == SeqSum([i \in 1..Len(s.sl) |-> IF s.sl[i].at[g] > 0 THEN s.sl[i].n * WeightOf(s.sl[i].k) ELSE 0], 1)
ScoreCmp(x, y) ==
    LET c == FRCmp(x[1], x[2], y[1], y[2])
    IN IF c # 0 THEN c ELSE IF x[2] = y[2] THEN 0 ELSE IF x[2] < y[2] THEN 1 ELSE -1
Dos(s, g, ml) ==
    LET l == <<PeerLat(s, g), ml>> m == <<PeerMem(s, g), R>>
    IN IF ScoreCmp(m, l) > 0 THEN m ELSE l

SplitSlot(s, i, a) ==
    [s EXCEPT !.sl = SubSeq(@, 1, i - 1) \o <<[@[i] EXCEPT !.n = a], [@[i] EXCEPT !.n = @ - a]>> \o SubSeq(@, i + 1, Len(@))]
SplitGroup(s, g, a) ==
    [sl |-> [i \in 1..Len(s.sl) |->
                [s.sl[i] EXCEPT !.at = [h \in 1..Len(s.gs) + 1 |-> IF h <= g THEN @[h] ELSE @[h - 1]],
                                !.rdy = IF @ > g THEN @ + 1 ELSE @]],
     gs |-> [h \in 1..Len(s.gs) + 1 |-> IF h < g THEN s.gs[h] ELSE IF h = g THEN a ELSE IF h = g + 1 THEN s.gs[g] - a ELSE s.gs[h - 1]]]
InsertPeer(s, g) ==
    [sl |-> [i \in 1..Len(s.sl) |->
                [s.sl[i] EXCEPT !.at = [h \in 1..Len(s.gs) + 1 |-> IF h < g THEN @[h] ELSE IF h = g THEN 0 ELSE @[h - 1]],
                                !.rdy = IF @ >= g THEN @ + 1 ELSE @]],
     gs |-> [h \in 1..Len(s.gs) + 1 |-> IF h < g THEN s.gs[h] ELSE IF h = g THEN 1 ELSE s.gs[h - 1]]]

RECURSIVE GroupFrom(_, _, _)
GroupFrom(s, q, g) == IF q <= s.gs[g] THEN <<g, q>> ELSE GroupFrom(s, q - s.gs[g], g + 1)
SplitBefore(s, g, a) == IF a > 1 THEN SplitGroup(s, g, a - 1) ELSE s
SplitAfter(s, g) == IF s.gs[g] > 1 THEN SplitGroup(s, g, 1) ELSE s
AlonePeer(s, q) ==
    LET x == GroupFrom(s, q, 1) IN SplitAfter(SplitBefore(s, x[1], x[2]), IF x[2] > 1 THEN x[1] + 1 ELSE x[1])
NewPeer(s, q) ==
    IF q = PeerCount(s) THEN InsertPeer(s, Len(s.gs) + 1)
    ELSE LET x == GroupFrom(s, q + 1, 1)
         IN InsertPeer(SplitBefore(s, x[1], x[2]), IF x[2] > 1 THEN x[1] + 1 ELSE x[1])
Seat(s, q, new) == IF new THEN NewPeer(s, q) ELSE AlonePeer(s, q)
SeatOf(s, q, new) == GroupFrom(s, IF new THEN q + 1 ELSE q, 1)[1]
CutBefore(s, i, j) == IF j > 1 THEN SplitSlot(s, i, j - 1) ELSE s
CutAfter(s, i) == IF s.sl[i].n > 1 THEN SplitSlot(s, i, 1) ELSE s
AloneOrphan(s, i, j) == CutAfter(CutBefore(s, i, j), IF j > 1 THEN i + 1 ELSE i)
OrphanAt(i, j) == IF j > 1 THEN i + 1 ELSE i

Live(x) == x.n > 0 /\ \E g \in DOMAIN x.at : x.at[g] > 0
Held(q, g) == \E i \in DOMAIN q : q[i].at[g] > 0
RECURSIVE Ascending(_)
Ascending(S) == IF S = {} THEN <<>> ELSE LET x == CHOOSE y \in S : \A z \in S : y <= z IN <<x>> \o Ascending(S \ {x})
Pick(q, ix) == [n \in 1..Len(ix) |-> q[ix[n]]]
KeepLive(s) == [s EXCEPT !.sl = Pick(@, Ascending({i \in Slots(s) : Live(@[i])}))]
Before(q, i, j, g) == q[i].at[g] < q[j].at[g] \/ (q[i].at[g] = q[j].at[g] /\ i < j)
RankIn(c, i) ==
    IF c[i] = 0 THEN 0 ELSE Cardinality({j \in DOMAIN c : c[j] > 0 /\ (c[j] < c[i] \/ (c[j] = c[i] /\ j <= i))})
RankColumn(c) == [i \in 1..Len(c) |-> RankIn(c, i)]
WithRanks(q, r) == [i \in 1..Len(q) |-> [q[i] EXCEPT !.at = [g \in 1..Len(@) |-> r[g][i]]]]
RankSlots(q, n) == WithRanks(q, [g \in 1..n |-> RankColumn([i \in 1..Len(q) |-> q[i].at[g]])])
Ranked(s) == [s EXCEPT !.sl = RankSlots(@, Len(s.gs))]

RECURSIVE RunSize(_, _, _)
RunSize(gs, H, g) == gs[g] + (IF g = Len(gs) \/ g + 1 \in H THEN 0 ELSE RunSize(gs, H, g + 1))
KeepGroups(x, heads, H) ==
    [x EXCEPT !.at = [h \in 1..Len(heads) |-> @[heads[h]]],
              !.rdy = IF @ = 0 THEN 0 ELSE Cardinality({h \in H : h <= @})]
SlotsAt(q, heads, H) == [i \in 1..Len(q) |-> KeepGroups(q[i], heads, H)]
KeepUsed(s, U, used) == [sl |-> SlotsAt(s.sl, used, U), gs |-> Pick(s.gs, used)]
KeepHeads(s, H, heads) == [sl |-> SlotsAt(s.sl, heads, H), gs |-> [h \in 1..Len(heads) |-> RunSize(s.gs, H, heads[h])]]
DropIdle(s) == LET U == {g \in Groups(s) : Held(s.sl, g)} IN KeepUsed(s, U, Ascending(U))
SameGroup(q, g, h) == \A i \in DOMAIN q : q[i].at[g] = q[i].at[h] /\ q[i].rdy # g /\ q[i].rdy # h
JoinGroups(s) == LET H == {g \in Groups(s) : g = 1 \/ ~SameGroup(s.sl, g - 1, g)} IN KeepHeads(s, H, Ascending(H))

Follows(y, x) == x.k = y.k /\ x.rdy = y.rdy /\ \A g \in DOMAIN x.at : y.at[g] = IF x.at[g] = 0 THEN 0 ELSE x.at[g] + 1
After(q, i) == LET S == {j \in DOMAIN q : Follows(q[j], q[i])} IN IF S = {} THEN 0 ELSE CHOOSE j \in S : TRUE
RECURSIVE ChainSize(_, _, _)
ChainSize(q, next, i) == IF i = 0 THEN 0 ELSE q[i].n + ChainSize(q, next, next[i])
JoinChains(q, next, heads) == [h \in 1..Len(heads) |-> [q[heads[h]] EXCEPT !.n = ChainSize(q, next, heads[h])]]
JoinNext(q, next) == JoinChains(q, next, Ascending({i \in DOMAIN q : \A j \in DOMAIN q : next[j] # i}))
JoinSlots(q) == JoinNext(q, [i \in 1..Len(q) |-> After(q, i)])

RECURSIVE AtLess(_, _, _)
AtLess(x, y, g) == g <= Len(x) /\ (x[g] < y[g] \/ (x[g] = y[g] /\ AtLess(x, y, g + 1)))
InsertAt(q, n, x) == SubSeq(q, 1, n) \o <<x>> \o SubSeq(q, n + 1, Len(q))
RECURSIVE SortSlots(_, _, _)
SortSlots(q, i, r) ==
    IF i > Len(q) THEN r
    ELSE SortSlots(q, i + 1, InsertAt(r, Cardinality({j \in DOMAIN r : AtLess(r[j].at, q[i].at, 1)}), q[i]))
JoinRanked(s) == [s EXCEPT !.sl = SortSlots(RankSlots(JoinSlots(@), Len(s.gs)), 1, <<>>)]
Join(s) == JoinRanked(JoinGroups(DropIdle(Ranked(KeepLive(s)))))

NextRank(s, g) == 1 + MaxOr0({s.sl[i].at[g] : i \in Slots(s)})
Heir(at) == LET H == {g \in DOMAIN at : at[g] > 0} IN IF H = {} THEN 0 ELSE CHOOSE g \in H : \A h \in H : g <= h
RECURSIVE LoneReady(_, _)
LoneReady(s, g) ==
    IF g = 0 THEN s
    ELSE LoneReady(IF s.gs[g] > 1 /\ \E i \in Slots(s) : s.sl[i].rdy = g THEN SplitGroup(s, g, 1) ELSE s, g - 1)
DropAnn(x, g) == LET y == [x EXCEPT !.at[g] = 0] IN IF y.rdy = g THEN [y EXCEPT !.rdy = Heir(y.at)] ELSE y
DropFrom(s, I, g) ==
    LET t == [s EXCEPT !.sl = [i \in 1..Len(s.sl) |-> IF i \in I THEN DropAnn(s.sl[i], g) ELSE s.sl[i]]]
    IN LoneReady(t, Len(t.gs))

Oldest(s, g) ==
    LET H == {i \in Slots(s) : s.sl[i].at[g] > 0}
    IN CHOOSE i \in H : \A j \in H \ {i} : \/ B2I(s.sl[i].rdy = g) < B2I(s.sl[j].rdy = g)
                                           \/ (s.sl[i].rdy = g) = (s.sl[j].rdy = g) /\ Before(s.sl, i, j, g)
RECURSIVE WorstFrom(_, _, _)
WorstFrom(d, g, b) == IF g > Len(d) THEN b ELSE WorstFrom(d, g + 1, IF ScoreCmp(d[g], d[b]) >= 0 THEN g ELSE b)
Worst(s, ml) == WorstFrom([g \in 1..Len(s.gs) |-> Dos(s, g, ml)], 2, 1)
AddN(q, x, c) ==
    IF ~Live(x) THEN q
    ELSE IF q # <<>> /\ [q[Len(q)] EXCEPT !.n = 1] = x THEN [q EXCEPT ![Len(q)].n = @ + c]
    ELSE Append(q, [x EXCEPT !.n = c])
EvictFromN(s, g, i, c) ==
    LoneReady([s EXCEPT !.sl = AddN(SubSeq(@, 1, i - 1), DropAnn([@[i] EXCEPT !.n = 1], g), c)
                               \o (IF @[i].n > c THEN <<[@[i] EXCEPT !.n = @ - c]>> ELSE <<>>) \o SubSeq(@, i + 1, Len(@))], Len(s.gs))
EvictFrom(s, g, i) == EvictFromN(s, g, i, 1)
HolderCount(s) == SeqSum([g \in 1..Len(s.gs) |-> IF Held(s.sl, g) THEN s.gs[g] ELSE 0], 1)
PeerAnns(s, g) == SeqSum([i \in 1..Len(s.sl) |-> IF s.sl[i].at[g] > 0 THEN s.sl[i].n ELSE 0], 1)
Over(lat, usage, peers) == lat > G \/ usage > R * Max(1, peers)
EvictSome(s, g, stops) ==
    IF stops = {} THEN EvictFrom(s, g, Oldest(s, g))
    ELSE EvictFrom(SplitGroup(s, g, s.gs[g] - MinOf(stops)), g + 1, Oldest(s, g))
EvictRound(s, g, lat, usage, peers) ==
    LET gone == B2I(PeerAnns(s, g) = 1)
    IN EvictSome(s, g, {a \in 1..s.gs[g] - 1 : ~Over(lat - a, usage, peers - a * gone)})
DosAfter(s, g, k, c, ml) ==
    LET l == <<PeerLat(s, g) - c * LatOf(k), ml>> m == <<PeerMem(s, g) - c * WeightOf(k), R>>
    IN IF ScoreCmp(m, l) > 0 THEN m ELSE l
LeadsAll(s, d, g, k, c, ml) ==
    LET x == DosAfter(s, g, k, c, ml) IN \A h \in Groups(s) : h = g \/ ScoreCmp(x, d[h]) > 0
RECURSIVE LeadSearch(_, _, _, _, _, _, _)
LeadSearch(s, d, g, k, ml, lo, hi) ==
    IF lo >= hi THEN lo
    ELSE LET mid == (lo + hi + 1) \div 2
         IN IF LeadsAll(s, d, g, k, mid, ml) THEN LeadSearch(s, d, g, k, ml, mid, hi)
            ELSE LeadSearch(s, d, g, k, ml, lo, mid - 1)
BatchCount(s, d, g, i, lat, usage, peers, ml) ==
    LET x == s.sl[i]
        alone == \A h \in Groups(s) : h = g \/ x.at[h] = 0
    IN IF x.n <= 2 \/ (~alone /\ x.rdy = g) THEN 1
       ELSE LET dLat == s.gs[g] + (IF alone THEN LatOf(x.k) - 1 ELSE 0)
                dMem == IF alone THEN WeightOf(x.k) ELSE 0
                mLat == IF lat > G /\ dLat > 0 THEN (lat - G - 1) \div dLat ELSE 0
                mMem == IF usage > R * Max(1, peers) /\ dMem > 0 THEN (usage - R * Max(1, peers) - 1) \div dMem ELSE 0
                hi == Min(x.n - 1, Max(mLat, mMem))
            IN IF hi < 2 THEN 1
               ELSE IF Len(s.gs) = 1 \/ LeadsAll(s, d, g, x.k, hi, ml) THEN hi
               ELSE IF ~LeadsAll(s, d, g, x.k, 1, ml) THEN 1
               ELSE LeadSearch(s, d, g, x.k, ml, 1, hi - 1)
EvictBatch(s, d, g, lat, usage, peers, ml) ==
    LET i == Oldest(s, g)
        c == BatchCount(s, d, g, i, lat, usage, peers, ml)
    IN IF c > 1 THEN EvictFromN(s, g, i, c) ELSE EvictRound(s, g, lat, usage, peers)
RECURSIVE Evict(_, _, _)
Evict(s, ml, peers) ==
    IF ~Over(TotalLat(s), TotalUsage(s), peers) THEN s
    ELSE LET d == [g \in 1..Len(s.gs) |-> Dos(s, g, ml)]
             t == EvictBatch(s, d, Worst(s, ml), TotalLat(s), TotalUsage(s), peers, ml)
         IN Evict(t, ml, HolderCount(t))
LimitOrphans(s) == LET t == Join(s) IN IF NeedsTrim(t) THEN Join(Evict(t, Share(t), NPeers(t))) ELSE t

Entries(s, new) == IF new THEN (IF PeerCount(s) < MaxPeers THEN 0..PeerCount(s) ELSE {}) ELSE 1..PeerCount(s)
WithOrphan(s, k, g) == [s EXCEPT !.sl = Append(@, [k |-> k, n |-> 1, rdy |-> 0, at |-> [h \in 1..Len(s.gs) |-> IF h = g THEN NextRank(s, g) ELSE 0]])]
WithHolder(s, i, g) == [s EXCEPT !.sl[i].at[g] = NextRank(s, g)]
HoldsAt(s, i, q) == s.sl[i].at[GroupFrom(s, q, 1)[1]] > 0
CanAnnounce(s, i, q, new) == new \/ ~HoldsAt(s, i, q)
Common(k) == {o \in k.on : o[2] >= 0}
Private(k) == k.nin > Cardinality(Common(k))
OwnParent(k) == k.nin > Cardinality(k.on)
Hits(s) == {e \in [1..Len(s.sl) -> 0..MaxOr0({s.sl[i].n : i \in Slots(s)})] :
    \A i \in Slots(s) : e[i] <= (IF Private(s.sl[i].k) THEN s.sl[i].n ELSE 0)}
Spent(x, B, e) == IF x.k.on \cap B # {} THEN x.n ELSE e

Arrived(s, k, q, new) == LET t == Seat(s, q, new) IN WithOrphan(t, k, SeatOf(t, q, new))
Announced(s, i, j, q, new) == LET t == AloneOrphan(Seat(s, q, new), i, j) IN WithHolder(t, OrphanAt(i, j), SeatOf(t, q, new))
ErasedTx(s, i) == [s EXCEPT !.sl[i].n = @ - 1]
ErasedPeer(s, q) == LET t == AlonePeer(s, q) g == SeatOf(t, q, FALSE) IN DropFrom(t, {i \in Slots(t) : t.sl[i].at[g] > 0}, g)
ErasedBlock(s, B, e) == [s EXCEPT !.sl = [i \in 1..Len(s.sl) |-> [@[i] EXCEPT !.n = @ - Spent(s.sl[i], B, e[i])]]]

ChildOf(k, P) == \E o \in k.on : o[1] = P
MarkOne(s, i, j, q) ==
    LET a == AloneOrphan(AlonePeer(s, q), i, j) IN [a EXCEPT !.sl[OrphanAt(i, j)].rdy = SeatOf(a, q, FALSE)]
Markable(s, i, P) == s.sl[i].rdy = 0 /\ ChildOf(s.sl[i].k, P)
Unmarked(P) == {i \in Slots(st) : Markable(st, i, P)}
Holders(s, i) == {q \in 1..PeerCount(s) : HoldsAt(s, i, q)}

RECURSIVE RunsFrom(_, _, _)
RunsFrom(h, a, j) ==
    IF j > Len(h) THEN <<<<j - a, h[a]>>>>
    ELSE IF h[j] = h[a] THEN RunsFrom(h, a, j + 1)
    ELSE <<<<j - a, h[a]>>>> \o RunsFrom(h, j, j + 1)
SlotRuns(s, i, P) == IF Markable(s, i, P) THEN {RunsFrom(h, 1, 2) : h \in [1..s.sl[i].n -> Holders(s, i)]} ELSE {<<>>}
RECURSIVE Runs(_, _, _)
Runs(s, P, i) == IF i = 0 THEN {<<>>} ELSE {Append(f, r) : f \in Runs(s, P, i - 1), r \in SlotRuns(s, i, P)}
Assignments(s, P) == Runs(s, P, Len(s.sl))

RunTotal(r) == SeqSum([m \in 1..Len(r) |-> r[m][1]], 1)
IsAssignment(s, P, f) ==
    /\ Len(f) = Len(s.sl)
    /\ \A i \in Slots(s) :
        IF Markable(s, i, P)
        THEN /\ RunTotal(f[i]) = s.sl[i].n
             /\ \A m \in 1..Len(f[i]) : f[i][m][1] > 0 /\ HoldsAt(s, i, f[i][m][2]) /\ (m > 1 => f[i][m][2] # f[i][m - 1][2])
        ELSE f[i] = <<>>

RECURSIVE AlonePeers(_, _, _)
AlonePeers(s, Q, q) == IF q = 0 THEN s ELSE AlonePeers(IF q \in Q THEN AlonePeer(s, q) ELSE s, Q, q - 1)
MarkSlot(t, x, r) ==
    IF r = <<>> THEN <<x>> ELSE [m \in 1..Len(r) |-> [x EXCEPT !.n = r[m][1], !.rdy = GroupFrom(t, r[m][2], 1)[1]]]
RECURSIVE MarkSlots(_, _, _)
MarkSlots(t, f, i) == IF i > Len(t.sl) THEN <<>> ELSE MarkSlot(t, t.sl[i], f[i]) \o MarkSlots(t, f, i + 1)
Chosen(f) == UNION {{f[i][m][2] : m \in 1..Len(f[i])} : i \in 1..Len(f)}
MarkIn(t, f) == [t EXCEPT !.sl = MarkSlots(t, f, 1)]
MarkRuns(s, f) == MarkIn(AlonePeers(s, Chosen(f), PeerCount(s)), f)
Marked(s, f) == Join(MarkRuns(s, f))
CanMarkOwn(s, i, q) == s.sl[i].rdy = 0 /\ OwnParent(s.sl[i].k) /\ HoldsAt(s, i, q)
ReadyOf(s, q) == {i \in Slots(s) : s.sl[i].rdy = GroupFrom(s, q, 1)[1]}
Taken(s, q) ==
    LET g == GroupFrom(s, q, 1)[1] i == CHOOSE i \in ReadyOf(s, q) : \A j \in ReadyOf(s, q) : s.sl[i].at[g] <= s.sl[j].at[g]
    IN [CutAfter(s, i) EXCEPT !.sl[i].rdy = 0]

Init == st = Empty

Arrive(k, q, new) == st' = IF TooBig(k) THEN st ELSE LimitOrphans(Arrived(st, k, q, new))
Announce(i, j, q, new) == CanAnnounce(st, i, q, new) /\ st' = LimitOrphans(Announced(st, i, j, q, new))
EraseTx(i) == st' = LimitOrphans(ErasedTx(st, i))
EraseForPeer(q) == st' = LimitOrphans(ErasedPeer(st, q))
EraseForBlock(B, e) == st' = LimitOrphans(ErasedBlock(st, B, e))
MarkOwn(i, j, q) == CanMarkOwn(st, i, q) /\ st' = Join(MarkOne(st, i, j, q))
MarkWith(P, f) == IsAssignment(st, P, f) /\ st' = Marked(st, f)
MarkChildren(P) == Unmarked(P) # {} /\ \E f \in Assignments(st, P) : st' = Marked(st, f)
TakeReady(q) == ReadyOf(st, q) # {} /\ st' = Join(Taken(st, q))

Spends == SUBSET UNION {Common(k) : k \in Kinds}
Next ==
    \/ \E new \in BOOLEAN : \E q \in Entries(st, new) :
        \/ \E k \in Kinds : Arrive(k, q, new)
        \/ \E i \in Slots(st) : \E j \in 1..st.sl[i].n : Announce(i, j, q, new)
    \/ \E i \in Slots(st) : EraseTx(i)
    \/ \E q \in 1..PeerCount(st) : EraseForPeer(q) \/ TakeReady(q)
    \/ st.sl # <<>> /\ \E B \in Spends, e \in Hits(st) : EraseForBlock(B, e)
    \/ \E i \in Slots(st) : \E j \in 1..st.sl[i].n, q \in 1..PeerCount(st) : MarkOwn(i, j, q)
    \/ \E P \in Parents : MarkChildren(P)

Spec == Init /\ [][Next]_st

SlotOK(s, x) ==
    /\ x.k \in Kinds /\ x.n >= 1 /\ x.rdy \in 0..Len(s.gs)
    /\ DOMAIN x.at = Groups(s) /\ \E g \in Groups(s) : x.at[g] > 0
TypeOK ==
    /\ \A i \in Slots(st) : SlotOK(st, st.sl[i])
    /\ \A g \in Groups(st) : /\ st.gs[g] >= 1
                             /\ {st.sl[i].at[g] : i \in Slots(st)} \ {0} = 1..Cardinality({i \in Slots(st) : st.sl[i].at[g] > 0})
    /\ PeerCount(st) <= MaxPeers
Canonical == Join(st) = st
WithinLimits == ~NeedsTrim(st)
StandardWeightOnly == \A i \in Slots(st) : WeightOf(st.sl[i].k) <= MaxStandardTxWeight
OneReadyHolder == \A i \in Slots(st) : st.sl[i].rdy > 0 => st.sl[i].at[st.sl[i].rdy] > 0 /\ st.gs[st.sl[i].rdy] = 1

AddedBy(s, q, new) ==
    LET g == SeatOf(Seat(s, q, new), q, new)
    IN {[to |-> Arrived(s, k, q, new), i |-> Len(s.sl) + 1, g |-> g] : k \in {x \in Kinds : ~TooBig(x)}}
       \cup UNION {{[to |-> Announced(s, i, j, q, new), i |-> OrphanAt(i, j), g |-> g] : j \in 1..s.sl[i].n} : i \in {x \in Slots(s) : CanAnnounce(s, x, q, new)}}
Added(s) == UNION {AddedBy(s, q, FALSE) : q \in Entries(s, FALSE)} \cup UNION {AddedBy(s, q, TRUE) : q \in Entries(s, TRUE)}
Shrunk(s) ==
    {ErasedTx(s, i) : i \in Slots(s)} \cup {ErasedPeer(s, q) : q \in 1..PeerCount(s)}
    \cup (IF s.sl = <<>> THEN {} ELSE {ErasedBlock(s, B, e) : B \in Spends, e \in Hits(s)})
Untrimmed(s) == {a.to : a \in Added(s)} \cup Shrunk(s)
Reflagged(s) ==
    UNION {{MarkRuns(s, f) : f \in Assignments(s, P)} : P \in {x \in Parents : \E i \in Slots(s) : Markable(s, i, x)}}
    \cup {Taken(s, q) : q \in {x \in 1..PeerCount(s) : ReadyOf(s, x) # {}}}
    \cup UNION {{MarkOne(s, i, j, q) : j \in 1..s.sl[i].n, q \in {x \in 1..PeerCount(s) : CanMarkOwn(s, i, x)}} : i \in Slots(s)}

RECURSIVE SlotAt(_, _, _)
SlotAt(s, j, i) == IF j <= s.sl[i].n THEN <<i, j>> ELSE SlotAt(s, j - s.sl[i].n, i + 1)
SingleSlot(s, x) ==
    [k |-> s.sl[x[1]].k, n |-> 1,
     rdy |-> IF s.sl[x[1]].rdy = 0 THEN 0 ELSE CHOOSE q \in 1..PeerCount(s) : GroupFrom(s, q, 1)[1] = s.sl[x[1]].rdy,
     at |-> [q \in 1..PeerCount(s) |-> IF HoldsAt(s, x[1], q) THEN s.sl[x[1]].at[GroupFrom(s, q, 1)[1]] * (NOrphans(s) + 1) + x[2] ELSE 0]]
Single(s) == [sl |-> [j \in 1..NOrphans(s) |-> SingleSlot(s, SlotAt(s, j, 1))], gs |-> [q \in 1..PeerCount(s) |-> 1]]
Emptied(x) == IF Live(x) THEN x ELSE [k |-> x.k, n |-> 0, rdy |-> 0, at |-> [g \in DOMAIN x.at |-> 0]]
Swept(s) ==
    LET q == [i \in 1..Len(s.sl) |-> Emptied(s.sl[i])]
    IN [sl |-> q, gs |-> [g \in 1..Len(s.gs) |-> IF Held(q, g) THEN s.gs[g] ELSE 0]]
SingleEvict(s, ml) == LET g == Worst(s, ml) IN Swept(DropFrom(s, {Oldest(s, g)}, g))
RECURSIVE SingleTrim(_, _)
SingleTrim(s, ml) == IF ~NeedsTrim(s) THEN s ELSE SingleTrim(SingleEvict(s, ml), ml)
GroupingExact ==
    /\ {Join(SingleTrim(t, Share(t))) : t \in {Swept(u) : u \in Untrimmed(Single(st))}} = {LimitOrphans(t) : t \in Untrimmed(st)}
    /\ {Join(t) : t \in Reflagged(Single(st))} = {Join(t) : t \in Reflagged(st)}

OverShare(s, g, ml) == LET d == Dos(s, g, ml) IN d[1] > d[2]
KeptWithinShare(t, z, ml) == \A g \in Groups(t) : OverShare(t, g, ml) \/ \A i \in Slots(t) : z.sl[i].at[g] = t.sl[i].at[g]
ProtectedKept == \A u \in Untrimmed(Single(st)) :
    LET t == Swept(u) IN NeedsTrim(t) => KeptWithinShare(t, SingleTrim(t, Share(t)), Share(t))
RECURSIVE HasCandidate(_, _)
HasCandidate(s, ml) == ~NeedsTrim(s) \/ (OverShare(s, Worst(s, ml), ml) /\ HasCandidate(SingleEvict(s, ml), ml))
TrimHasCandidate == \A u \in Untrimmed(Single(st)) : LET t == Swept(u) IN HasCandidate(t, Share(t))
LatShareOK == \A u \in Untrimmed(Single(st)) : Share(Swept(u)) > 0

Pairs(s) == {x \in Slots(s) \X Groups(s) : s.sl[x[1]].at[x[2]] > 0}
Evictions(s) == {[from |-> a.to, to |-> SingleTrim(a.to, Share(a.to)), i |-> a.i, g |-> a.g] : a \in Added(s)}
LostIn(e) == IF e.to.sl[e.i].at[e.g] = 0 THEN {} ELSE Pairs(e.from) \ Pairs(e.to)
WNoEviction == \A e \in Evictions(Single(st)) : LostIn(e) = {}
WNoMultiPeerEviction == \A e \in Evictions(Single(st)) : \A x, y \in LostIn(e) : x[2] = y[2]
WNoReconEviction == \A e \in Evictions(Single(st)) : \A x \in LostIn(e) : e.from.sl[x[1]].rdy # x[2]
WNoSharedEviction == \A e \in Evictions(Single(st)) : \A x \in LostIn(e) : e.to.sl[x[1]].n > 0
BatchTriggered(s) ==
    LET t == Join(s)
    IN NeedsTrim(t) /\ LET d == [g \in 1..Len(t.gs) |-> Dos(t, g, Share(t))]
                           g == Worst(t, Share(t))
                       IN BatchCount(t, d, g, Oldest(t, g), TotalLat(t), TotalUsage(t), NPeers(t), Share(t)) > 1
WNoBatchEviction == \A u \in Untrimmed(st) : ~BatchTriggered(u)

MaxOrphanEntries == NOrphans(st)
MaxOrphanAnnouncers == NAnn(st)
MaxOrphanLatScore == TotalLat(st)
=============================================================================
