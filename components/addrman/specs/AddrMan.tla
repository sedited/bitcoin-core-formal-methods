---- MODULE AddrMan ----
EXTENDS Naturals, Integers, FiniteSets, Sequences

CONSTANTS N, NSlots, TSlots, NSlot, TSlot, MaxT, MaxAtt, Retries, ReplaceWin, MaxColl, Mut, Mode,
          Jumps, AddOffs, AddSvc

VARIABLES now, lastGood, newTbl, triedTbl, inTried, refCount, nTime, lastTry, lastSuccess, lastCountAtt, attempts,
          collisions, deadCollisions, ids, wit

vars == <<now, lastGood, newTbl, triedTbl, inTried, refCount, nTime, lastTry, lastSuccess, lastCountAtt, attempts,
          collisions, deadCollisions, ids, wit>>

Addrs == 1..N

Horizon == 720
MinFail == 168
MaxFailures == 10
OnlineWin == 24
Never == 1000000

Present(a) == inTried[a] \/ refCount[a] > 0

TriedCount == Cardinality({a \in Addrs : inTried[a]})

Since(t) == IF t = 0 THEN Never ELSE now - t

St == [lastGood |-> lastGood, newTbl |-> newTbl, triedTbl |-> triedTbl, inTried |-> inTried, refCount |-> refCount,
       nTime |-> nTime, lastTry |-> lastTry, lastSuccess |-> lastSuccess, lastCountAtt |-> lastCountAtt,
       attempts |-> attempts, coll |-> collisions, dead |-> deadCollisions, ids |-> ids, wit |-> wit]

Put(S) ==
    /\ lastGood' = S.lastGood
    /\ newTbl' = S.newTbl
    /\ triedTbl' = S.triedTbl
    /\ inTried' = S.inTried
    /\ refCount' = S.refCount
    /\ nTime' = S.nTime
    /\ lastTry' = S.lastTry
    /\ lastSuccess' = S.lastSuccess
    /\ lastCountAtt' = S.lastCountAtt
    /\ attempts' = S.attempts
    /\ collisions' = S.coll
    /\ deadCollisions' = S.dead
    /\ ids' = SelectSeq(S.ids, LAMBDA t : t # -1)
    /\ wit' = S.wit

TerribleIn(S, x) ==
    IF Mut = "always_terrible" THEN TRUE
    ELSE IF S.lastTry[x] # 0 /\ now - S.lastTry[x] <= 0 THEN FALSE
    ELSE IF S.nTime[x] > now THEN TRUE
    ELSE IF now - S.nTime[x] > Horizon THEN TRUE
    ELSE IF S.lastSuccess[x] = 0 /\ S.attempts[x] >= Retries THEN TRUE
    ELSE IF (S.lastSuccess[x] = 0 \/ now - S.lastSuccess[x] > MinFail) /\ S.attempts[x] >= MaxFailures THEN TRUE
    ELSE FALSE

IsTerrible(a) == TerribleIn(St, a)

Pos(S, x) == CHOOSE i \in DOMAIN S.ids : S.ids[i] = x

Del(S, x) ==
    LET c == x \in S.coll
    IN [S EXCEPT !.ids[Pos(S, x)] = IF c THEN 0 ELSE -1,
                 !.coll = @ \ {x},
                 !.dead = IF c THEN @ + 1 ELSE @,
                 !.refCount[x] = 0, !.nTime[x] = 0, !.lastTry[x] = 0, !.lastSuccess[x] = 0,
                 !.lastCountAtt[x] = -1, !.attempts[x] = 0, !.wit[x] = FALSE]

ClearNew(S, s) ==
    IF S.newTbl[s] = 0 THEN S
    ELSE Del([S EXCEPT !.newTbl[s] = 0], S.newTbl[s])

MakeTried(S, a) ==
    LET ts == TSlot[a]
        old == S.triedTbl[ts]
        nsA == NSlot[a]
    IN IF old = 0 THEN
         IF Mut = "bad_tried"
         THEN [S EXCEPT !.triedTbl[ts] = a, !.inTried[a] = TRUE]
         ELSE [S EXCEPT !.newTbl[nsA] = 0, !.refCount[a] = 0, !.triedTbl[ts] = a, !.inTried[a] = TRUE]
       ELSE
         LET S1 == [S EXCEPT !.newTbl[nsA] = 0, !.refCount[a] = 0, !.triedTbl[ts] = a,
                             !.inTried[a] = TRUE, !.inTried[old] = FALSE]
             S2 == ClearNew(S1, NSlot[old])
         IN [S2 EXCEPT !.newTbl[NSlot[old]] = old, !.refCount[old] = 1]

GoodIn(S, a, tbe) ==
    LET S1 == [S EXCEPT !.lastGood = now, !.lastSuccess[a] = now, !.lastTry[a] = now, !.attempts[a] = 0]
    IN IF S.inTried[a] THEN S1
       ELSE IF tbe /\ Mut # "no_tbe" /\ S.triedTbl[TSlot[a]] # 0
       THEN [S1 EXCEPT !.coll = IF Cardinality(@) + S1.dead < MaxColl THEN @ \cup {a} ELSE @]
       ELSE MakeTried(S1, a)

ResolveAt(S, a) ==
    LET old == S.triedTbl[TSlot[a]]
        rwin == IF Mut = "wrong_replace" THEN ReplaceWin - 1 ELSE ReplaceWin
        Rep == [GoodIn(S, a, FALSE) EXCEPT !.coll = @ \ {a}]
    IN IF Since(S.lastSuccess[old]) < rwin THEN [S EXCEPT !.coll = @ \ {a}]
       ELSE IF Since(S.lastTry[old]) < rwin THEN (IF now - S.lastTry[old] >= 1 THEN Rep ELSE S)
       ELSE IF Since(S.lastSuccess[a]) >= 1 THEN Rep
       ELSE S

RECURSIVE PassFrom(_, _)
PassFrom(S, i) ==
    IF i > Len(S.ids) THEN S
    ELSE IF S.ids[i] = 0 THEN PassFrom([S EXCEPT !.ids[i] = -1, !.dead = @ - 1], i + 1)
    ELSE IF S.ids[i] > 0 /\ S.ids[i] \in S.coll THEN PassFrom(ResolveAt(S, S.ids[i]), i + 1)
    ELSE PassFrom(S, i + 1)

Init ==
    /\ now = 1
    /\ lastGood = 0
    /\ newTbl = [s \in 1..NSlots |-> 0]
    /\ triedTbl = [s \in 1..TSlots |-> 0]
    /\ inTried = [a \in Addrs |-> FALSE]
    /\ refCount = [a \in Addrs |-> 0]
    /\ nTime = [a \in Addrs |-> 0]
    /\ lastTry = [a \in Addrs |-> 0]
    /\ lastSuccess = [a \in Addrs |-> 0]
    /\ lastCountAtt = [a \in Addrs |-> -1]
    /\ attempts = [a \in Addrs |-> 0]
    /\ collisions = {}
    /\ deadCollisions = 0
    /\ ids = <<>>
    /\ wit = [a \in Addrs |-> FALSE]

Tick(j) ==
    /\ now + j <= MaxT
    /\ now' = now + j
    /\ UNCHANGED <<lastGood, newTbl, triedTbl, inTried, refCount, nTime, lastTry, lastSuccess, lastCountAtt, attempts,
                   collisions, deadCollisions, ids, wit>>

Add(a, d, sv) ==
    /\ LET t == now + d
       IN IF Present(a) THEN
            LET iv == IF now - t < OnlineWin THEN 1 ELSE OnlineWin
            IN Put([St EXCEPT !.nTime[a] = IF @ < t - iv THEN t ELSE @, !.wit[a] = @ \/ sv])
          ELSE
            LET s == NSlot[a]
                ex == newTbl[s]
            IN IF ex = 0 \/ IsTerrible(ex) THEN
                 LET S1 == ClearNew(St, s)
                 IN Put([S1 EXCEPT !.newTbl[s] = a, !.refCount[a] = 1, !.nTime[a] = t, !.wit[a] = sv,
                                   !.ids = Append(@, a)])
               ELSE Put(St)
    /\ UNCHANGED now

Good(a) ==
    /\ IF Present(a) THEN Put(GoodIn(St, a, TRUE))
       ELSE Mode \in {"all", "ncoll"} /\ Put([St EXCEPT !.lastGood = now])
    /\ UNCHANGED now

Attempt(a, countFail) ==
    /\ (countFail => Mode \in {"all", "ncoll"})
    /\ (~countFail => Mode \in {"all", "tcoll"})
    /\ IF Present(a) THEN
         LET doCount == countFail /\ (Mut = "no_count_gate" \/ lastCountAtt[a] < lastGood)
         IN /\ ~(doCount /\ attempts[a] >= MaxAtt)
            /\ lastTry' = [lastTry EXCEPT ![a] = now]
            /\ lastCountAtt' = IF doCount THEN [lastCountAtt EXCEPT ![a] = now] ELSE lastCountAtt
            /\ attempts' = IF doCount THEN [attempts EXCEPT ![a] = attempts[a] + 1] ELSE attempts
            /\ UNCHANGED <<now, lastGood, newTbl, triedTbl, inTried, refCount, nTime, lastSuccess, collisions,
                           deadCollisions, ids, wit>>
       ELSE UNCHANGED vars

Connected(a) ==
    /\ Mode = "all"
    /\ IF Present(a) THEN
         /\ nTime' = IF now - nTime[a] >= 1 THEN [nTime EXCEPT ![a] = now] ELSE nTime
         /\ lastTry' = IF Mut = "conn_lasttry" THEN [lastTry EXCEPT ![a] = now] ELSE lastTry
         /\ UNCHANGED <<now, lastGood, newTbl, triedTbl, inTried, refCount, lastSuccess, lastCountAtt, attempts,
                        collisions, deadCollisions, ids, wit>>
       ELSE UNCHANGED vars

Resolve ==
    /\ Mode \in {"all", "tcoll", "rcoll"}
    /\ collisions # {} \/ deadCollisions > 0
    /\ Put(PassFrom(St, 1))
    /\ UNCHANGED now

Next ==
    \/ \E j \in Jumps : Tick(j)
    \/ \E a \in Addrs, d \in AddOffs, sv \in AddSvc : Add(a, d, sv)
    \/ \E a \in Addrs : Good(a)
    \/ \E a \in Addrs : Attempt(a, TRUE)
    \/ \E a \in Addrs : Attempt(a, FALSE)
    \/ \E a \in Addrs : Connected(a)
    \/ Resolve

Spec == Init /\ [][Next]_vars

TsLo == 1 + (CHOOSE d \in AddOffs : \A e \in AddOffs : d <= e)
TsHi == MaxT + (CHOOSE d \in AddOffs : \A e \in AddOffs : d >= e)

FnIn(f, D, R) == DOMAIN f = D /\ \A x \in D : f[x] \in R

TypeOK ==
    /\ now \in 1..MaxT
    /\ lastGood \in 0..MaxT
    /\ FnIn(newTbl, 1..NSlots, 0..N)
    /\ FnIn(triedTbl, 1..TSlots, 0..N)
    /\ FnIn(inTried, Addrs, BOOLEAN)
    /\ FnIn(refCount, Addrs, 0..1)
    /\ FnIn(nTime, Addrs, (IF TsLo < 0 THEN TsLo ELSE 0)..TsHi)
    /\ FnIn(lastTry, Addrs, 0..MaxT)
    /\ FnIn(lastSuccess, Addrs, 0..MaxT)
    /\ FnIn(lastCountAtt, Addrs, -1..MaxT)
    /\ FnIn(attempts, Addrs, 0..MaxAtt)
    /\ collisions \subseteq Addrs
    /\ deadCollisions \in 0..MaxColl
    /\ \A i \in DOMAIN ids : ids[i] \in 0..N
    /\ FnIn(wit, Addrs, BOOLEAN)

DisjointTables ==
    \A a \in Addrs : ~(inTried[a] /\ refCount[a] > 0)

CountsMatch ==
    /\ \A a \in Addrs : refCount[a] = Cardinality({s \in 1..NSlots : newTbl[s] = a})
    /\ \A a \in Addrs : inTried[a] <=> (triedTbl[TSlot[a]] = a)
    /\ \A s \in 1..TSlots : triedTbl[s] # 0 => TSlot[triedTbl[s]] = s
    /\ \A s \in 1..NSlots : newTbl[s] # 0 => NSlot[newTbl[s]] = s
    /\ \A a \in Addrs : Present(a) <=> Cardinality({i \in DOMAIN ids : ids[i] = a}) = 1
    /\ \A a \in Addrs : ~Present(a) => Cardinality({i \in DOMAIN ids : ids[i] = a}) = 0
    /\ deadCollisions = Cardinality({i \in DOMAIN ids : ids[i] = 0})

TriedHasSuccess ==
    \A a \in Addrs : inTried[a] => lastSuccess[a] > 0

CollisionBounds ==
    /\ Cardinality(collisions) + deadCollisions <= MaxColl
    /\ \A a \in collisions : Present(a) /\ ~inTried[a] /\ triedTbl[TSlot[a]] # 0

WNoTried == TriedCount = 0
WNoCollision == collisions = {}
WNoDeadColl == deadCollisions = 0
WNoTerrible == \A a \in Addrs : ~Present(a) \/ ~IsTerrible(a)
====
