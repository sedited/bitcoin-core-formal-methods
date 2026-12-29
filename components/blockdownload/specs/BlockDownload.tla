---------------------------- MODULE BlockDownload ----------------------------
EXTENDS Naturals, FiniteSets, Sequences, Util

CONSTANTS Peers, Good, Silent, Unready,
          Best, Has,
          N, W, PerPeer, MaxPar,
          NearTip,
          MaxDirect, MaxCmpct, MaxUnsol, MaxAnn, MaxReject, MaxInv,
          Ghosts,
          MutNoFinalize, MutNoInFlightCheck, MutNoHaveCheck, MutNoWindow, MutNoStallReset, MutNoDlTimeout,
          MutNoRemoveAll, MutWrongStaller, MutKeepQueue, MutNoPerPeer, MutNoParLimit, MutLagWindow,
          FetchOn, FixFetchRollback, MutFetchNoConn, MutAnnNoDirect, MutNoResolveUnk

VARIABLES have, fl, q, conn, stalling, cnt, flags, best, unk, ready, stranded
vars == <<have, fl, q, conn, stalling, cnt, flags, best, unk, ready, stranded>>

Blocks == 1..N
Low(S) == CHOOSE x \in S : \A y \in S : x <= y
RECURSIVE Asc(_)
Asc(S) == IF S = {} THEN <<>> ELSE <<Low(S)>> \o Asc(S \ {Low(S)})
FirstK(S, k) == {h \in S : Cardinality({g \in S : g < h}) < k}

Tip == CHOOSE h \in 0..N : (\A i \in 1..h : i \in have) /\ (h = N \/ h + 1 \notin have)
InFl(b) == fl[b] # <<>>

Init ==
    /\ have = {}
    /\ fl = [b \in Blocks |-> <<>>]
    /\ q = [p \in Peers |-> <<>>]
    /\ conn = [p \in Peers |-> TRUE]
    /\ stalling = [p \in Peers |-> FALSE]
    /\ cnt = [direct |-> 0, cmpct |-> 0, unsol |-> 0, ann |-> 0, reject |-> 0, inv |-> 0]
    /\ flags = {}
    /\ best = Best
    /\ unk = [p \in Peers |-> 0]
    /\ ready = [p \in Peers |-> p \notin Unready]
    /\ stranded = {}

KnownHdr == MaxOr0({best[x] : x \in Peers} \cup have)
ResolveBest(p, k) == IF ~MutNoResolveUnk /\ unk[p] > 0 /\ unk[p] <= k THEN Max(best[p], unk[p]) ELSE best[p]
ResolveUnk(p, k) == IF ~MutNoResolveUnk /\ unk[p] > 0 /\ unk[p] <= k THEN 0 ELSE unk[p]

Raise(p, b) == [best EXCEPT ![p] = Max(@, b)]

ReqQ(p, B) == [q EXCEPT ![p] = @ \o Asc(B \ Range(@))]
ReqFl(p, B) == [b \in Blocks |-> IF b \in B /\ p \notin Range(fl[b]) THEN Append(fl[b], p) ELSE fl[b]]

Gone(b, only) == {x \in Peers : b \in Range(q[x]) /\ (only = "all" \/ x = only)}
RemQ(qq, G, b) == [x \in Peers |-> IF x \in G THEN Remove(qq[x], b) ELSE qq[x]]
RemFl(ff, G, b) == [ff EXCEPT ![b] = SelectSeq(@, LAMBDA x : x \notin G)]
RemStall(G) == IF MutNoStallReset THEN stalling ELSE [x \in Peers |-> IF x \in G THEN FALSE ELSE stalling[x]]

Got(p, b, qq, ff) ==
    LET G == (IF MutNoRemoveAll THEN {} ELSE Gone(b, "all")) \cup {x \in Peers : x = p /\ b \in Range(qq[p])}
    IN /\ have' = have \cup {b}
       /\ q' = IF MutKeepQueue THEN qq ELSE RemQ(qq, G, b)
       /\ fl' = RemFl(ff, G, b)
       /\ stalling' = RemStall(G)
       /\ stranded' = stranded \ {b}

Lags == 0..(IF MutLagWindow THEN W - 1 ELSE 0)

ReqPlan(p, lag) ==
    LET bEff == ResolveBest(p, KnownHdr)
        count == IF MutNoPerPeer THEN PerPeer ELSE PerPeer - Len(q[p])
        wend == IF MutNoWindow THEN N ELSE Tip + W - lag
        maxh == Min(bEff, wend + 1)
        Skip(h) == (h \in have /\ ~MutNoHaveCheck) \/ (InFl(h) /\ ~MutNoInFlightCheck)
        cand == {h \in (Tip + 1)..maxh : ~Skip(h)}
        req == FirstK({h \in cand : h <= wend}, count)
        reached == req = {} /\ (wend + 1) \in cand
        infl == {h \in (Tip + 1)..wend : h \in Blocks /\ InFl(h) /\ h \notin have}
        wf == IF infl = {} THEN "none"
              ELSE IF MutWrongStaller THEN fl[Low(infl)][Len(fl[Low(infl)])] ELSE Head(fl[Low(infl)])
        staller == IF reached /\ wf # p THEN wf ELSE "none"
        q1 == ReqQ(p, req)
        flag == q1[p] = <<>> /\ staller # "none" /\ ~stalling[staller]
    IN [req |-> req, staller |-> staller, flag |-> flag]

ReqEnabled(p, lag) ==
    /\ conn[p] /\ ready[p]
    /\ \/ /\ Len(q[p]) < PerPeer /\ ResolveBest(p, KnownHdr) > Tip
          /\ LET r == ReqPlan(p, lag)
             IN r.req \ Range(q[p]) # {} \/ r.flag
       \/ ResolveBest(p, KnownHdr) # best[p] \/ ResolveUnk(p, KnownHdr) # unk[p]

RequestLag(p, lag) ==
    /\ ReqEnabled(p, lag)
    /\ IF Len(q[p]) < PerPeer /\ ResolveBest(p, KnownHdr) > Tip
       THEN LET r == ReqPlan(p, lag)
            IN /\ q' = ReqQ(p, r.req)
               /\ fl' = ReqFl(p, r.req)
               /\ stalling' = IF r.flag THEN [stalling EXCEPT ![r.staller] = TRUE] ELSE stalling
               /\ flags' = flags \cup (IF r.flag /\ r.staller \in Good THEN {"GoodStalled"} ELSE {})
       ELSE UNCHANGED <<q, fl, stalling, flags>>
    /\ best' = [best EXCEPT ![p] = ResolveBest(p, KnownHdr)]
    /\ unk' = [unk EXCEPT ![p] = ResolveUnk(p, KnownHdr)]
    /\ UNCHANGED <<have, conn, cnt, ready, stranded>>

Request(p) == \E lag \in Lags : RequestLag(p, lag)

RequestIdle(p) ==
    /\ conn[p] /\ ready[p]
    /\ \A lag \in Lags : ~ReqEnabled(p, lag)
    /\ best' = [best EXCEPT ![p] = ResolveBest(p, KnownHdr)]
    /\ unk' = [unk EXCEPT ![p] = ResolveUnk(p, KnownHdr)]
    /\ UNCHANGED <<have, fl, q, conn, stalling, cnt, flags, ready, stranded>>

DirectSet(last) == {h \in (Tip + 1)..last : h \notin have /\ ~InFl(h)}
DirectOk(C) == Cardinality(C) <= PerPeer \/ (Cardinality(C) = PerPeer + 1 /\ (Tip + 1) \in C)

DirectFetch(p, last) ==
    /\ NearTip /\ conn[p] /\ ready[p] /\ cnt.direct < MaxDirect /\ last <= Has[p] /\ last > Tip
    /\ LET C == DirectSet(last)
           k == PerPeer - Len(q[p])
           req == FirstK(C, k)
           top == Max(best[p], last)
           old == DirectOk(DirectSet(top)) /\ FirstK(DirectSet(top), k) = req
       IN /\ DirectOk(C) /\ req # {}
          /\ q' = ReqQ(p, req)
          /\ fl' = ReqFl(p, req)
          /\ flags' = flags \cup (IF Ghosts /\ ~old THEN {"PartialDirect"} ELSE {})
    /\ cnt' = [cnt EXCEPT !.direct = @ + 1]
    /\ LET k == Max(KnownHdr, last)
       IN /\ best' = [best EXCEPT ![p] = Max(ResolveBest(p, k), last)]
          /\ unk' = [unk EXCEPT ![p] = ResolveUnk(p, k)]
    /\ UNCHANGED <<have, conn, stalling, ready, stranded>>

DirectReq(p, last) ==
    IF NearTip /\ ~MutAnnNoDirect /\ last > Tip /\ DirectOk(DirectSet(last)) THEN FirstK(DirectSet(last), PerPeer - Len(q[p])) ELSE {}

Announce(p, b) ==
    /\ conn[p] /\ ready[p] /\ cnt.ann < MaxAnn /\ b <= Has[p] /\ b > best[p]
    /\ q' = ReqQ(p, DirectReq(p, b))
    /\ fl' = ReqFl(p, DirectReq(p, b))
    /\ LET k == Max(KnownHdr, b)
       IN /\ best' = [best EXCEPT ![p] = Max(ResolveBest(p, k), b)]
          /\ unk' = [unk EXCEPT ![p] = ResolveUnk(p, k)]
    /\ cnt' = [cnt EXCEPT !.ann = @ + 1]
    /\ UNCHANGED <<have, conn, stalling, flags, ready, stranded>>

Inv(p, b) ==
    /\ conn[p] /\ ready[p] /\ cnt.inv < MaxInv /\ b \in Blocks /\ b <= Has[p] /\ b > best[p]
    /\ LET k == KnownHdr
           b0 == ResolveBest(p, k)
           u0 == ResolveUnk(p, k)
       IN /\ best' = [best EXCEPT ![p] = IF b <= k THEN Max(b0, b) ELSE b0]
          /\ unk' = [unk EXCEPT ![p] = IF b <= k THEN u0 ELSE b]
    /\ cnt' = [cnt EXCEPT !.inv = @ + 1]
    /\ UNCHANGED <<have, fl, q, conn, stalling, flags, ready, stranded>>

CmpctOutcomes == {"got", "hold", "cancel"}

CmpctOutcome(p, b, o) ==
    /\ conn[p] /\ ready[p] /\ p \notin Good /\ cnt.cmpct < MaxCmpct
    /\ b \in Blocks /\ b \notin have /\ b > Tip /\ b <= Tip + 2 /\ b <= Has[p]
    /\ (InFl(b) \/ NearTip)
    /\ cnt' = [cnt EXCEPT !.cmpct = @ + 1]
    /\ best' = Raise(p, b)
    /\ LET mine == p \in Range(fl[b])
           slot == ((Len(fl[b]) < MaxPar \/ MutNoParLimit) /\ Len(q[p]) < PerPeer) \/ mine
           q1 == IF slot THEN ReqQ(p, {b}) ELSE q
           f1 == IF slot THEN ReqFl(p, {b}) ELSE fl
       IN CASE o = "got" -> Got(p, b, q1, f1)
            [] o = "hold" ->
                 /\ slot
                 /\ q' = q1 /\ fl' = f1 /\ UNCHANGED <<have, stalling, stranded>>
            [] o = "cancel" ->
                 /\ slot
                 /\ q' = RemQ(q1, {p}, b) /\ fl' = RemFl(f1, {p}, b) /\ stalling' = RemStall({p})
                 /\ stranded' = IF RemFl(f1, {p}, b)[b] = <<>> THEN stranded \ {b} ELSE stranded
                 /\ UNCHANGED have
    /\ UNCHANGED <<conn, flags, unk, ready>>

Cmpct(p, b) == \E o \in CmpctOutcomes : CmpctOutcome(p, b, o)

Deliver(p, b) ==
    /\ conn[p] /\ ready[p] /\ p \notin Silent /\ b \in Range(q[p]) /\ b \notin stranded
    /\ p \in Good => b = Head(q[p])
    /\ Got(p, b, q, fl)
    /\ UNCHANGED <<conn, cnt, flags, best, unk, ready>>

Reject(p, b) ==
    /\ conn[p] /\ ready[p] /\ p \notin Good /\ cnt.reject < MaxReject /\ b \in Range(q[p])
    /\ q' = RemQ(q, {p}, b)
    /\ fl' = RemFl(fl, {p}, b)
    /\ stalling' = RemStall({p})
    /\ stranded' = IF RemFl(fl, {p}, b)[b] = <<>> THEN stranded \ {b} ELSE stranded
    /\ cnt' = [cnt EXCEPT !.reject = @ + 1]
    /\ flags' = flags \cup (IF Ghosts THEN {"Rejected"} ELSE {})
    /\ UNCHANGED <<have, conn, best, unk, ready>>

Unsolicited(p, b) ==
    /\ conn[p] /\ ready[p] /\ p \notin Good /\ cnt.unsol < MaxUnsol
    /\ b \in Blocks /\ b \notin have /\ b <= Has[p] /\ b \notin Range(q[p])
    /\ Got(p, b, q, fl)
    /\ cnt' = [cnt EXCEPT !.unsol = @ + 1]
    /\ UNCHANGED <<conn, flags, best, unk, ready>>

Disconnect(p) ==
    /\ conn' = [conn EXCEPT ![p] = FALSE]
    /\ ready' = [ready EXCEPT ![p] = FALSE]
    /\ q' = [q EXCEPT ![p] = <<>>]
    /\ fl' = IF MutNoFinalize THEN fl ELSE [b \in Blocks |-> SelectSeq(fl[b], LAMBDA x : x # p)]
    /\ stranded' = {b \in stranded : (IF MutNoFinalize THEN fl[b] ELSE SelectSeq(fl[b], LAMBDA x : x # p)) # <<>>}
    /\ stalling' = [stalling EXCEPT ![p] = FALSE]
    /\ unk' = [unk EXCEPT ![p] = 0]
    /\ UNCHANGED <<have, cnt, flags, best>>

CompleteHandshake(p) ==
    /\ conn[p] /\ ~ready[p]
    /\ ready' = [ready EXCEPT ![p] = TRUE]
    /\ UNCHANGED <<have, fl, q, conn, stalling, cnt, flags, best, unk, stranded>>

StallTimeout(p) == conn[p] /\ ready[p] /\ stalling[p] /\ p \notin Good /\ Disconnect(p)
DlTimeout(p) == conn[p] /\ ready[p] /\ q[p] # <<>> /\ p \notin Good /\ ~MutNoDlTimeout /\ Disconnect(p)
Leave(p) == conn[p] /\ p \notin Good /\ Disconnect(p)

FetchBlock(p, b) ==
    /\ FetchOn /\ (conn[p] \/ MutFetchNoConn) /\ b \notin have
    /\ IF conn[p] /\ ~ready[p] /\ FixFetchRollback
       THEN UNCHANGED vars
       ELSE LET G == Gone(b, "all")
                q1 == RemQ(q, G, b)
                f1 == RemFl(fl, G, b)
            IN /\ q' = [q1 EXCEPT ![p] = Append(@, b)]
               /\ fl' = [f1 EXCEPT ![b] = Append(@, p)]
               /\ stalling' = RemStall(G)
               /\ stranded' = IF conn[p] /\ ~ready[p] THEN stranded \cup {b} ELSE stranded \ {b}
               /\ UNCHANGED <<have, conn, cnt, flags, best, unk, ready>>

Next == \E p \in Peers : \/ Request(p) \/ StallTimeout(p) \/ DlTimeout(p) \/ Leave(p) \/ CompleteHandshake(p)
                         \/ \E b \in Blocks : FetchBlock(p, b)
                         \/ \E b \in Blocks : \/ Deliver(p, b) \/ Cmpct(p, b) \/ Unsolicited(p, b)
                                              \/ DirectFetch(p, b) \/ Announce(p, b) \/ Inv(p, b) \/ Reject(p, b)

Spec == /\ Init /\ [][Next]_vars
        /\ \A p \in Peers : /\ WF_vars(Request(p)) /\ WF_vars(StallTimeout(p)) /\ WF_vars(DlTimeout(p))
                            /\ (p \in Good => WF_vars(\E b \in Blocks : Deliver(p, b)))

-----------------------------------------------------------------------------
InFlightConnected == \A b \in Blocks : \A p \in Range(fl[b]) : conn[p]

CountsMatch ==
    /\ \A p \in Peers, b \in Blocks : (p \in Range(fl[b])) <=> (b \in Range(q[p]))
    /\ \A p \in Peers : Len(q[p]) = Cardinality(Range(q[p]))
    /\ \A b \in Blocks : Len(fl[b]) = Cardinality(Range(fl[b]))

PerPeerLimit == \A p \in Peers : Len(q[p]) <= PerPeer

ParLimit == \A b \in Blocks : Len(fl[b]) <= (IF MaxCmpct > 0 THEN MaxPar ELSE 1)

NoHaveInFlight == \A b \in have : fl[b] = <<>>

WindowBound == \A b \in Blocks : InFl(b) => b <= Tip + W

StallJustified == \A p \in Peers : stalling[p] => (conn[p] /\ Tip < N /\ InFl(Tip + 1) /\ Head(fl[Tip + 1]) = p)

NoGoodStalled == "GoodStalled" \notin flags

NoStrandedInFlight == stranded = {}

BestKnown == \A p \in Peers : Best[p] <= best[p] /\ best[p] <= Has[p]

Complete == (\E g \in Good : Best[g] = N) => <>(have = Blocks)

StallAtWindowEnd ==
    [][\A x \in Peers : ~stalling[x] /\ stalling'[x] =>
                         \A h \in (Tip + 1)..Min(N, Tip + W) : h \in have \/ InFl(h)]_vars
StallClearOnProgress == [][\A x \in Peers : stalling[x] /\ ~stalling'[x] => ~conn'[x] \/ have' # have]_vars
StallNotClearedWhileBlocking ==
    [][\A x \in Peers :
         (stalling[x] /\ conn'[x] /\ Tip' = Tip /\ Tip < N /\ fl'[Tip + 1] # <<>> /\ Head(fl'[Tip + 1]) = x)
         => stalling'[x]]_vars
StallOnlyWhenBeyondWindow ==
    [][\A x \in Peers : ~stalling[x] /\ stalling'[x] => Tip + W < N]_vars
HaveMonotonic == [][have \subseteq have']_vars
TipMonotonic == [][Tip' >= Tip]_vars
NeverStalled == \A p \in Peers : ~stalling[p]
NeverStalledShared == \A p \in Peers : stalling[p] => Len(fl[Tip + 1]) = 1
NeverParallel == \A b \in Blocks : Len(fl[b]) <= 1
NeverFull == \A p \in Peers : Len(q[p]) < PerPeer
NeverWindowFull == \A b \in Blocks : InFl(b) => b < Tip + W
NeverDone == have # Blocks
NeverRaised == \A p \in Peers : best[p] = Best[p]
NeverAboveBest == \A p \in Peers, b \in Blocks : p \in Range(fl[b]) => b <= Best[p]
NeverRejected == "Rejected" \notin flags
NeverPartialDirect == "PartialDirect" \notin flags

TypeOK ==
    /\ have \subseteq Blocks
    /\ fl \in [Blocks -> Seq(Peers)]
    /\ q \in [Peers -> Seq(Blocks)]
    /\ conn \in [Peers -> BOOLEAN]
    /\ stalling \in [Peers -> BOOLEAN]
    /\ cnt \in [direct : 0..MaxDirect, cmpct : 0..MaxCmpct, unsol : 0..MaxUnsol, ann : 0..MaxAnn, reject : 0..MaxReject, inv : 0..MaxInv]
    /\ flags \subseteq {"GoodStalled", "PartialDirect", "Rejected"}
    /\ best \in [Peers -> 0..N]
    /\ unk \in [Peers -> 0..N]
    /\ ready \in [Peers -> BOOLEAN]
    /\ stranded \subseteq Blocks
    /\ \A b \in Blocks : Len(fl[b]) <= Cardinality(Peers)
    /\ \A p \in Peers : Len(q[p]) <= N

MaxInFlightBlocks == Cardinality({b \in Blocks : InFl(b)})
MaxInFlightEntries == SumOf(Peers, [p \in Peers |-> Len(q[p])])
MaxStalledPeers == Cardinality({p \in Peers : stalling[p]})
=============================================================================
