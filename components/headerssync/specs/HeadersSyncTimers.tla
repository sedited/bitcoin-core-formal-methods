-------------------------- MODULE HeadersSyncTimers --------------------------
EXTENDS Integers, Sequences, FiniteSets, TLC, Util

CONSTANTS Peers, Honest, Outbound, FullRelay,
          N, M, F, B,
          HRT, CST, HDT,
          MaxProtect, Delay, BlockInterval, Refill, AdvBudget, MaxRenewals,
          RenewOn, KeepTimestampOn, PeerProgressOn, Mut

ASSUME /\ Honest \subseteq Peers /\ Outbound \subseteq Peers /\ FullRelay \subseteq Peers
       /\ 0 <= F /\ F < M /\ M <= N
       /\ B >= 0 /\ HRT >= 1 /\ CST >= 1 /\ HDT >= 1 /\ MaxProtect >= 0
       /\ Delay >= 1 /\ BlockInterval >= 1 /\ Refill \in BOOLEAN /\ AdvBudget >= 0 /\ MaxRenewals >= 0
       /\ RenewOn \in BOOLEAN /\ KeepTimestampOn \in BOOLEAN /\ PeerProgressOn \in BOOLEAN

NONE   == -1
INF    == HDT + 1
LHash  == N + 1
AgeCap == IF Delay > HRT + 1 THEN Delay ELSE HRT + 1

Work(c, k) == IF c = "H" \/ k <= F THEN k ELSE F
SameHdr(c1, k1, c2, k2) == k1 = k2 /\ (c1 = c2 \/ k1 <= F)

Loc(c, k, fb) == [kind |-> "POS",   c |-> c,   k |-> k, fb |-> fb]
PrevLoc(k)    == [kind |-> "PREV",  c |-> "H", k |-> k, fb |-> k]
EmptyLoc      == [kind |-> "EMPTY", c |-> "H", k |-> 0, fb |-> 0]

Hdr(c, a, b, full, rage) ==
    [type |-> "HDR", c |-> c, from |-> a, to |-> b, full |-> full, rage |-> rage]
EmptyHdr(rage) ==
    [type |-> "EMPTY", c |-> "H", from |-> 0, to |-> 0, full |-> FALSE, rage |-> rage]
InvMsg ==
    [type |-> "INV", c |-> "H", from |-> 0, to |-> 0, full |-> FALSE, rage |-> AgeCap]

Reply(loc, rage) ==
    LET fork == IF loc.kind = "POS" /\ ~(loc.c = "H" \/ loc.k <= F) THEN loc.fb ELSE loc.k
    IN IF loc.kind = "PREV" /\ fork = N THEN Hdr("H", N, N, FALSE, rage)
       ELSE IF fork >= N THEN EmptyHdr(rage)
       ELSE Hdr("H", fork, fork + 1, fork + 1 < N, rage)

NoSync == [ph |-> "NONE", c |-> "H", pos |-> 0, sc |-> "H", start |-> 0,
           rc |-> "H", rpos |-> 0, rel |-> 0, all |-> FALSE, minWork |-> 0]

InitCS == [set |-> FALSE, left |-> 0, work |-> NONE, sent |-> FALSE, prog |-> 0, ren |-> 0]

Fresh == [sync |-> FALSE, hdr |-> -1, invTrig |-> FALSE, gh |-> HRT + 1, prot |-> FALSE,
          cs |-> InitCS, best |-> NONE, unk |-> NONE, hs |-> NoSync, reqs |-> <<>>,
          lwp |-> FALSE]

VARIABLES storedH, storedL, tip, nSyncStarted, protectCount, blockTriggered, blockLeft, newBlockNow,
          conn, peer, inbox, busy, smDone,
          inflightViolation, honestAborts, honestDisconnects, evictedWhileServing, preemptedHdrTimeout,
          justEvicted, advSent

vars == <<storedH, storedL, tip, nSyncStarted, protectCount, blockTriggered, blockLeft,
          newBlockNow, conn, peer, inbox, busy, smDone, inflightViolation, honestAborts,
          honestDisconnects, evictedWhileServing, preemptedHdrTimeout, justEvicted, advSent>>

View(p, inb) ==
    [storedH |-> storedH, storedL |-> storedL, tip |-> tip, nSync |-> nSyncStarted,
     protCnt |-> protectCount, blockTrig |-> blockTriggered,
     nPref |-> Cardinality({q \in Outbound : conn[q]}),
     honest |-> p \in Honest, outbound |-> p \in Outbound, full |-> p \in FullRelay, inb |-> inb,
     p |-> peer[p], viol |-> FALSE, abort |-> {}, disc |-> ""]

StoredIn(V, c, k) == IF c = "H" \/ k <= F THEN k <= V.storedH ELSE k <= V.storedL

IsReply(m) == m.type # "INV"

YoungRequest(V) ==
    \/ \E i \in DOMAIN V.p.reqs : V.p.reqs[i].loc.kind # "EMPTY" /\ V.p.reqs[i].age <= HRT
    \/ \E i \in DOMAIN V.inb : IsReply(V.inb[i]) /\ V.inb[i].rage <= HRT

CanSend(V) == V.p.gh > HRT \/ Mut = "noinflight"
SendGH(V, loc) ==
    IF CanSend(V)
    THEN [V EXCEPT !.p.gh   = 0,
                   !.p.reqs = IF V.honest THEN Append(@, [loc |-> loc, age |-> 0]) ELSE @,
                   !.viol   = @ \/ (V.honest /\ loc.kind # "EMPTY" /\ YoungRequest(V))]
    ELSE V

PBA(V) ==
    IF V.p.unk # NONE /\ V.p.unk <= N /\ V.p.unk <= V.storedH
    THEN [V EXCEPT !.p.best = Max(@, V.p.unk), !.p.unk = NONE]
    ELSE V

UBA(V, c, k) ==
    LET V1 == PBA(V)
    IN IF StoredIn(V1, c, k)
       THEN IF c = "H" \/ k <= F THEN [V1 EXCEPT !.p.best = Max(@, k)] ELSE V1
       ELSE [V1 EXCEPT !.p.unk = IF c = "H" \/ k <= F THEN k ELSE LHash]

Store(V, c, k) ==
    IF c = "H" \/ k <= F THEN [V EXCEPT !.storedH = Max(@, k)]
    ELSE [V EXCEPT !.storedL = Max(@, k), !.storedH = Max(@, F)]

PNH(hs, m) ==
    LET Fail(why) == [ok |-> FALSE, more |-> FALSE, hs |-> NoSync,
                      rc |-> "H", ra |-> 0, rb |-> 0, why |-> why]
    IN
    IF hs.ph = "PRE" THEN
        IF ~(m.from < m.to /\ SameHdr(m.c, m.from, hs.c, hs.pos))
        THEN Fail("presync: non-continuous")
        ELSE LET re   == Work(m.c, m.to) >= hs.minWork
                 more == m.full \/ re
                 hs1  == IF re
                         THEN [hs EXCEPT !.ph = "RE", !.c = m.c, !.pos = m.to, !.rc = hs.sc,
                                         !.rpos = hs.start, !.rel = hs.start, !.all = FALSE]
                         ELSE [hs EXCEPT !.c = m.c, !.pos = m.to]
             IN [ok |-> TRUE, more |-> more, hs |-> IF more THEN hs1 ELSE NoSync,
                 rc |-> "H", ra |-> 0, rb |-> 0,
                 why |-> IF more THEN "" ELSE "presync: incomplete message"]
    ELSE
        IF ~(m.from < m.to /\ SameHdr(m.c, m.from, hs.rc, hs.rpos))
        THEN Fail("redownload: non-continuous")
        ELSE IF ~(hs.all \/ Work(m.c, m.to) >= hs.minWork) /\ ~SameHdr(m.c, m.to, hs.c, m.to)
        THEN Fail("redownload: commitment mismatch")
        ELSE LET all  == hs.all \/ Work(m.c, m.to) >= hs.minWork
                 rel  == IF all THEN m.to ELSE IF m.to - hs.rel > B THEN m.to - B ELSE hs.rel
                 done == all /\ rel = m.to
                 more == ~done /\ m.full
             IN [ok |-> TRUE, more |-> more,
                 hs |-> IF more THEN [hs EXCEPT !.rc = m.c, !.rpos = m.to, !.rel = rel, !.all = all]
                                ELSE NoSync,
                 rc |-> m.c, ra |-> hs.rel, rb |-> rel,
                 why |-> IF done \/ more THEN "" ELSE "redownload: incomplete message"]

NextLoc(hs) == IF hs.ph = "PRE" THEN Loc(hs.c, hs.pos, hs.start) ELSE Loc(hs.rc, hs.rpos, hs.start)

IsCont(V, m) ==
    LET R  == PNH(V.p.hs, m)
        V1 == [V EXCEPT !.p.hs = R.hs, !.p.gh = IF R.ok THEN HRT + 1 ELSE @,
                        !.p.lwp = @ \/ (PeerProgressOn /\ R.ok)]
        V2 == IF R.more /\ Mut # "nomore" THEN SendGH(V1, NextLoc(R.hs)) ELSE V1
        V3 == IF R.why # "" /\ V.honest THEN [V2 EXCEPT !.abort = @ \cup {R.why}] ELSE V2
    IN [v |-> V3, ok |-> R.ok, rc |-> R.rc, ra |-> R.ra, rb |-> R.rb]

UPS(V, c, k, mayHaveMore) ==
    LET V1 == UBA(V, c, k)
        lowWork == V1.outbound /\ V1.tip < N /\ ~mayHaveMore /\ V1.p.best # NONE /\ V1.p.best < M
        V2 == IF lowWork THEN [V1 EXCEPT !.disc = "insufficient work"] ELSE V1
    IN IF /\ V2.disc = "" /\ V2.outbound /\ V2.full /\ V2.p.best # NONE
          /\ (V2.protCnt < MaxProtect \/ Mut = "protcap") /\ V2.p.best >= V2.tip /\ ~V2.p.prot
       THEN [V2 EXCEPT !.p.prot = TRUE, !.protCnt = @ + 1]
       ELSE V2

PHM(V, m) ==
    IF m.type = "EMPTY" THEN
        [V EXCEPT !.p.hs = NoSync, !.p.gh = HRT + 1,
                  !.abort = IF V.p.hs.ph # "NONE" /\ V.honest THEN @ \cup {"empty headers"} ELSE @]
    ELSE
    LET C  == IF V.p.hs.ph # "NONE" THEN IsCont(V, m)
              ELSE [v |-> V, ok |-> FALSE, rc |-> "H", ra |-> 0, rb |-> 0]
        V1 == C.v
        hc == IF C.ok THEN C.rc ELSE m.c
        ha == IF C.ok THEN C.ra ELSE m.from
        hb == IF C.ok THEN C.rb ELSE m.to
        haveSync == V1.p.hs.ph # "NONE"
    IN
    IF C.ok /\ ha = hb THEN V1
    ELSE IF ~StoredIn(V1, hc, ha) THEN
        UBA(SendGH(V1, Loc("H", V1.storedH, V1.storedH)), hc, hb)
    ELSE
    LET V2 == IF KeepTimestampOn /\ C.ok THEN V1 ELSE [V1 EXCEPT !.p.gh = HRT + 1]
        known     == StoredIn(V2, hc, hb)
        validated == C.ok \/ (known /\ (hc = "H" \/ hb <= F))
        thr       == IF Mut = "antidos" THEN 0 ELSE Max(M, V2.tip)
    IN
    IF ~validated /\ Work(hc, hb) < thr THEN
        IF m.full
        THEN IsCont([V2 EXCEPT !.p.hs = [NoSync EXCEPT !.ph = "PRE", !.c = hc, !.pos = ha,
                                         !.sc = hc, !.start = ha, !.minWork = thr]], m).v
        ELSE V2
    ELSE
    LET V3 == Store(V2, hc, hb)
        V4 == IF m.full /\ ~haveSync THEN SendGH(V3, Loc(hc, hb, hb)) ELSE V3
    IN UPS(V4, hc, hb, m.full)

PINV(V) ==
    LET V1 == UBA(V, "H", N)
    IN IF V1.storedH = N THEN V1
       ELSE IF V1.p.sync \/ (~V1.p.invTrig /\ ~V1.blockTrig)
            THEN LET V2 == SendGH(V1, Loc("H", V1.storedH, V1.storedH))
                 IN IF V1.p.sync THEN V2 ELSE [V2 EXCEPT !.p.invTrig = TRUE, !.blockTrig = TRUE]
            ELSE V1

CE(V) ==
    LET cs   == V.p.cs
        prog == IF RenewOn /\ V.p.hs.ph # "NONE" THEN V.p.hs.pos + V.p.hs.rpos ELSE 0
    IN
    IF V.p.prot \/ ~V.p.sync \/ ~V.outbound THEN V
    ELSE IF V.p.best # NONE /\ V.p.best >= V.tip THEN
        IF cs.set THEN [V EXCEPT !.p.cs = InitCS] ELSE V
    ELSE IF ~cs.set \/ (cs.work # NONE /\ V.p.best # NONE /\ V.p.best >= cs.work) THEN
        [V EXCEPT !.p.cs = [set |-> TRUE, left |-> CST, work |-> V.tip, sent |-> FALSE,
                            prog |-> prog, ren |-> cs.ren],
                  !.p.lwp = FALSE]
    ELSE IF /\ RenewOn /\ cs.left < 0 /\ cs.ren < MaxRenewals
            /\ IF PeerProgressOn THEN V.p.lwp ELSE prog > cs.prog THEN
        [V EXCEPT !.p.cs.left = CST, !.p.cs.prog = prog, !.p.cs.ren = cs.ren + 1, !.p.cs.sent = FALSE,
                  !.p.lwp = FALSE]
    ELSE IF cs.left < 0 THEN
        IF cs.sent THEN [V EXCEPT !.disc = "old chain"]
        ELSE LET V1 == SendGH(V, IF cs.work = 0 THEN EmptyLoc ELSE PrevLoc(cs.work))
             IN [V1 EXCEPT !.p.cs.sent = TRUE, !.p.cs.left = HRT]
    ELSE V

SM(V, bif) ==
    LET start   == ~V.p.sync /\ ((V.nSync = 0 /\ (V.outbound \/ V.nPref = 0 \/ ~bif)) \/ V.storedH = N)
        V1      == IF start THEN SendGH(V, PrevLoc(V.storedH)) ELSE V
        V2      == PBA(IF start /\ CanSend(V)
                       THEN [V1 EXCEPT !.p.sync = TRUE, !.p.hdr = HDT, !.nSync = @ + 1]
                       ELSE V1)
        prefSub == IF V2.outbound THEN 1 ELSE 0
        V3      == IF V2.p.sync /\ V2.p.hdr # INF
                   THEN IF V2.storedH < N
                        THEN IF V2.p.hdr < 0 /\ V2.nSync = 1 /\ (V2.nPref - prefSub) >= 1
                             THEN [V2 EXCEPT !.disc = "headers timeout"]
                             ELSE V2
                        ELSE [V2 EXCEPT !.p.hdr = INF]
                   ELSE V2
    IN IF V3.disc # "" THEN V3 ELSE CE(V3)

TimerReasons == {"old chain", "headers timeout"}

Commit(p, V, inb) ==
    LET gone    == V.disc # ""
        serving == V.p.hs.ph # "NONE" \/ V.p.reqs # <<>> \/ \E i \in DOMAIN inb : IsReply(inb[i])
    IN /\ storedH'        = V.storedH
       /\ storedL'        = V.storedL
       /\ blockTriggered' = V.blockTrig
       /\ nSyncStarted'   = V.nSync - (IF gone /\ V.p.sync /\ Mut # "syncdec" THEN 1 ELSE 0)
       /\ protectCount'   = V.protCnt - (IF gone /\ V.p.prot THEN 1 ELSE 0)
       /\ conn'  = [conn  EXCEPT ![p] = ~gone]
       /\ peer'  = [peer  EXCEPT ![p] = IF gone THEN Fresh ELSE V.p]
       /\ inbox' = [inbox EXCEPT ![p] = IF gone THEN <<>> ELSE inb]
       /\ busy'  = [busy  EXCEPT ![p] = IF gone THEN 0 ELSE @]
       /\ inflightViolation' = (inflightViolation \/ V.viol)
       /\ honestAborts'      = honestAborts \cup V.abort
       /\ honestDisconnects' = IF gone /\ p \in Honest THEN honestDisconnects \cup {V.disc}
                               ELSE honestDisconnects
       /\ evictedWhileServing' = (evictedWhileServing \/
                                  (gone /\ p \in Honest /\ V.disc \in TimerReasons /\ serving))
       /\ preemptedHdrTimeout' = (preemptedHdrTimeout \/
                                  (gone /\ V.disc = "old chain" /\ V.p.sync /\ V.storedH < N
                                        /\ V.p.hdr >= 0 /\ V.p.hdr # INF))
       /\ justEvicted' = (justEvicted \/ gone)

Receive(p) ==
    /\ conn[p] /\ inbox[p] # <<>>
    /\ LET m  == Head(inbox[p])
           V0 == View(p, Tail(inbox[p]))
       IN Commit(p, IF m.type = "INV" THEN PINV(V0) ELSE PHM(V0, m), Tail(inbox[p]))
    /\ UNCHANGED <<tip, blockLeft, newBlockNow, smDone, advSent>>

SendMsgs(p) ==
    /\ conn[p] /\ ~smDone[p]
    /\ \E bif \in IF p \notin Outbound /\ nSyncStarted = 0 /\ ~peer[p].sync /\ tip < storedH /\ storedH >= M
                  THEN BOOLEAN ELSE {FALSE} :
          Commit(p, SM(View(p, inbox[p]), bif), inbox[p])
    /\ smDone' = [smDone EXCEPT ![p] = TRUE]
    /\ UNCHANGED <<tip, blockLeft, newBlockNow, advSent>>

Due(p) ==
    LET r == Head(peer[p].reqs)
    IN r.loc.kind = "EMPTY" \/ (r.age >= Delay /\ busy[p] = 0)

Respond(p) ==
    /\ p \in Honest /\ conn[p] /\ peer[p].reqs # <<>> /\ Due(p)
    /\ LET r == Head(peer[p].reqs)
       IN /\ peer' = [peer EXCEPT ![p].reqs = Tail(@)]
          /\ IF r.loc.kind = "EMPTY"
             THEN UNCHANGED <<inbox, busy>>
             ELSE /\ inbox' = [inbox EXCEPT ![p] = Append(@, Reply(r.loc, r.age))]
                  /\ busy'  = [busy EXCEPT ![p] = Delay]
    /\ UNCHANGED <<storedH, storedL, tip, nSyncStarted, protectCount, blockTriggered, blockLeft,
                   newBlockNow, conn, smDone, inflightViolation, honestAborts,
                   honestDisconnects, evictedWhileServing, preemptedHdrTimeout, justEvicted, advSent>>

NewBlock ==
    /\ ~newBlockNow
    /\ newBlockNow' = TRUE
    /\ blockLeft' = BlockInterval
    /\ blockTriggered' = FALSE
    /\ inbox' = [p \in Peers |-> IF conn[p] /\ p \in Honest THEN Append(inbox[p], InvMsg) ELSE inbox[p]]
    /\ UNCHANGED <<storedH, storedL, tip, nSyncStarted, protectCount, conn, peer, busy, smDone,
                   inflightViolation, honestAborts, honestDisconnects, evictedWhileServing,
                   preemptedHdrTimeout, justEvicted, advSent>>

BlockDownload ==
    /\ tip < storedH /\ storedH >= M
    /\ \E q \in Peers : conn[q] /\ peer[q].best >= M /\ peer[q].best > tip
    /\ tip' = tip + 1
    /\ UNCHANGED <<storedH, storedL, nSyncStarted, protectCount, blockTriggered, blockLeft,
                   newBlockNow, conn, peer, inbox, busy, smDone, inflightViolation, honestAborts,
                   honestDisconnects, evictedWhileServing, preemptedHdrTimeout, justEvicted, advSent>>

Reconnect(p) ==
    /\ Refill /\ ~conn[p]
    /\ conn'   = [conn   EXCEPT ![p] = TRUE]
    /\ peer'   = [peer   EXCEPT ![p] = Fresh]
    /\ inbox'  = [inbox  EXCEPT ![p] = <<>>]
    /\ busy'   = [busy   EXCEPT ![p] = 0]
    /\ smDone' = [smDone EXCEPT ![p] = FALSE]
    /\ UNCHANGED <<storedH, storedL, tip, nSyncStarted, protectCount, blockTriggered, blockLeft,
                   newBlockNow, inflightViolation, honestAborts, honestDisconnects,
                   evictedWhileServing, preemptedHdrTimeout, justEvicted, advSent>>

AdvMsgs == {Hdr(c, a, a + 1, f, AgeCap) : c \in {"H", "L"}, a \in 0..(N - 1), f \in BOOLEAN}
           \cup {EmptyHdr(AgeCap), InvMsg}
AdvSend(p) ==
    /\ p \notin Honest /\ conn[p] /\ inbox[p] = <<>> /\ (AdvBudget = 0 \/ advSent < AdvBudget)
    /\ \E m \in AdvMsgs : inbox' = [inbox EXCEPT ![p] = <<m>>]
    /\ advSent' = IF AdvBudget = 0 THEN advSent ELSE advSent + 1
    /\ UNCHANGED <<storedH, storedL, tip, nSyncStarted, protectCount, blockTriggered, blockLeft,
                   newBlockNow, conn, peer, busy, smDone, inflightViolation, honestAborts,
                   honestDisconnects, evictedWhileServing, preemptedHdrTimeout, justEvicted>>

Tick ==
    /\ \A p \in Peers : conn[p] => (smDone[p] /\ inbox[p] = <<>>)
    /\ \A p \in Honest : (conn[p] /\ peer[p].reqs # <<>>) => ~Due(p)
    /\ blockLeft > 0 \/ newBlockNow
    /\ newBlockNow' = FALSE
    /\ blockLeft'   = IF newBlockNow THEN BlockInterval - 1 ELSE blockLeft - 1
    /\ smDone'      = [p \in Peers |-> FALSE]
    /\ busy'        = [p \in Peers |-> Max(busy[p] - 1, 0)]
    /\ peer' = [p \in Peers |->
                  LET P == peer[p]
                  IN [P EXCEPT !.gh   = Min(P.gh + 1, HRT + 1),
                               !.hdr  = IF P.hdr = INF THEN INF ELSE Max(P.hdr - 1, -1),
                               !.cs   = IF P.cs.set THEN [P.cs EXCEPT !.left = Max(P.cs.left - 1, -1)]
                                        ELSE P.cs,
                               !.reqs = [i \in DOMAIN P.reqs |->
                                           [P.reqs[i] EXCEPT !.age = Min(P.reqs[i].age + 1, AgeCap)]]]]
    /\ justEvicted' = FALSE
    /\ UNCHANGED <<storedH, storedL, tip, nSyncStarted, protectCount, blockTriggered, conn, inbox,
                   inflightViolation, honestAborts, honestDisconnects, evictedWhileServing,
                   preemptedHdrTimeout, advSent>>

Init ==
    /\ storedH = 0 /\ storedL = F /\ tip = 0
    /\ nSyncStarted = 0 /\ protectCount = 0 /\ blockTriggered = FALSE
    /\ blockLeft = BlockInterval /\ newBlockNow = FALSE
    /\ conn  = [p \in Peers |-> TRUE]
    /\ peer  = [p \in Peers |-> Fresh]
    /\ inbox = [p \in Peers |-> <<>>]
    /\ busy  = [p \in Peers |-> 0]
    /\ smDone = [p \in Peers |-> FALSE]
    /\ inflightViolation = FALSE /\ honestAborts = {} /\ honestDisconnects = {}
    /\ evictedWhileServing = FALSE /\ preemptedHdrTimeout = FALSE /\ justEvicted = FALSE
    /\ advSent = 0

Next ==
    \/ Tick \/ NewBlock \/ BlockDownload
    \/ \E p \in Peers : Receive(p) \/ SendMsgs(p) \/ Respond(p) \/ Reconnect(p) \/ AdvSend(p)

Spec == Init /\ [][Next]_vars

FairSpec ==
    /\ Spec
    /\ WF_vars(Tick) /\ WF_vars(BlockDownload) /\ WF_vars(blockLeft = 0 /\ NewBlock)
    /\ \A p \in Peers : WF_vars(Receive(p)) /\ WF_vars(SendMsgs(p))
    /\ \A p \in Honest : WF_vars(Respond(p)) /\ WF_vars(Reconnect(p))

Chains == {"H", "L"}
Msgs == [type : {"HDR", "EMPTY", "INV"}, c : Chains, from : 0..N, to : 0..N, full : BOOLEAN, rage : 0..AgeCap]
Locs == [kind : {"POS", "PREV", "EMPTY"}, c : Chains, k : 0..N, fb : 0..N]
HsRecs == [ph : {"NONE", "PRE", "RE"}, c : Chains, pos : 0..N, sc : Chains, start : 0..N,
           rc : Chains, rpos : 0..N, rel : 0..N, all : BOOLEAN, minWork : 0..N]
CsRecs == [set : BOOLEAN, left : -1..Max(CST, HRT), work : {NONE} \cup 0..N, sent : BOOLEAN, prog : 0..(2 * N),
           ren : 0..MaxRenewals]
PeerRecs == [sync : BOOLEAN, hdr : -1..INF, invTrig : BOOLEAN, gh : 0..(HRT + 1), prot : BOOLEAN, cs : CsRecs,
             best : {NONE} \cup 0..N, unk : {NONE} \cup 0..LHash, hs : HsRecs,
             reqs : Seq([loc : Locs, age : 0..AgeCap]), lwp : BOOLEAN]
AbortWhy == {"presync: non-continuous", "presync: incomplete message", "redownload: non-continuous",
             "redownload: commitment mismatch", "redownload: incomplete message", "empty headers"}
TypeOK ==
    /\ storedH \in 0..N
    /\ storedL \in F..N
    /\ tip \in 0..N
    /\ nSyncStarted \in 0..Cardinality(Peers)
    /\ protectCount \in 0..Cardinality(Peers)
    /\ blockTriggered \in BOOLEAN
    /\ blockLeft \in 0..BlockInterval
    /\ newBlockNow \in BOOLEAN
    /\ conn \in [Peers -> BOOLEAN]
    /\ peer \in [Peers -> PeerRecs]
    /\ inbox \in [Peers -> Seq(Msgs)]
    /\ busy \in [Peers -> 0..Delay]
    /\ smDone \in [Peers -> BOOLEAN]
    /\ inflightViolation \in BOOLEAN
    /\ honestAborts \subseteq AbortWhy
    /\ honestDisconnects \subseteq {"insufficient work", "old chain", "headers timeout"}
    /\ evictedWhileServing \in BOOLEAN
    /\ preemptedHdrTimeout \in BOOLEAN
    /\ justEvicted \in BOOLEAN
    /\ advSent \in 0..AdvBudget
    /\ \A p \in Peers : Len(inbox[p]) <= 4

AntiDoS == storedL = F

ProtectCount ==
    /\ protectCount = Cardinality({p \in Peers : conn[p] /\ peer[p].prot})
    /\ protectCount <= MaxProtect

SyncCount == nSyncStarted = Cardinality({p \in Peers : conn[p] /\ peer[p].sync})

SingleGetHeadersInFlight == ~inflightViolation

NoHonestSyncAborted == honestAborts = {}

NoEvictionWhileServing == ~evictedWhileServing

HeadersTimeoutGoverns == ~preemptedHdrTimeout

EventuallySynced == <>[](storedH = N)
EvictionsStop    == <>[]~justEvicted

NeverRE == \A p \in Peers : peer[p].hs.ph # "RE"
NeverSynced == storedH < N
NeverProtected == protectCount = 0
NeverEvicted == ~justEvicted
NeverOldChain == "old chain" \notin honestDisconnects
NeverHeadersTimeout == "headers timeout" \notin honestDisconnects
NoInboundTimeoutBypass ==
    ~\E p \in Peers \ Outbound :
        conn[p] /\ ~peer[p].sync /\ peer[p].hs.ph = "RE" /\ peer[p].gh > HRT
=============================================================================
