---------------------------- MODULE HeadersSync ----------------------------
EXTENDS Integers, Sequences, FiniteSets, TLC, Util

CONSTANTS Mode,
          AnnMode,
          P, B, M, Cmax, Wmin, NH0, NHmax, NL, FH, NF,
          MinCW,
          TipH,
          CommitCheckOn,
          SkipAfterTargetOn,
          MaxCommitOn,
          RequestOnTransitionOn,
          PresyncContinuityOn,
          SendHeadersGateOn,
          AncestorGateOn,
          NearTipWorkOn

VARIABLES hlen, stored, sync, ask, recent, askover, sent, clock, gh
vars == <<hlen, stored, sync, ask, recent, askover, sent, clock, gh>>

Genesis == <<"H", 0>>
Canon(b, h) == IF h = 0 \/ (b = "F" /\ h <= FH) THEN <<"H", h>> ELSE <<b, h>>
Parent(x) == Canon(x[1], x[2] - 1)
HW(x) == IF x[1] = "H" THEN 2 ELSE 1
CumWork(x) == CASE x[1] = "H" -> 2 * x[2] [] x[1] = "L" -> x[2] [] OTHER -> 2 * FH + (x[2] - FH)
BLen(b) == CASE b = "H" -> hlen [] b = "L" -> NL [] OTHER -> NF
Last(s) == s[Len(s)]
Known(st) == st \cup {Genesis}
Best(st) == CHOOSE x \in Known(st) : \A y \in Known(st) : CumWork(y) <= CumWork(x)

TipHdr == <<"H", TipH>>
TipWork == CumWork(TipHdr)
NearTipBuf == 144
NearTipWork == IF ~NearTipWorkOn THEN 0
               ELSE IF TipWork > NearTipBuf * HW(TipHdr) THEN TipWork - NearTipBuf * HW(TipHdr) ELSE 0
AntiDoSWork == IF NearTipWork > Wmin THEN NearTipWork ELSE Wmin
IsAncestor(a, b) ==
    a[2] <= b[2] /\ (a[2] = 0 \/ a[1] = b[1] \/ (a[1] = "H" /\ b[1] = "F" /\ a[2] <= FH))
IsAncestorOfBestOrTip(st, x) ==
    x \in Known(st) /\ (IsAncestor(x, Best(st)) \/ IsAncestor(x, TipHdr))

Fail == [st |-> "fail"]
NoSync == [st |-> "none"]
ExpireSecs == 121
SyncCap == Cmax + (6 * ExpireSecs * clock) \div P
NewSync(start, o) == [st |-> "pre", start |-> start, off |-> o, h |-> start[2], last |-> start, work |-> CumWork(start),
                      comm |-> <<>>, bh |-> 0, blast |-> start, buf |-> <<>>, rwork |-> 0, all |-> FALSE,
                      cmax |-> SyncCap, target |-> AntiDoSWork]

RECURSIVE Pre(_, _, _)
Pre(s, msg, i) ==
    IF i > Len(msg) THEN s ELSE
    LET hdr == msg[i]
        nh == s.h + 1
        c == IF nh % P = s.off THEN Append(s.comm, hdr) ELSE s.comm
    IN IF MaxCommitOn /\ Len(c) > s.cmax THEN Fail
       ELSE Pre([s EXCEPT !.comm = c, !.work = @ + HW(hdr), !.last = hdr, !.h = nh], msg, i + 1)

RECURSIVE Redl(_, _, _)
Redl(s, msg, i) ==
    IF i > Len(msg) THEN s ELSE
    LET hdr == msg[i]
        nh == s.bh + 1
        rw == s.rwork + HW(hdr)
        all == s.all \/ rw >= AntiDoSWork
        check == CommitCheckOn /\ (~all \/ ~SkipAfterTargetOn) /\ nh % P = s.off
    IN IF Parent(hdr) # s.blast THEN Fail
       ELSE IF check /\ (s.comm = <<>> \/ Head(s.comm) # hdr) THEN Fail
       ELSE Redl([s EXCEPT !.rwork = rw, !.all = all, !.comm = IF check THEN Tail(@) ELSE @,
                           !.buf = Append(@, hdr), !.bh = nh, !.blast = hdr], msg, i + 1)

Ret(ok, more, s, rel) == [ok |-> ok, more |-> more, s |-> s, rel |-> rel]
NRel(r) == IF r.all THEN Len(r.buf) ELSE IF Len(r.buf) > B THEN Len(r.buf) - B ELSE 0

PNH(s, msg, full) ==
    IF s.st = "pre" THEN
        IF PresyncContinuityOn /\ Parent(msg[1]) # s.last THEN Ret(FALSE, FALSE, NoSync, <<>>)
        ELSE LET r == Pre(s, msg, 1) IN
             IF r.st = "fail" THEN Ret(FALSE, FALSE, NoSync, <<>>)
             ELSE LET r2 == IF r.work >= AntiDoSWork
                            THEN [r EXCEPT !.st = "redl", !.bh = s.start[2], !.blast = s.start, !.buf = <<>>,
                                           !.rwork = CumWork(s.start), !.all = FALSE]
                            ELSE r
                      more == full \/ (r2.st = "redl" /\ RequestOnTransitionOn)
                  IN Ret(TRUE, more, IF more THEN r2 ELSE NoSync, <<>>)
    ELSE LET r == Redl(s, msg, 1) IN
         IF r.st = "fail" THEN Ret(FALSE, FALSE, NoSync, <<>>)
         ELSE LET n == NRel(r)
                  r2 == [r EXCEPT !.buf = SubSeq(r.buf, n + 1, Len(r.buf))]
                  more == ~(r2.buf = <<>> /\ r2.all) /\ full
              IN Ret(TRUE, more, IF more THEN r2 ELSE NoSync, SubSeq(r.buf, 1, n))

Loc(s) == IF s.st = "pre" THEN s.last ELSE s.blast

MaybeSend(d, loc) ==
    IF d.recent THEN d
    ELSE IF Mode # "honest" THEN [d EXCEPT !.recent = TRUE, !.gh = Append(@, loc)]
    ELSE [d EXCEPT !.ask = IF Len(@) < 3 THEN Append(@, loc) ELSE @, !.recent = TRUE, !.askover = @ \/ Len(d.ask) >= 3,
                   !.gh = Append(@, loc)]

IsCont(d, msg) ==
    IF d.sync.st = "none" THEN [d |-> d, ok |-> FALSE, msg |-> msg] ELSE
    LET r == PNH(d.sync, msg, Len(msg) = M)
        d1 == [d EXCEPT !.recent = IF r.ok THEN FALSE ELSE @, !.sync = r.s]
    IN [d |-> IF r.more THEN MaybeSend(d1, Loc(r.s)) ELSE d1, ok |-> r.ok, msg |-> IF r.ok THEN r.rel ELSE msg]

Deliver(d0, msg, o) ==
    LET c == IsCont(d0, msg)
        d == c.d
        m == c.msg
        haveSync == d.sync.st # "none"
    IN IF m = <<>> THEN d
       ELSE IF Parent(m[1]) \notin Known(d.stored) THEN MaybeSend(d, Best(d.stored))
       ELSE LET d3 == [d EXCEPT !.recent = FALSE]
                val == c.ok \/ (IF AncestorGateOn THEN IsAncestorOfBestOrTip(d.stored, Last(m)) ELSE FALSE)
            IN IF ~val /\ CumWork(Last(m)) < AntiDoSWork
               THEN IF Len(m) = M THEN IsCont([d3 EXCEPT !.sync = NewSync(Parent(m[1]), o)], m).d ELSE d3
               ELSE LET d4 == [d3 EXCEPT !.stored = @ \cup Range(m)] IN
                    IF Len(msg) = M /\ ~haveSync THEN MaybeSend(d4, Last(m)) ELSE d4

D == [stored |-> stored, sync |-> sync, ask |-> ask, recent |-> recent, askover |-> askover, gh |-> <<>>]
Set(d) == /\ stored' = d.stored /\ sync' = d.sync /\ ask' = d.ask /\ recent' = d.recent /\ askover' = d.askover
            /\ gh' = d.gh /\ UNCHANGED clock

InitLoc == IF TipH = 0 THEN Genesis ELSE Parent(TipHdr)

Init ==
    /\ hlen = IF Mode = "honest" THEN NH0 ELSE NHmax
    /\ stored = {<<"H", h>> : h \in 1..TipH}
    /\ sync = NoSync
    /\ ask = IF Mode = "honest" THEN <<InitLoc>> ELSE <<>>
    /\ recent = TRUE
    /\ askover = FALSE
    /\ sent = -1
    /\ clock = 0
    /\ gh = <<InitLoc>>

HonestReply(o) ==
    /\ Mode = "honest" /\ ask # <<>>
    /\ LET loc == Head(ask)
           k == IF loc[2] + M <= hlen THEN M ELSE hlen - loc[2]
           d0 == [D EXCEPT !.ask = Tail(@)]
       IN /\ sent' = IF k <= 0 THEN hlen ELSE loc[2] + k
          /\ IF k <= 0 THEN o = 0 /\ Set([d0 EXCEPT !.sync = NoSync, !.recent = FALSE])
             ELSE Set(Deliver(d0, [i \in 1..k |-> <<"H", loc[2] + i>>], o))
    /\ UNCHANGED hlen

SentSendHeaders == ~SendHeadersGateOn \/ CumWork(Best(stored)) > MinCW
Announce(o) ==
    /\ Mode = "honest" /\ AnnMode # "none" /\ hlen < NHmax
    /\ hlen' = hlen + 1
    /\ IF AnnMode = "headers" /\ SentSendHeaders /\ sent >= hlen
       THEN /\ sent' = hlen + 1
            /\ Set(Deliver(D, <<<<"H", hlen + 1>>>>, o))
       ELSE /\ o = 0
            /\ Set(MaybeSend(D, Best(stored)))
            /\ UNCHANGED sent

Expire == /\ Mode = "honest" /\ recent /\ ask = <<>> /\ recent' = FALSE /\ clock' = clock + 1 /\ gh' = <<>>
          /\ UNCHANGED <<hlen, stored, sync, ask, askover, sent>>

AdvSend(b, s, k, o) ==
    /\ Mode = "adv"
    /\ s + k - 1 <= BLen(b)
    /\ Set(Deliver(D, [i \in 1..k |-> Canon(b, s + i - 1)], o))
    /\ UNCHANGED <<hlen, sent>>
AdvEmpty == /\ Mode = "adv" /\ sync' = NoSync /\ recent' = FALSE /\ gh' = <<>>
            /\ UNCHANGED <<hlen, stored, ask, askover, sent, clock>>

Next ==
    \/ \E o \in 0..(P - 1) : HonestReply(o) \/ Announce(o)
    \/ Expire
    \/ \E b \in {"H", "L", "F"}, s \in 1..NL, k \in 1..M, o \in 0..(P - 1) : AdvSend(b, s, k, o)
    \/ AdvEmpty
Spec == Init /\ [][Next]_vars
LiveSpec == Spec /\ WF_vars(\E o \in 0..(P - 1) : HonestReply(o)) /\ WF_vars(Expire)

CommBytes(s) == IF s.st = "none" THEN 0 ELSE (Len(s.comm) + 7) \div 8
BufBytes(s) == IF s.st # "redl" THEN 0 ELSE Len(s.buf) * 48
PeerSyncBytes(s) == CommBytes(s) + BufBytes(s)
MaxPeerSyncBytes(s) == ((s.cmax + 7) \div 8) + B * 48

OnlyHonestStored == \A x \in stored : x[1] = "H"
MemoryBound == sync.st = "none" \/ (Len(sync.comm) <= sync.cmax /\ Len(sync.buf) <= B)
ExactMemoryBound == MemoryBound /\ (sync.st = "none" \/ PeerSyncBytes(sync) <= MaxPeerSyncBytes(sync))
CommitDrainBound ==
    sync.st # "none" =>
        /\ Len(sync.comm) <= sync.cmax
        /\ (sync.st = "pre" => sync.work < sync.target /\ sync.buf = <<>>)
        /\ (sync.st = "redl" => (sync.all <=> sync.rwork >= sync.target))
NoStaleSyncAfterTarget ==
    sync.st = "redl" => ~sync.all
StoredChainConnected ==
    \A x \in stored : Parent(x) \in Known(stored)
RedlBufferConnected ==
    sync.st = "redl" =>
        /\ sync.bh >= sync.start[2]
        /\ Len(sync.buf) <= sync.bh - sync.start[2]
        /\ (sync.buf # <<>> =>
                /\ Last(sync.buf) = sync.blast
                /\ \A i \in 2..Len(sync.buf) : Parent(sync.buf[i]) = sync.buf[i - 1])
NoAskOverflow == ~askover
NeverOverrun == ~(sync.st = "redl" /\ sync.bh = 4 /\ sync.h = 5 /\ hlen = 6)
NeverRedl == sync.st # "redl"
NeverBufFull == sync.st # "redl" \/ Len(sync.buf) < B
NeverCommFull == sync.st = "none" \/ Len(sync.comm) < Cmax
NeverStored == stored = {}
NeverRestart == ~(sync.st = "pre" /\ sync.start[2] > 0)
HMax == IF NHmax >= NL /\ NHmax >= NF THEN NHmax ELSE IF NL >= NF THEN NL ELSE NF
Hdrs == {"H", "L", "F"} \X (0..HMax)
SyncRecs == [st : {"none"}]
            \cup [st : {"pre", "redl"}, start : Hdrs, off : 0..(P - 1), h : 0..(AntiDoSWork + 2 * M), last : Hdrs,
                  work : 0..(AntiDoSWork + 2 * M), comm : Seq(Hdrs), bh : 0..HMax, blast : Hdrs, buf : Seq(Hdrs),
                  rwork : 0..(2 * HMax), all : BOOLEAN, cmax : Nat, target : {AntiDoSWork}]
SyncOK(s) == s.st # "none" => /\ Len(s.comm) <= (IF MaxCommitOn THEN s.cmax ELSE (AntiDoSWork + 2 * M) \div P + 1)
                               /\ Len(s.buf) <= B
TypeOK ==
    /\ hlen \in NH0..NHmax
    /\ stored \subseteq Hdrs
    /\ sync \in SyncRecs
    /\ ask \in Seq(Hdrs)
    /\ recent \in BOOLEAN
    /\ askover \in BOOLEAN
    /\ sent \in -1..NHmax
    /\ clock \in Nat
    /\ gh \in Seq(Hdrs)
    /\ Len(ask) <= 3
    /\ SyncOK(sync)
Synced == <>[](\A h \in 1..hlen : <<"H", h>> \in stored)

MaxRedlBuf == IF sync.st = "redl" THEN Len(sync.buf) ELSE 0
MaxCommitments == IF sync.st = "none" THEN 0 ELSE Len(sync.comm)
MaxSyncBytes == PeerSyncBytes(sync)
=============================================================================
