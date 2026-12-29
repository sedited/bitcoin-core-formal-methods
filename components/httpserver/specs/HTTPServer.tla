------------------------------ MODULE HTTPServer ------------------------------
EXTENDS Naturals, Sequences, FiniteSets, Util

CONSTANTS NC, NW, Script, Pipe, SplitOn, MaxConn, QDepth, KCap, SendCap,
          ShutdownOn, TimeoutOn, DeadlineOn, AbortOn,
          ResetOn, SendBlockOn, SlowOn,
          FixCloseStop, FixKaLock, FixThrowClose, FixParseFlush, FixFreshIdle, FixListenSpin, FixSilent,
          OldSendReady, Mut

VARIABLES s, net, cli, pool, w, io, m, err

vars == <<s, net, cli, pool, w, io, m, err>>

C == 1..NC
Wk == 0..NW
Hold == {"ka", "append", "setready", "osend", "clear"}
Ref == Hold \cup {"ret"}
NoReq == [st |-> "null", r |-> 0]
NoUnit == [r |-> 0, i |-> 0, n |-> 0, cl |-> FALSE]
NoRep == [ver |-> 1, st |-> 0, rs |-> "", hs |-> <<>>, bl |-> 0]
Idle == [pc |-> "wait", c |-> 1, r |-> 0, u |-> <<>>, kv |-> FALSE, an |-> FALSE, h |-> NoRep]

ClockNow == 1767225600
DateStr == "Thu, 01 Jan 2026 00:00:00 GMT"
DefaultType == "text/html; charset=ISO-8859-1"
OkLen(q) == IF q.sz >= 2 THEN 100 ELSE 0
ErrLen == 3
QFullLen == 25
BigLen == 33554305

StatusText(st) ==
    CASE st = 200 -> "OK"
      [] st = 204 -> "No Content"
      [] st = 400 -> "Bad Request"
      [] st = 413 -> "Content too large"
      [] st = 500 -> "Internal Server Error"
      [] st = 503 -> "Service Unavailable"

Hdr(k, v) == [k |-> k, v |-> v, n |-> -1]
NoStore == <<Hdr("Cache-Control", "no-store")>>
ReqConn(q) == IF q.v >= 1 THEN (IF q.cl THEN "close" ELSE "") ELSE (IF q.cl THEN "" ELSE "keep-alive")

WriteReply(v, rc, st, bl, pre) ==
    LET nb == st # 204 /\ (st < 100 \/ st >= 200)
        ka0 == v = 0 /\ rc = "keep-alive"
        h1 == pre \o (IF ka0 THEN <<Hdr("Connection", "keep-alive")>> ELSE <<>>)
        h2 == h1 \o (IF v >= 1 THEN <<Hdr("Date", DateStr)>> ELSE <<>>)
        h3 == h2 \o (IF nb /\ (ka0 \/ v >= 1) THEN <<[k |-> "Content-Length", v |-> "", n |-> bl]>> ELSE <<>>)
        h4 == h3 \o (IF nb /\ ~\E i \in 1..Len(h3) : h3[i].k = "Content-Type" THEN <<Hdr("Content-Type", DefaultType)>>
                     ELSE <<>>)
        h5 == IF rc = "close" THEN SelectSeq(h4, LAMBDA e : e.k # "Connection") \o <<Hdr("Connection", "close")>>
              ELSE h4
    IN [rep |-> [ver |-> v, st |-> st, rs |-> StatusText(st), hs |-> h5, bl |-> bl],
        ka |-> (ka0 \/ v >= 1) /\ rc # "close"]

SetMin(S) == CHOOSE x \in S : \A y \in S : x <= y

Units(j, n, an) == [i \in 1..n |-> [r |-> j, i |-> i, n |-> n, cl |-> an]]

Fresh(cn) == [conn |-> cn, rbuf |-> <<>>, req |-> NoReq, rbusy |-> FALSE, cbusy |-> ~FixFreshIdle,
              sready |-> FALSE, sbuf |-> <<>>, ka |-> FALSE, disc |-> FALSE, why |-> "",
              stale |-> FALSE, rdead |-> 0, closing |-> FALSE, gone |-> "", badr |-> 0, hist |-> <<>>]

M0 == [pc |-> "run", disp |-> "dispatch", stopAcc |-> FALSE, discAll |-> FALSE, intNet |-> FALSE]
Base0 == [s |-> [c \in C |-> Fresh("none")], net |-> [c \in C |-> [in |-> <<>>, out |-> <<>>]], m |-> M0]

OpenCount == Cardinality({c \in C : s[c].conn = "open"})
Backlog == {c \in C : s[c].conn = "backlog"}
Referenced(c) == s[c].conn = "open" \/ c \in io.snap \/ (Mut # "noref" /\ \E x \in Wk : w[x].pc \in Ref /\ w[x].c = c)
                 \/ (Mut = "strongref" /\ \E i \in 1..Len(pool.q) : pool.q[i].c = c)
Closed(c) == cli[c].st = "closed"
Fin(c) == Cardinality(cli[c].ans)
ServerEOF(c) == s[c].conn = "dead" /\ net[c].out = <<>>

-----------------------------------------------------------------------------

Sent(y, ko, n) ==
    LET rest == SubSeq(y.sbuf, n + 1, Len(y.sbuf))
        ko2 == ko \o SubSeq(y.sbuf, 1, n)
    IN IF rest # <<>>
       THEN [sv |-> [y EXCEPT !.sbuf = rest, !.sready = TRUE, !.cbusy = TRUE, !.stale = FALSE],
             ko |-> ko2, kept |-> FALSE]
       ELSE IF y.ka
       THEN [sv |-> [y EXCEPT !.sbuf = rest, !.sready = FALSE, !.cbusy = FALSE, !.stale = FALSE],
             ko |-> ko2, kept |-> y.closing]
       ELSE [sv |-> [y EXCEPT !.sbuf = rest, !.sready = FALSE, !.cbusy = FALSE, !.disc = TRUE,
                              !.why = IF y.disc THEN y.why ELSE "done"],
             ko |-> ko2, kept |-> FALSE]

Drain(y, ko, dead) ==
    IF y.sbuf = <<>> THEN {[sv |-> y, ko |-> ko, kept |-> FALSE]}
    ELSE IF dead
    THEN {[sv |-> [y EXCEPT !.sready = FALSE, !.disc = TRUE, !.why = IF y.disc THEN y.why ELSE "senderr"],
           ko |-> ko, kept |-> FALSE]}
    ELSE IF Len(ko) >= KCap
    THEN {[sv |-> [y EXCEPT !.sready = TRUE, !.cbusy = TRUE], ko |-> ko, kept |-> FALSE]}
    ELSE {Sent(y, ko, n) : n \in 1..Min(Len(y.sbuf), KCap - Len(ko))}
         \cup IF SendBlockOn THEN {[sv |-> [y EXCEPT !.sready = TRUE, !.cbusy = TRUE], ko |-> ko, kept |-> FALSE]} ELSE {}

DataLen(ki) ==
    LET e == {i \in 1..Len(ki) : ki[i].p \in {"eof", "rst"}}
    IN IF e = {} THEN Len(ki) ELSE SetMin(e) - 1

Recv(y, ki) ==
    IF ki = <<>> THEN {[sv |-> y, ki |-> ki]}
    ELSE IF Head(ki).p = "eof"
    THEN {[sv |-> [y EXCEPT !.disc = TRUE, !.why = IF y.disc THEN y.why ELSE "eof"], ki |-> ki]}
    ELSE IF Head(ki).p = "rst"
    THEN {[sv |-> [y EXCEPT !.disc = TRUE, !.why = IF y.disc THEN y.why ELSE "recverr"], ki |-> ki]}
    ELSE {[sv |-> [y EXCEPT !.rbuf = @ \o SubSeq(ki, 1, n), !.cbusy = TRUE, !.stale = FALSE],
           ki |-> SubSeq(ki, n + 1, Len(ki))] : n \in 1..DataLen(ki)}

Parse(rq, rb) ==
    IF rb = <<>> \/ rq.st \in {"complete", "error"} THEN [rq |-> rq, rb |-> rb, bad |-> 0, code |-> 0]
    ELSE IF rq.st = "partial"
    THEN IF Head(rb).p = "tail"
         THEN [rq |-> [st |-> "complete", r |-> rq.r], rb |-> Tail(rb), bad |-> 0, code |-> 0]
         ELSE IF Head(rb).p = "cfrag"
         THEN IF Len(rb) > 1 /\ rb[2].p = "tail"
              THEN [rq |-> [st |-> "complete", r |-> rq.r], rb |-> Tail(Tail(rb)), bad |-> 0, code |-> 0]
              ELSE [rq |-> rq, rb |-> rb, bad |-> 0, code |-> 0]
         ELSE IF Len(rb) > 1 /\ rb[2].p = "tail"
         THEN [rq |-> [st |-> "complete", r |-> rq.r], rb |-> Tail(Tail(rb)), bad |-> 0, code |-> 0]
         ELSE [rq |-> rq, rb |-> Tail(rb), bad |-> 0, code |-> 0]
    ELSE IF Head(rb).p = "full"
    THEN [rq |-> [st |-> "complete", r |-> Head(rb).r], rb |-> Tail(rb), bad |-> 0, code |-> 0]
    ELSE IF Head(rb).p = "bad"
    THEN [rq |-> [st |-> "error", r |-> Head(rb).r], rb |-> <<>>, bad |-> Head(rb).r, code |-> 400]
    ELSE IF Head(rb).p = "toolarge"
    THEN [rq |-> [st |-> "error", r |-> Head(rb).r], rb |-> <<>>, bad |-> Head(rb).r, code |-> 413]
    ELSE IF Head(rb).p = "frag"
    THEN IF Len(rb) > 1 /\ rb[2].p = "tail"
         THEN [rq |-> [st |-> "complete", r |-> Head(rb).r], rb |-> Tail(Tail(rb)), bad |-> 0, code |-> 0]
         ELSE [rq |-> [st |-> "init", r |-> Head(rb).r], rb |-> rb, bad |-> 0, code |-> 0]
    ELSE IF Head(rb).p = "cfrag"
    THEN IF Len(rb) > 1 /\ rb[2].p = "tail"
         THEN [rq |-> [st |-> "complete", r |-> Head(rb).r], rb |-> Tail(Tail(rb)), bad |-> 0, code |-> 0]
         ELSE [rq |-> [st |-> "partial", r |-> Head(rb).r], rb |-> rb, bad |-> 0, code |-> 0]
    ELSE IF Len(rb) > 2 /\ rb[2].p = "mid" /\ rb[3].p = "tail"
    THEN [rq |-> [st |-> "complete", r |-> Head(rb).r], rb |-> Tail(Tail(Tail(rb))), bad |-> 0, code |-> 0]
    ELSE IF Len(rb) > 1 /\ rb[2].p = "tail"
    THEN [rq |-> [st |-> "complete", r |-> Head(rb).r], rb |-> Tail(Tail(rb)), bad |-> 0, code |-> 0]
    ELSE IF Len(rb) > 1 /\ rb[2].p = "mid"
    THEN [rq |-> [st |-> "partial", r |-> Head(rb).r], rb |-> Tail(Tail(rb)), bad |-> 0, code |-> 0]
    ELSE [rq |-> [st |-> "partial", r |-> Head(rb).r], rb |-> Tail(rb), bad |-> 0, code |-> 0]

Reply(y, ko, dead, u, kv, an, h) ==
    LET was == y.sbuf = <<>>
        y1 == [y EXCEPT !.ka = kv, !.sbuf = @ \o u, !.sready = IF was THEN @ ELSE TRUE,
                        !.closing = @ \/ an, !.hist = Append(@, h)]
    IN {[sv |-> [o.sv EXCEPT !.rbusy = FALSE], ko |-> o.ko, kept |-> o.kept] :
          o \in IF was THEN Drain(y1, ko, dead) ELSE {[sv |-> y1, ko |-> ko, kept |-> FALSE]}}

Dispatch(c, y, j) ==
    LET q == Script[c][j]
        bl == IF Mut # "lateq" /\ m.disp = "reject" THEN 0 ELSE QFullLen
        wr == WriteReply(q.v, ReqConn(q), IF Mut = "badrej" THEN 500 ELSE 503, bl, NoStore)
    IN
    IF Len(pool.q) >= QDepth \/ (Mut # "lateq" /\ (m.disp = "reject" \/ ~pool.on \/ pool.int))
    THEN IF Mut = "drop503"
         THEN {[sv |-> y, ko |-> net[c].out, kept |-> FALSE, q |-> pool.q]}
         ELSE {[sv |-> o.sv, ko |-> o.ko, kept |-> o.kept, q |-> pool.q] :
                 o \in Reply(y, net[c].out, Closed(c), Units(j, 1, q.cl), wr.ka, q.cl, wr.rep)}
    ELSE {[sv |-> y, ko |-> net[c].out, kept |-> FALSE, q |-> Append(pool.q, [c |-> c, r |-> j])]}

BadReply(c, y, j, code) ==
    LET wr == WriteReply(1, "", code, 0, NoStore) IN
    IF FixParseFlush
    THEN {[sv |-> o.sv, ko |-> o.ko, kept |-> o.kept, q |-> pool.q] :
            o \in Reply(y, net[c].out, Closed(c), Units(j, 1, TRUE), FALSE, TRUE, wr.rep)}
    ELSE {[sv |-> [o.sv EXCEPT !.disc = TRUE, !.why = IF o.sv.disc THEN o.sv.why ELSE "parse", !.badr = j],
           ko |-> o.ko, kept |-> o.kept, q |-> pool.q] :
            o \in Reply(y, net[c].out, Closed(c), Units(j, 1, FALSE), wr.ka, FALSE, wr.rep)}

TryRead(c) ==
    LET y == s[c] IN
    IF (y.rbusy /\ Mut # "busy") \/ (FixCloseStop /\ y.closing)
    THEN {[sv |-> y, ko |-> net[c].out, kept |-> FALSE, q |-> pool.q]}
    ELSE LET p == Parse(IF y.req.st = "null" THEN [st |-> "init", r |-> 0] ELSE y.req, y.rbuf)
             y1 == [y EXCEPT !.req = p.rq, !.rbuf = p.rb, !.rdead = IF p.rq.st = "partial" THEN @ ELSE 0]
         IN IF p.bad # 0 THEN BadReply(c, y1, p.bad, p.code)
            ELSE IF p.rq.st = "complete" /\ (Len(y.sbuf) <= SendCap \/ Mut = "nosendcap")
            THEN Dispatch(c, [y1 EXCEPT !.rbusy = TRUE, !.req = NoReq], p.rq.r)
            ELSE {[sv |-> y1, ko |-> net[c].out, kept |-> FALSE, q |-> pool.q]}

Should(c) == s[c].disc \/ (TimeoutOn /\ (s[c].stale \/ (SlowOn /\ s[c].rdead = 2)) /\ ~s[c].rbusy)
             \/ (m.discAll /\ (~s[c].cbusy \/ Mut = "discbusy"))
Reason(c) ==
    IF s[c].disc THEN s[c].why
    ELSE IF TimeoutOn /\ (s[c].stale \/ (SlowOn /\ s[c].rdead = 2)) /\ ~s[c].rbusy THEN "timeout"
    ELSE "all"

-----------------------------------------------------------------------------

Init ==
    /\ s = [c \in C |-> Fresh("none")]
    /\ net = [c \in C |-> [in |-> <<>>, out |-> <<>>]]
    /\ cli = [c \in C |-> [st |-> "out", sent |-> 0, part |-> 0, last |-> NoUnit, ans |-> {}, gclose |-> FALSE]]
    /\ pool = [q |-> <<>>, int |-> FALSE, on |-> TRUE]
    /\ w = [x \in Wk |-> Idle]
    /\ io = [pc |-> "gen", snap |-> {}, ev |-> [c \in C |-> "none"], lpoll |-> FALSE,
             occ |-> [c \in C |-> FALSE], occL |-> FALSE, woke |-> FALSE, prog |-> FALSE, i |-> 1,
             base |-> Base0]
    /\ m = M0
    /\ err = {}

IOGen ==
    /\ io.pc = "gen"
    /\ io' = [io EXCEPT !.pc = "wait",
                        !.snap = {c \in C : s[c].conn = "open"},
                        !.ev = [c \in C |-> IF s[c].conn # "open" THEN "none"
                                            ELSE IF s[c].sready THEN "send"
                                            ELSE IF s[c].req.st # "null" \/ s[c].rbuf = <<>> \/ Mut = "recvalways" THEN "recv"
                                            ELSE "none"],
                        !.lpoll = (OpenCount < MaxConn \/ Mut = "nolimit") /\ ~(FixListenSpin /\ m.stopAcc),
                        !.base = [s |-> s, net |-> net, m |-> m]]
    /\ UNCHANGED <<s, net, cli, pool, w, m, err>>

HasRst(ki) == \E i \in 1..Len(ki) : ki[i].p = "rst"

IOWait ==
    /\ io.pc = "wait"
    /\ LET oc == [c \in C |-> c \in io.snap /\
                     ((io.ev[c] = "send" /\ (Len(net[c].out) < KCap \/ Closed(c)))
                      \/ (io.ev[c] = "recv" /\ net[c].in # <<>>)
                      \/ (io.ev[c] = "none" /\ Mut # "noerr" /\ HasRst(net[c].in)))]
           ol == io.lpoll /\ Backlog # {}
       IN io' = [io EXCEPT !.pc = "svc", !.occ = oc, !.occL = ol,
                           !.woke = ol \/ \E c \in C : oc[c], !.prog = FALSE, !.i = 1]
    /\ UNCHANGED <<s, net, cli, pool, w, m, err>>

IOSvc ==
    /\ io.pc = "svc"
    /\ IF m.intNet \/ io.i > NC
       THEN /\ io' = [io EXCEPT !.pc = "listen"]
            /\ UNCHANGED <<s, net, err>>
       ELSE IF io.i \notin io.snap
       THEN /\ io' = [io EXCEPT !.i = @ + 1]
            /\ UNCHANGED <<s, net, err>>
       ELSE IF ~io.occ[io.i]
       THEN /\ io' = [io EXCEPT !.pc = "read"]
            /\ UNCHANGED <<s, net, err>>
       ELSE IF io.ev[io.i] = "send"
       THEN \E o \in Drain(s[io.i], net[io.i].out, Closed(io.i)) :
               /\ s' = [s EXCEPT ![io.i] = o.sv]
               /\ net' = [net EXCEPT ![io.i].out = o.ko]
               /\ err' = err \cup Flag(o.kept, "close_kept")
               /\ io' = [io EXCEPT !.pc = "read", !.prog = @ \/ o.sv # s[io.i] \/ o.ko # net[io.i].out]
       ELSE \E o \in Recv(s[io.i], net[io.i].in) :
               /\ s' = [s EXCEPT ![io.i] = o.sv]
               /\ net' = [net EXCEPT ![io.i].in = o.ki]
               /\ io' = [io EXCEPT !.pc = "read", !.prog = @ \/ o.sv # s[io.i] \/ o.ki # net[io.i].in]
               /\ UNCHANGED err
    /\ UNCHANGED <<cli, pool, w, m>>

IORead ==
    /\ io.pc = "read"
    /\ \E o \in TryRead(io.i) :
          /\ s' = [s EXCEPT ![io.i] = o.sv]
          /\ net' = [net EXCEPT ![io.i].out = o.ko]
          /\ pool' = [pool EXCEPT !.q = o.q]
          /\ err' = err \cup Flag(o.kept, "close_kept")
          /\ io' = [io EXCEPT !.pc = "svc", !.i = @ + 1,
                              !.prog = @ \/ o.sv # s[io.i] \/ o.q # pool.q \/ o.ko # net[io.i].out]
    /\ UNCHANGED <<cli, w, m>>

IOListen ==
    /\ io.pc = "listen"
    /\ IF m.stopAcc \/ m.intNet \/ ~io.occL
       THEN /\ io' = [io EXCEPT !.pc = "disc"]
            /\ UNCHANGED s
       ELSE \E A \in SUBSET Backlog :
               /\ Cardinality(A) = IF Mut = "nolimit" THEN Cardinality(Backlog)
                                   ELSE Min(Cardinality(Backlog), MaxConn - OpenCount)
               /\ s' = [c \in C |-> IF c \in A THEN Fresh("open") ELSE s[c]]
               /\ io' = [io EXCEPT !.pc = "disc", !.prog = @ \/ A # {}]
    /\ UNCHANGED <<net, cli, pool, w, m, err>>

IODisc ==
    /\ io.pc = "disc"
    /\ LET D == {c \in C : s[c].conn = "open" /\ Should(c)} IN
       /\ s' = [c \in C |-> IF c \in D THEN [s[c] EXCEPT !.conn = "erased", !.gone = Reason(c)] ELSE s[c]]
       /\ err' = err \cup Flag(io.woke /\ ~io.prog /\ D = {} /\ ~m.intNet
                               /\ io.base = [s |-> s, net |-> net, m |-> m], "spin")
    /\ io' = [io EXCEPT !.pc = IF m.intNet THEN "exit" ELSE "gen", !.snap = {}, !.base = Base0]
    /\ UNCHANGED <<net, cli, pool, w, m>>

IOStep == IOGen \/ IOWait \/ IOSvc \/ IORead \/ IOListen \/ IODisc

-----------------------------------------------------------------------------

WTake(x) ==
    /\ w[x].pc = "wait" /\ pool.q # <<>>
    /\ x = 0 => m.pc = "help"
    /\ LET c == Head(pool.q).c
           j == Head(pool.q).r
           q == Script[c][j]
           thr == q.out = "throw"
           sil == q.out = "silent"
           an == q.cl \/ thr
           wr == CASE thr -> WriteReply(q.v, ReqConn(q), 500, ErrLen, <<Hdr("Connection", "close")>> \o NoStore)
                   [] sil -> WriteReply(q.v, ReqConn(q), 500, 0, NoStore)
                   [] q.out = "nocontent" -> WriteReply(q.v, ReqConn(q), 204, 0, <<>>)
                   [] q.out = "big" -> WriteReply(q.v, ReqConn(q), 200, BigLen, <<>>)
                   [] OTHER -> WriteReply(q.v, ReqConn(q), 200, OkLen(q), <<>>)
           kv == IF thr /\ FixThrowClose THEN FALSE ELSE wr.ka
           u == IF thr \/ sil THEN Units(j, 1, an) ELSE Units(j, q.sz, an)
       IN /\ pool' = [pool EXCEPT !.q = Tail(@)]
          /\ err' = err \cup Flag(s[c].closing, "exec_after_close")
          /\ w' = [w EXCEPT ![x] = IF (sil /\ ~FixSilent) \/ ~Referenced(c) THEN Idle
                                   ELSE [pc |-> IF FixKaLock THEN "append" ELSE "ka",
                                         c |-> c, r |-> j, u |-> u, kv |-> kv, an |-> an, h |-> wr.rep]]
    /\ UNCHANGED <<s, net, cli, io, m>>

WKa(x) ==
    /\ w[x].pc = "ka"
    /\ s' = [s EXCEPT ![w[x].c].ka = w[x].kv]
    /\ w' = [w EXCEPT ![x].pc = "append"]
    /\ UNCHANGED <<net, cli, pool, io, m, err>>

WAppend(x) ==
    /\ w[x].pc = "append"
    /\ LET c == w[x].c
           was == s[c].sbuf = <<>>
       IN /\ s' = [s EXCEPT ![c].sbuf = @ \o w[x].u,
                            ![c].ka = IF FixKaLock THEN w[x].kv ELSE @,
                            ![c].closing = @ \/ w[x].an,
                            ![c].hist = Append(@, w[x].h),
                            ![c].sready = IF ~was /\ ~OldSendReady THEN TRUE ELSE @]
          /\ w' = [w EXCEPT ![x].pc = IF ~was /\ OldSendReady THEN "setready"
                                      ELSE IF was THEN "osend" ELSE "clear"]
    /\ UNCHANGED <<net, cli, pool, io, m, err>>

WSetReady(x) ==
    /\ w[x].pc = "setready"
    /\ s' = [s EXCEPT ![w[x].c].sready = TRUE]
    /\ w' = [w EXCEPT ![x].pc = "clear"]
    /\ UNCHANGED <<net, cli, pool, io, m, err>>

WOSend(x) ==
    /\ w[x].pc = "osend"
    /\ \E o \in Drain(s[w[x].c], net[w[x].c].out, Closed(w[x].c)) :
          /\ s' = [s EXCEPT ![w[x].c] = o.sv]
          /\ net' = [net EXCEPT ![w[x].c].out = o.ko]
          /\ err' = err \cup Flag(o.kept, "close_kept")
    /\ w' = [w EXCEPT ![x].pc = "clear"]
    /\ UNCHANGED <<cli, pool, io, m>>

WClear(x) ==
    /\ w[x].pc = "clear"
    /\ s' = [s EXCEPT ![w[x].c].rbusy = FALSE]
    /\ w' = [w EXCEPT ![x].pc = "ret"]
    /\ UNCHANGED <<net, cli, pool, io, m, err>>

WRet(x) ==
    /\ w[x].pc = "ret"
    /\ w' = [w EXCEPT ![x] = Idle]
    /\ UNCHANGED <<s, net, cli, pool, io, m, err>>

WExit(x) ==
    /\ x # 0 /\ w[x].pc = "wait" /\ pool.int /\ pool.q = <<>>
    /\ w' = [w EXCEPT ![x].pc = "exited"]
    /\ UNCHANGED <<s, net, cli, pool, io, m, err>>

WStep(x) == WTake(x) \/ WKa(x) \/ WAppend(x) \/ WSetReady(x) \/ WOSend(x) \/ WClear(x) \/ WRet(x) \/ WExit(x)

-----------------------------------------------------------------------------

MStart ==
    /\ m.pc = "run" /\ ShutdownOn
    /\ m' = [m EXCEPT !.pc = "int", !.disp = "reject"]
    /\ UNCHANGED <<s, net, cli, pool, w, io, err>>

MInt ==
    /\ m.pc = "int"
    /\ pool' = [pool EXCEPT !.int = TRUE]
    /\ m' = [m EXCEPT !.pc = "stop"]
    /\ UNCHANGED <<s, net, cli, w, io, err>>

MStop ==
    /\ m.pc = "stop"
    /\ pool' = [pool EXCEPT !.int = TRUE, !.on = FALSE]
    /\ m' = [m EXCEPT !.pc = "help"]
    /\ UNCHANGED <<s, net, cli, w, io, err>>

MHelp ==
    /\ m.pc = "help" /\ pool.q = <<>> /\ w[0].pc = "wait"
    /\ m' = [m EXCEPT !.pc = "join"]
    /\ UNCHANGED <<s, net, cli, pool, w, io, err>>

MJoin ==
    /\ m.pc = "join" /\ \A x \in 1..NW : w[x].pc = "exited"
    /\ err' = err \cup Flag(pool.q # <<>>, "pool_stop_nonempty")
    /\ pool' = [pool EXCEPT !.int = FALSE]
    /\ m' = [m EXCEPT !.pc = "stopacc"]
    /\ UNCHANGED <<s, net, cli, w, io>>

MStopAcc ==
    /\ m.pc = "stopacc"
    /\ m' = [m EXCEPT !.pc = "discall", !.stopAcc = TRUE]
    /\ UNCHANGED <<s, net, cli, pool, w, io, err>>

MDiscAll ==
    /\ m.pc = "discall"
    /\ m' = [m EXCEPT !.pc = "waitconns", !.discAll = TRUE]
    /\ UNCHANGED <<s, net, cli, pool, w, io, err>>

MWait ==
    /\ m.pc = "waitconns" /\ (OpenCount = 0 \/ DeadlineOn)
    /\ m' = [m EXCEPT !.pc = "intnet"]
    /\ UNCHANGED <<s, net, cli, pool, w, io, err>>

MIntNet ==
    /\ m.pc = "intnet"
    /\ m' = [m EXCEPT !.pc = "joinio", !.intNet = TRUE]
    /\ UNCHANGED <<s, net, cli, pool, w, io, err>>

MJoinIO ==
    /\ m.pc = "joinio" /\ io.pc = "exit"
    /\ m' = [m EXCEPT !.pc = "clear"]
    /\ UNCHANGED <<s, net, cli, pool, w, io, err>>

MClear ==
    /\ m.pc = "clear"
    /\ s' = [c \in C |-> IF s[c].conn = "open" /\ Mut # "noclear" THEN [s[c] EXCEPT !.conn = "erased", !.gone = "forced"] ELSE s[c]]
    /\ m' = [m EXCEPT !.pc = "stoplisten"]
    /\ UNCHANGED <<net, cli, pool, w, io, err>>

MStopListen ==
    /\ m.pc = "stoplisten"
    /\ s' = [c \in C |-> IF s[c].conn = "backlog" THEN [s[c] EXCEPT !.conn = "refused"] ELSE s[c]]
    /\ m' = [m EXCEPT !.pc = "done"]
    /\ UNCHANGED <<net, cli, pool, w, io, err>>

MStep == MStart \/ MInt \/ MStop \/ MHelp \/ MJoin \/ MStopAcc \/ MDiscAll \/ MWait \/ MIntNet
         \/ MJoinIO \/ MClear \/ MStopListen

-----------------------------------------------------------------------------

CConnect(c) ==
    /\ cli[c].st = "out"
    /\ cli' = [cli EXCEPT ![c].st = "on"]
    /\ s' = [s EXCEPT ![c].conn = IF m.pc = "done" THEN "refused" ELSE "backlog"]
    /\ UNCHANGED <<net, pool, w, io, m, err>>

CSend(c) ==
    /\ cli[c].st = "on" /\ cli[c].part = 0 /\ s[c].conn # "refused"
    /\ cli[c].sent < Len(Script[c])
    /\ Pipe[c] \/ Fin(c) = cli[c].sent
    /\ ~cli[c].gclose /\ ~ServerEOF(c)
    /\ LET j == cli[c].sent + 1
           bad == Script[c][j].out = "bad"
           big == Script[c][j].out = "toolarge"
           fg == Script[c][j].out \in {"frag", "cfrag"}
       IN \E pt \in IF bad THEN {"bad"} ELSE IF big THEN {"toolarge"} ELSE IF fg THEN {Script[c][j].out}
                    ELSE IF SlowOn THEN {"head"} ELSE IF SplitOn THEN {"full", "head"} ELSE {"full"} :
             /\ net' = [net EXCEPT ![c].in = Append(@, [r |-> j, p |-> pt])]
             /\ cli' = [cli EXCEPT ![c].sent = IF pt \in {"head", "frag", "cfrag"} THEN @ ELSE j,
                                   ![c].part = IF pt = "head" THEN (IF SlowOn THEN 1 ELSE 2)
                                               ELSE IF pt \in {"frag", "cfrag"} THEN 2 ELSE 0]
    /\ UNCHANGED <<s, pool, w, io, m, err>>

CMid(c) ==
    /\ SlowOn /\ cli[c].part = 1
    /\ net' = [net EXCEPT ![c].in = Append(@, [r |-> cli[c].sent + 1, p |-> "mid"])]
    /\ cli' = [cli EXCEPT ![c].part = 2]
    /\ UNCHANGED <<s, pool, w, io, m, err>>

CTail(c) ==
    /\ cli[c].part = 2
    /\ net' = [net EXCEPT ![c].in = Append(@, [r |-> cli[c].sent + 1, p |-> "tail"])]
    /\ cli' = [cli EXCEPT ![c].part = 0, ![c].sent = @ + 1]
    /\ UNCHANGED <<s, pool, w, io, m, err>>

InOrder(p, u) == (u.r = p.r /\ u.i = p.i + 1) \/ (p.i = p.n /\ u.i = 1 /\ u.r > p.r)

CRead(c) ==
    /\ cli[c].st = "on" /\ net[c].out # <<>>
    /\ LET u == Head(net[c].out) IN
       /\ cli' = [cli EXCEPT ![c].last = u,
                             ![c].ans = IF u.i = u.n THEN @ \cup {u.r} ELSE @,
                             ![c].gclose = @ \/ (u.cl /\ u.i = u.n)]
       /\ err' = err \cup Flag(cli[c].gclose, "sent_after_close") \cup Flag(~InOrder(cli[c].last, u), "bad_order")
    /\ net' = [net EXCEPT ![c].out = Tail(@)]
    /\ UNCHANGED <<s, pool, w, io, m>>

CClose(c) ==
    /\ cli[c].st = "on" /\ cli[c].part = 0
    /\ \/ AbortOn
       \/ cli[c].sent = Len(Script[c]) /\ Fin(c) = cli[c].sent
       \/ cli[c].gclose
       \/ ServerEOF(c)
    /\ cli' = [cli EXCEPT ![c].st = "closed"]
    /\ net' = [net EXCEPT ![c].in = Append(@, [r |-> 0, p |-> IF ResetOn THEN "rst" ELSE "eof"])]
    /\ UNCHANGED <<s, pool, w, io, m, err>>

Stale(c) ==
    /\ ~SlowOn /\ TimeoutOn /\ s[c].conn = "open" /\ ~s[c].stale
    /\ s' = [s EXCEPT ![c].stale = TRUE]
    /\ UNCHANGED <<net, cli, pool, w, io, m, err>>

ReqTick(c) ==
    /\ SlowOn /\ TimeoutOn /\ s[c].conn = "open" /\ s[c].req.st = "partial" /\ s[c].rdead < 2
    /\ s' = [s EXCEPT ![c].rdead = @ + 1]
    /\ UNCHANGED <<net, cli, pool, w, io, m, err>>

Destroy(c) ==
    /\ s[c].conn = "erased" /\ ~Referenced(c)
    /\ s' = [s EXCEPT ![c].conn = "dead"]
    /\ err' = err \cup Flag(s[c].gone \in {"done", "all"} /\ s[c].sbuf # <<>>, "truncated")
                  \cup Flag(s[c].gone = "parse" /\ \E i \in 1..Len(s[c].sbuf) : s[c].sbuf[i].r # s[c].badr,
                            "prior_truncated")
    /\ UNCHANGED <<net, cli, pool, w, io, m>>

CStep(c) == CConnect(c) \/ CSend(c) \/ CMid(c) \/ CTail(c) \/ CRead(c) \/ CClose(c) \/ Stale(c) \/ ReqTick(c) \/ Destroy(c)

-----------------------------------------------------------------------------

Next ==
    \/ IOStep
    \/ \E x \in Wk : WStep(x)
    \/ MStep
    \/ \E c \in C : CStep(c)
    \/ (m.pc = "done" /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars

Fair ==
    /\ WF_vars(IOStep)
    /\ \A x \in Wk : WF_vars(WStep(x))
    /\ WF_vars(MStep)
    /\ \A c \in C : WF_vars(Stale(c)) /\ WF_vars(ReqTick(c)) /\ WF_vars(Destroy(c))

LSpec == Spec /\ Fair

NoErrors == err = {}
NoExecAfterClose == "exec_after_close" \notin err
NoSentAfterClose == "sent_after_close" \notin err
NoCloseKept == "close_kept" \notin err
NoTruncated == "truncated" \notin err
NoPriorTruncated == "prior_truncated" \notin err
NoSpin == "spin" \notin err
InOrderInv == "bad_order" \notin err /\ "pool_stop_nonempty" \notin err
ReadyImpliesData == \A c \in C : s[c].sready => s[c].sbuf # <<>>
OneInFlight ==
    \A c \in C : Cardinality({x \in Wk : w[x].pc \in Hold /\ w[x].c = c})
                 + Len(SelectSeq(pool.q, LAMBDA t : t.c = c)) <= 1
CleanStop ==
    m.pc = "done" => /\ io.pc = "exit"
                     /\ pool.q = <<>>
                     /\ \A c \in C : s[c].conn # "open"
                     /\ \A x \in 1..NW : w[x].pc = "exited"

Alive ==
    /\ \A x \in Wk : w[x].pc \in Ref => s[w[x].c].conn # "dead"
    /\ \A c \in io.snap : s[c].conn # "dead"

Reach_Answered == \E c \in C : Fin(c) < Len(Script[c])
Reach_Done == ~(m.pc = "done" /\ \A c \in C : Fin(c) = Len(Script[c]))
Reach_Held == ~\E c \in C : s[c].req.st = "complete"
Reach_Partial == ~\E c \in C : s[c].req.st = "partial"
Reach_OSend == ~\E x \in Wk : w[x].pc = "osend"
Reach_IODrain == ~\E c \in C : s[c].sready
Reach_Helper == w[0].pc \notin Hold
Reach_RetLife == ~\E x \in Wk : w[x].pc = "ret" /\ s[w[x].c].conn = "erased"
Reach_RetLock == ~\E x, y \in Wk : w[x].pc = "ret" /\ w[y].pc \in Hold /\ w[x].c = w[y].c /\ s[w[x].c].conn = "erased"
Reach_Forced == ~\E c \in C : s[c].gone = "forced"
Reach_All == ~\E c \in C : s[c].gone = "all"
Reach_Timeout == ~\E c \in C : s[c].gone = "timeout"
Reach_Dropped == ~\E c \in C : s[c].conn \in {"erased", "dead"} /\ \E i \in 1..Len(pool.q) : pool.q[i].c = c

ConnLimit == OpenCount <= MaxConn
RecvThrottled == [][\A c \in C : (s[c].conn = "open" /\ s[c].rbusy /\ s[c].rbuf # <<>>) => Len(s'[c].rbuf) <= Len(s[c].rbuf)]_vars
Sizes == UNION {{Script[c][j].sz : j \in 1..Len(Script[c])} : c \in C}
MaxSz == IF Sizes = {} THEN 0 ELSE CHOOSE x \in Sizes : \A y \in Sizes : y <= x
SendBound == \A c \in C : Len(s[c].sbuf) <= SendCap + MaxSz
MaxR == CHOOSE x \in {Len(Script[c]) : c \in C} : \A c \in C : Len(Script[c]) <= x
Pkts == [r : 0..MaxR, p : {"full", "head", "mid", "tail", "frag", "cfrag", "bad", "toolarge", "eof", "rst"}]
UnitRecs == [r : 0..MaxR, i : 0..MaxSz, n : 0..MaxSz, cl : BOOLEAN]
Why == {"", "done", "senderr", "eof", "recverr", "parse"}
HRecs == [k : {"Cache-Control", "Connection", "Date", "Content-Length", "Content-Type"},
          v : {"", "no-store", "keep-alive", "close", DateStr, DefaultType},
          n : {-1, 0, ErrLen, QFullLen, 100, BigLen}]
RRecs == [ver : {0, 1, 9}, st : {0, 200, 204, 400, 413, 500, 503}, rs : {"", "OK", "No Content", "Bad Request",
          "Content too large", "Internal Server Error", "Service Unavailable"}, hs : Seq(HRecs),
          bl : {0, ErrLen, QFullLen, 100, BigLen}]
SRecs == [conn : {"none", "open", "backlog", "erased", "dead", "refused"}, rbuf : Seq(Pkts),
          req : [st : {"null", "init", "partial", "complete", "error"}, r : 0..MaxR],
          rbusy : BOOLEAN, cbusy : BOOLEAN, sready : BOOLEAN, sbuf : Seq(UnitRecs), ka : BOOLEAN, disc : BOOLEAN,
          why : Why, stale : BOOLEAN, rdead : 0..2, closing : BOOLEAN, gone : Why \cup {"timeout", "all", "forced"},
          badr : 0..MaxR, hist : Seq(RRecs)]
NetRecs == [in : Seq(Pkts), out : Seq(UnitRecs)]
MRecs == [pc : {"run", "int", "stop", "help", "join", "stopacc", "discall", "waitconns", "intnet", "joinio", "clear",
                "stoplisten", "done"},
          disp : {"dispatch", "reject"}, stopAcc : BOOLEAN, discAll : BOOLEAN, intNet : BOOLEAN]
SOK(y, c) == Len(y.rbuf) <= 3 * Len(Script[c]) /\ Len(y.sbuf) <= MaxR * MaxSz /\ Len(y.hist) <= Len(Script[c])
             /\ \A i \in 1..Len(y.hist) : Len(y.hist[i].hs) <= 6
NetOK(n, c) == Len(n.in) <= 3 * Len(Script[c]) + 1 /\ Len(n.out) <= KCap
TypeOK ==
    /\ s \in [C -> SRecs]
    /\ net \in [C -> NetRecs]
    /\ cli \in [C -> [st : {"out", "on", "closed"}, sent : 0..MaxR, part : 0..2, last : UnitRecs,
                      ans : SUBSET (1..MaxR), gclose : BOOLEAN]]
    /\ pool \in [q : Seq([c : C, r : 1..MaxR]), int : BOOLEAN, on : BOOLEAN]
    /\ w \in [Wk -> [pc : Ref \cup {"wait", "exited"}, c : C, r : 0..MaxR, u : Seq(UnitRecs), kv : BOOLEAN,
                     an : BOOLEAN, h : RRecs]]
    /\ io \in [pc : {"gen", "wait", "svc", "read", "listen", "disc", "exit"}, snap : SUBSET C,
               ev : [C -> {"none", "send", "recv"}], lpoll : BOOLEAN, occ : [C -> BOOLEAN], occL : BOOLEAN,
               woke : BOOLEAN, prog : BOOLEAN, i : 1..(NC + 1),
               base : [s : [C -> SRecs], net : [C -> NetRecs], m : MRecs]]
    /\ m \in MRecs
    /\ err \subseteq {"close_kept", "exec_after_close", "sent_after_close", "bad_order", "pool_stop_nonempty",
                      "spin", "truncated", "prior_truncated"}
    /\ Len(pool.q) <= QDepth
    /\ \A x \in Wk : Len(w[x].u) <= MaxSz
    /\ \A c \in C : /\ SOK(s[c], c) /\ NetOK(net[c], c)
                    /\ SOK(io.base.s[c], c) /\ NetOK(io.base.net[c], c)
LiveRef(c) == s[c].conn = "open" \/ c \in io.snap \/ \E x \in Wk : w[x].pc \in Ref /\ w[x].c = c
WeakRefDrop == [][\A x \in Wk : (w[x].pc = "wait" /\ w'[x].pc \in Hold) => LiveRef(w'[x].c)]_vars
ShutdownCompletes == <>(m.pc = "done")
Settles ==
    \A c \in C : \A j \in 1..Len(Script[c]) :
        (cli[c].sent >= j) ~> (j \in cli[c].ans \/ s[c].conn \in {"dead", "refused"} \/ cli[c].st = "closed")

DeadlineScoped ==
    \A c \in C :
        /\ (s[c].conn = "open" /\ (s[c].req.st # "partial" \/ s[c].rbusy)) => s[c].rdead = 0
        /\ s[c].gone = "timeout" => ~s[c].rbusy

NoZombieResources ==
    /\ \A c \in C : s[c].conn = "dead" =>
           (/\ c \notin io.snap
            /\ ~\E x \in Wk : w[x].pc \in Ref /\ w[x].c = c)
    /\ m.pc = "done" =>
           (/\ pool.q = <<>>
            /\ w[0].pc = "wait"
            /\ \A c \in C : s[c].conn \notin {"open", "backlog"})

HasHdr(hs, k) == \E i \in 1..Len(hs) : hs[i].k = k
HasHdrVal(hs, k, v) == \E i \in 1..Len(hs) : hs[i].k = k /\ hs[i].v = v
HasCL(hs, n) == \E i \in 1..Len(hs) : hs[i].k = "Content-Length" /\ hs[i].n = n

NoFramingLeakAfterError ==
    \A c \in C : \A i \in 1..Len(s[c].hist) :
        LET h == s[c].hist[i] IN
        /\ (h.st \in {400, 413} => i = Len(s[c].hist))
        /\ (h.st \in {400, 413, 503} => HasHdrVal(h.hs, "Cache-Control", "no-store"))
        /\ (h.ver >= 1 /\ h.st # 204 /\ (h.st < 100 \/ h.st >= 200) => HasCL(h.hs, h.bl))
        /\ (h.st = 204 => h.bl = 0 /\ ~HasHdr(h.hs, "Content-Length"))
        /\ (HasHdrVal(h.hs, "Connection", "close") => i = Len(s[c].hist))

SlowClientReaped ==
    \A c \in C : (s[c].conn = "open" /\ s[c].req.st = "partial" /\ ~s[c].rbusy)
                 ~> (s[c].req.st # "partial" \/ s[c].conn \in {"erased", "dead"})

=============================================================================
