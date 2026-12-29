---------------------------- MODULE Serve ----------------------------
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS P, Dl, NB, Mp, Inb, Lim, Bloom, Filt, Idx,
          Blk, Dep, Old, Allow, Have, Mem,
          Kinds, Msgs, Loc, GD, CfB, Nc, Nf, NfSz, NfCap,
          T, C, BU, Lazy, SB, M, NBg, BgU, MaxTk, FreshTk,
          Sz, Cap, LimD, CmpctD, TxnD, PruneD, RdCfc, TrackRep, Mut

VARIABLES qt, st, rt, conn, ga, nga, gq, q, df, sm, bf, up, cy, tk, mu, bg, sv, rdp, hb, eb, ho, tb, srv, rpb, cfcCached, ev, tg

vars == <<qt, st, rt, conn, ga, nga, gq, q, df, sm, bf, up, cy, tk, mu, bg, sv, rdp, hb, eb, ho, tb, srv, rpb, cfcCached, ev, tg>>

Req == Kinds \X Blk
BlockResp == {"nw", "w", "mk", "cmp"}
DataResp == BlockResp \cup {"tx"}
ReplyResp == DataResp \cup {"notfound"}
NoEv == [p |-> "none", m |-> "none", k |-> "none", b |-> "none", r |-> "none", sz |-> 0, rd |-> 0, n |-> 0, th |-> FALSE, tf |-> FALSE]

Room(e) == (IF e = -1 THEN C ELSE IF e > C THEN 0 ELSE C - e) * BU
TgH(u, e) == T > 0 /\ (Room(e) >= T \/ u >= T - Room(e))
TgF(u) == T > 0 /\ u >= T
ReachedH == TgH(up, cy)
ReachedF == TgF(up)
TgNext == tg' = [h |-> TgH(up', cy'), f |-> TgF(up')]
Fresh == tk < FreshTk
Paused(p) == Lazy /\ q[p] > SB /\ Mut # "nopause"

CUp(x) == IF cy = -1 \/ cy > C THEN x ELSE up + x
CEl == IF cy = -1 \/ cy > C THEN 0 ELSE cy

Emit(p, x) ==
    IF Lazy
    THEN q' = [q EXCEPT ![p] = q[p] + x] /\ qt' = qt + x /\ up' = up /\ cy' = cy
    ELSE q' = q /\ qt' = qt /\ up' = CUp(x) /\ cy' = CEl

Acct(p, x, r) ==
    /\ sv' = [sv EXCEPT ![p] = sv[p] + x]
    /\ rdp' = [rdp EXCEPT ![p] = rdp[p] + r]
    /\ tb' = tb + x
    /\ st' = st + x
    /\ rt' = rt + r

Drop(p) ==
    /\ conn' = [conn EXCEPT ![p] = FALSE]
    /\ gq' = [gq EXCEPT ![p] = <<>>]
    /\ q' = [q EXCEPT ![p] = 0]
    /\ qt' = qt - q[p]
    /\ df' = [df EXCEPT ![p] = 0]
    /\ srv' = IF TrackRep THEN [srv EXCEPT ![p] = {}] ELSE srv

ItemAt(p, k, b, sp, th) ==
    IF Mut = "repdedup" /\ <<k, b>> \in sp THEN "none"
    ELSE IF k = "ktx" THEN "tx"
    ELSE IF k = "utx" THEN "notfound"
    ELSE IF k = "ublk" THEN "none"
    ELSE IF k = "fblk" /\ ~Bloom THEN "disc"
    ELSE IF ~Allow[b] /\ Mut # "allowstale" THEN "none"
    ELSE IF th /\ (Old[b] \/ k = "fblk") /\ (p \notin Dl \cup NB \/ Mut = "nodl") /\ Mut # "notarget" THEN "disc"
    ELSE IF Lim /\ p \notin NB /\ IF Mut = "limoff1" THEN Dep[b] > LimD + 1 ELSE Dep[b] > LimD THEN "disc"
    ELSE IF ~Have[b] THEN "none"
    ELSE IF k = "blk" THEN "nw"
    ELSE IF k = "wblk" THEN "w"
    ELSE IF k = "fblk" THEN IF bf[p] THEN "mk" ELSE "read"
    ELSE IF Mut = "cmpctdeep" \/ (Fresh /\ Dep[b] <= CmpctD) THEN "cmp" ELSE "w"

ItemRd(r, b) == IF r \in BlockResp \cup {"read"} /\ ~Mem[b] THEN 1 ELSE 0
ItemSz(r) ==
    IF r \in BlockResp THEN Sz[r]
    ELSE IF r = "tx" THEN Sz.tx
    ELSE IF r = "notfound" THEN Sz.inv
    ELSE 0

IsTxKind(k) == k \in {"ktx", "utx"}

RECURSIVE TxRun(_, _, _, _, _, _, _, _, _)
TxRun(p, s, q0, srv0, txCnt, txSz, nfCnt, repSz, firstTx) ==
    IF s = <<>> \/ ~IsTxKind(Head(s)[1]) \/ (Lazy /\ q0 > SB /\ Mut # "nopause")
    THEN [rem |-> s, q |-> q0, srv |-> srv0, txCnt |-> txCnt, txSz |-> txSz, nfCnt |-> nfCnt, repSz |-> repSz, firstTx |-> firstTx]
    ELSE LET it == Head(s)
             k == it[1]
             dedup == Mut = "repdedup" /\ it \in srv0
             ft == IF firstTx = <<"none", "none">> THEN it ELSE firstTx
         IN IF dedup
            THEN TxRun(p, Tail(s), q0, srv0, txCnt, txSz, nfCnt, repSz, ft)
            ELSE IF k = "ktx"
                 THEN TxRun(p, Tail(s), IF Lazy THEN q0 + Sz.tx ELSE q0,
                            IF TrackRep THEN srv0 \cup {it} ELSE srv0,
                            txCnt + 1, txSz + Sz.tx, nfCnt,
                            IF TrackRep /\ it \in srv0 THEN repSz + Sz.tx ELSE repSz, ft)
                 ELSE TxRun(p, Tail(s), q0, srv0, txCnt, txSz, nfCnt + 1, repSz, ft)

DoBatch(p, m, s) ==
    LET tr == TxRun(p, s, q[p], srv[p], 0, 0, 0, 0, <<"none", "none">>)
        u1 == IF ~Lazy /\ tr.txCnt > 0 THEN CUp(tr.txSz) ELSE up
        c1 == IF ~Lazy /\ tr.txCnt > 0 THEN CEl ELSE cy
        th1 == TgH(u1, c1)
        tf1 == TgF(u1)
        canBlk == tr.rem # <<>> /\ ~(Lazy /\ tr.q > SB /\ Mut # "nopause")
        nfSz == tr.nfCnt * Sz.inv
    IN IF canBlk
       THEN LET bi == Head(tr.rem)
                bk == bi[1]
                bb == bi[2]
                rest == Tail(tr.rem)
                br == ItemAt(p, bk, bb, tr.srv, th1)
                bx == ItemSz(br)
                bd == ItemRd(br, bb)
                bRep == TrackRep /\ br \in DataResp /\ bi \in tr.srv
                totX == tr.txSz + bx + nfSz
                totRep == tr.repSz + (IF bRep THEN bx ELSE 0)
                hasReply == tr.txCnt > 0 \/ tr.nfCnt > 0 \/ br \in ReplyResp
            IN /\ IF br = "disc"
                  THEN /\ Drop(p)
                       /\ up' = u1 /\ cy' = c1
                       /\ rpb' = IF tr.repSz > 0 THEN [rpb EXCEPT ![p] = rpb[p] + tr.repSz] ELSE rpb
                       /\ Acct(p, tr.txSz + nfSz, bd)
                       /\ hb' = hb
                       /\ eb' = IF (tr.txCnt > 0 \/ tr.nfCnt > 0) /\ th1 THEN eb + tr.txSz + nfSz ELSE eb
                       /\ ho' = ho
                       /\ ev' = [p |-> p, m |-> m, k |-> bk, b |-> bb, r |-> "disc", sz |-> tr.txSz + nfSz, rd |-> bd, n |-> 1, th |-> th1, tf |-> tf1]
                  ELSE /\ conn' = conn /\ df' = df
                       /\ gq' = [gq EXCEPT ![p] = rest]
                       /\ IF hasReply THEN Emit(p, totX) ELSE UNCHANGED <<q, qt, up, cy>>
                       /\ srv' = IF TrackRep /\ br \in DataResp THEN [srv EXCEPT ![p] = tr.srv \cup {bi}] ELSE [srv EXCEPT ![p] = tr.srv]
                       /\ rpb' = IF totRep > 0 THEN [rpb EXCEPT ![p] = rpb[p] + totRep] ELSE rpb
                       /\ Acct(p, totX, bd)
                       /\ hb' = IF br \in BlockResp /\ Old[bb] THEN hb + bx ELSE hb
                       /\ eb' = IF hasReply /\ th1 THEN eb + totX ELSE eb
                       /\ ho' = IF br \in BlockResp /\ Old[bb] /\ T > 0 /\ up + qt + tr.txSz >= T - Room(cy) THEN ho + bx ELSE ho
                       /\ ev' = [p |-> p, m |-> m, k |-> bk, b |-> bb, r |-> br, sz |-> totX, rd |-> bd, n |-> 1, th |-> th1, tf |-> tf1]
       ELSE LET totX == tr.txSz + nfSz
                r == IF tr.txCnt > 0 THEN "tx" ELSE IF tr.nfCnt > 0 THEN "notfound" ELSE "none"
                cnt == IF tr.txCnt > 0 THEN tr.txCnt ELSE IF tr.nfCnt > 0 THEN tr.nfCnt ELSE 1
                hasReply == tr.txCnt > 0 \/ tr.nfCnt > 0
            IN /\ conn' = conn /\ df' = df
               /\ gq' = [gq EXCEPT ![p] = tr.rem]
               /\ IF hasReply THEN Emit(p, totX) ELSE UNCHANGED <<q, qt, up, cy>>
               /\ srv' = [srv EXCEPT ![p] = tr.srv]
               /\ rpb' = IF tr.repSz > 0 THEN [rpb EXCEPT ![p] = rpb[p] + tr.repSz] ELSE rpb
               /\ Acct(p, totX, 0)
               /\ hb' = hb
               /\ eb' = IF hasReply /\ ReachedH THEN eb + totX ELSE eb
               /\ ho' = ho
               /\ ev' = [p |-> p, m |-> m, k |-> tr.firstTx[1], b |-> tr.firstTx[2], r |-> r, sz |-> totX, rd |-> 0, n |-> cnt, th |-> ReachedH, tf |-> ReachedF]

Init ==
    /\ qt = 0 /\ st = 0 /\ rt = 0
    /\ conn = [p \in P |-> TRUE]
    /\ ga = [p \in P |-> FALSE]
    /\ nga = [p \in P |-> 0]
    /\ gq = [p \in P |-> <<>>]
    /\ q = [p \in P |-> 0]
    /\ df = [p \in P |-> 0]
    /\ sm = [p \in P |-> FALSE]
    /\ bf = [p \in P |-> FALSE]
    /\ up = 0
    /\ cy = -1
    /\ tk = 0
    /\ mu = [p \in P |-> 0]
    /\ bg = 0
    /\ sv = [p \in P |-> 0]
    /\ rdp = [p \in P |-> 0]
    /\ hb = 0
    /\ eb = 0
    /\ ho = 0
    /\ tb = 0
    /\ srv = [p \in P |-> {}]
    /\ rpb = [p \in P |-> 0]
    /\ cfcCached = [b \in Blk |-> FALSE]
    /\ ev = NoEv
    /\ tg = [h |-> ReachedH, f |-> ReachedF]

CanRecv(p) == conn[p] /\ gq[p] = <<>> /\ ~Paused(p) /\ mu[p] < M

Use(p) == mu' = [mu EXCEPT ![p] = mu[p] + 1]

GetData(p, s) ==
    /\ "getdata" \in Msgs /\ CanRecv(p) /\ Use(p)
    /\ DoBatch(p, "getdata", s)
    /\ UNCHANGED <<ga, nga, sm, bf, tk, bg, cfcCached>>

Proc(p) ==
    /\ Mut # "stall_proc"
    /\ conn[p] /\ gq[p] # <<>> /\ ~Paused(p)
    /\ DoBatch(p, "proc", gq[p])
    /\ UNCHANGED <<ga, nga, sm, bf, tk, bg, mu, cfcCached>>

Plain(p, m, k, b, n, x, d, r) ==
    /\ Emit(p, x) /\ Acct(p, x, d)
    /\ eb' = IF ReachedH THEN eb + x ELSE eb
    /\ ev' = [p |-> p, m |-> m, k |-> k, b |-> b, r |-> r, sz |-> x, rd |-> d, n |-> n, th |-> ReachedH, tf |-> ReachedF]

Quiet(p, m, k, b, r) ==
    /\ ev' = [NoEv EXCEPT !.p = p, !.m = m, !.k = k, !.b = b, !.r = r, !.th = ReachedH, !.tf = ReachedF]
    /\ UNCHANGED <<q, qt, st, rt, up, cy, sv, rdp, tb, eb>>

Disc(p, m, k, b) ==
    /\ Drop(p) /\ UNCHANGED <<st, rt, up, cy, sv, rdp, tb, eb>>
    /\ ev' = [NoEv EXCEPT !.p = p, !.m = m, !.k = k, !.b = b, !.r = "disc", !.th = ReachedH, !.tf = ReachedF]

GetHeaders(p, d) ==
    LET n == IF Mut = "hdrcap" THEN d ELSE IF d < Cap.hdr THEN d ELSE Cap.hdr
    IN /\ "getheaders" \in Msgs /\ CanRecv(p) /\ Use(p)
       /\ Plain(p, "getheaders", "none", "none", n, Sz.hdrb + n * Sz.hdr, 0, "headers")
       /\ UNCHANGED <<conn, gq, df, ga, nga, sm, bf, tk, bg, hb, ho, srv, rpb, cfcCached>>

GetBlocks(p, d) ==
    LET c == IF d < Cap.inv THEN d ELSE Cap.inv
        n == IF Lim /\ d > PruneD THEN 0 ELSE c
    IN /\ "getblocks" \in Msgs /\ CanRecv(p) /\ Use(p)
       /\ df' = [df EXCEPT ![p] = df[p] + n * Sz.inv]
       /\ ev' = [NoEv EXCEPT !.p = p, !.m = "getblocks", !.r = "inv", !.n = n, !.th = ReachedH, !.tf = ReachedF]
       /\ UNCHANGED <<q, qt, st, rt, up, cy, sv, rdp, tb, eb, conn, gq, ga, nga, sm, bf, tk, bg, hb, ho, srv, rpb, cfcCached>>

GetBlockTxn(p, b) ==
    /\ "getblocktxn" \in Msgs /\ CanRecv(p) /\ Use(p)
    /\ IF ~Have[b] THEN Quiet(p, "getblocktxn", "none", b, "none") /\ UNCHANGED <<conn, gq, df, srv>>
       ELSE IF Mut = "txntarget" /\ ReachedH
       THEN Disc(p, "getblocktxn", "none", b)
       ELSE IF Mut = "txndeep" \/ Dep[b] <= TxnD
       THEN Plain(p, "getblocktxn", "none", b, 1, Sz.txn, IF Mem[b] \/ Mut = "txncache" THEN 0 ELSE 1, "txn") /\ UNCHANGED <<conn, gq, df, srv>>
       ELSE /\ gq' = [gq EXCEPT ![p] = <<<<"wblk", b>>>>]
            /\ Quiet(p, "getblocktxn", "none", b, "queue")
            /\ UNCHANGED <<conn, df, srv>>
    /\ UNCHANGED <<ga, nga, sm, bf, tk, bg, hb, ho, rpb, cfcCached>>

CfN(t, nc) == IF nc = "one" \/ t = "cfc" THEN 1 ELSE Cap[t]

GetCf(p, t, b, nc) ==
    /\ "getcf" \in Msgs /\ CanRecv(p) /\ Use(p) /\ b \in CfB
    /\ IF ~Filt \/ ~Allow[b] \/ (t # "cfc" /\ nc \in {"neg", "over"} /\ ~(Mut = "cfcap" /\ nc = "over"))
          \/ (Mut = "cftarget" /\ ReachedH /\ Old[b])
       THEN Disc(p, t, nc, b) /\ UNCHANGED cfcCached
       ELSE IF ~Idx THEN Quiet(p, t, nc, b, "none") /\ UNCHANGED <<conn, gq, df, srv, cfcCached>>
       ELSE LET raw == IF Mut = "cfcap" /\ nc = "over" /\ t # "cfc" THEN Cap[t] + 1 ELSE CfN(t, nc)
                n == IF Mut = "cfpause" /\ t = "cf" /\ Lazy /\ q[p] + Sz.cf > SB THEN 1 ELSE raw
                rd == IF t = "cf" THEN n ELSE IF t = "cfc" THEN (IF cfcCached[b] THEN 0 ELSE RdCfc) ELSE 0
            IN /\ Plain(p, t, nc, b, n,
                        IF t = "cf" THEN n * Sz.cf ELSE IF t = "cfh" THEN Sz.cfhb + n * Sz.cfh ELSE Sz.cfc,
                        rd, t)
               /\ cfcCached' = IF t = "cfc" THEN [x \in Blk |-> cfcCached[x] \/ Dep[x] >= Dep[b]] ELSE cfcCached
               /\ UNCHANGED <<conn, gq, df, srv>>
    /\ UNCHANGED <<ga, nga, sm, bf, tk, bg, hb, ho, rpb>>

NotFound(p, nf) ==
    LET cnt == NfSz[nf]
    IN /\ "notfound" \in Msgs /\ CanRecv(p) /\ Use(p)
       /\ IF Mut = "nfdisc" /\ cnt > NfCap
          THEN Disc(p, "notfound", nf, "none")
          ELSE LET acc == IF cnt <= NfCap \/ Mut = "nfnocap" THEN cnt ELSE 0
               IN /\ ev' = [NoEv EXCEPT !.p = p, !.m = "notfound", !.k = nf,
                                        !.r = IF acc > 0 THEN "nf_ok" ELSE "nf_drop",
                                        !.n = acc, !.th = ReachedH, !.tf = ReachedF]
                  /\ UNCHANGED <<q, qt, st, rt, up, cy, sv, rdp, tb, eb, conn, gq, df, srv>>
       /\ UNCHANGED <<ga, nga, sm, bf, tk, bg, hb, ho, rpb, cfcCached>>

GetAddr(p) ==
    /\ "getaddr" \in Msgs /\ CanRecv(p) /\ Use(p)
    /\ IF p \in Inb /\ (~ga[p] \/ Mut = "addrmulti")
       THEN /\ ga' = [ga EXCEPT ![p] = TRUE]
            /\ nga' = [nga EXCEPT ![p] = nga[p] + 1]
            /\ df' = [df EXCEPT ![p] = df[p] + Sz.addr]
            /\ Quiet(p, "getaddr", "none", "none", "addr")
       ELSE Quiet(p, "getaddr", "none", "none", "none") /\ UNCHANGED <<ga, nga, df>>
    /\ UNCHANGED <<conn, gq, sm, bf, tk, bg, hb, ho, srv, rpb, cfcCached>>

MemPool(p) ==
    /\ "mempool" \in Msgs /\ CanRecv(p) /\ Use(p)
    /\ IF (~Bloom /\ p \notin Mp /\ Mut # "mpany") \/ (ReachedF /\ p \notin Mp)
       THEN IF p \in NB
            THEN Quiet(p, "mempool", "none", "none", "none") /\ UNCHANGED <<conn, gq, df, sm, srv>>
            ELSE Disc(p, "mempool", "none", "none") /\ UNCHANGED sm
       ELSE /\ sm' = [sm EXCEPT ![p] = TRUE]
            /\ df' = [df EXCEPT ![p] = IF sm[p] THEN df[p] ELSE df[p] + Sz.mp]
            /\ Quiet(p, "mempool", "none", "none", "ok")
            /\ UNCHANGED <<conn, gq, srv>>
    /\ UNCHANGED <<ga, nga, bf, tk, bg, hb, ho, rpb, cfcCached>>

FilterLoad(p) ==
    /\ "filterload" \in Msgs /\ CanRecv(p) /\ Use(p)
    /\ IF Bloom
       THEN bf' = [bf EXCEPT ![p] = TRUE] /\ Quiet(p, "filterload", "none", "none", "none") /\ UNCHANGED <<conn, gq, df, srv>>
       ELSE Disc(p, "filterload", "none", "none") /\ UNCHANGED bf
    /\ UNCHANGED <<ga, nga, sm, tk, bg, hb, ho, rpb, cfcCached>>

Send(p) ==
    /\ Mut # "stall_send"
    /\ conn[p] /\ df[p] > 0
    /\ df' = [df EXCEPT ![p] = 0]
    /\ sm' = [sm EXCEPT ![p] = FALSE]
    /\ Plain(p, "send", "none", "none", 1, df[p], 0, "deferred")
    /\ UNCHANGED <<conn, gq, ga, nga, bf, tk, bg, mu, hb, ho, srv, rpb, cfcCached>>

Flush(p) ==
    /\ Mut # "stall_flush"
    /\ Lazy /\ q[p] > 0
    /\ \E rem \in ({0} \cup IF SB > 0 /\ q[p] > SB THEN {SB} ELSE {}) :
        LET sent == q[p] - rem
        IN /\ q' = [q EXCEPT ![p] = rem] /\ qt' = qt - sent
           /\ up' = CUp(sent) /\ cy' = CEl
           /\ ev' = [NoEv EXCEPT !.p = p, !.m = "flush", !.th = ReachedH, !.tf = ReachedF]
    /\ UNCHANGED <<st, rt, conn, ga, nga, gq, df, sm, bf, tk, mu, bg, sv, rdp, hb, eb, ho, tb, srv, rpb, cfcCached>>

Reconnect(p) ==
    /\ "reconnect" \in Msgs /\ mu[p] < M /\ Use(p)
    /\ conn' = [conn EXCEPT ![p] = TRUE]
    /\ ga' = [ga EXCEPT ![p] = FALSE]
    /\ nga' = [nga EXCEPT ![p] = 0]
    /\ gq' = [gq EXCEPT ![p] = <<>>]
    /\ q' = [q EXCEPT ![p] = 0] /\ qt' = qt - q[p]
    /\ df' = [df EXCEPT ![p] = 0]
    /\ sm' = [sm EXCEPT ![p] = FALSE]
    /\ bf' = [bf EXCEPT ![p] = FALSE]
    /\ srv' = IF TrackRep THEN [srv EXCEPT ![p] = {}] ELSE srv
    /\ up' = CUp(0) /\ cy' = CEl
    /\ ev' = [NoEv EXCEPT !.p = p, !.m = "reconnect", !.th = ReachedH, !.tf = ReachedF]
    /\ UNCHANGED <<st, rt, tk, bg, sv, rdp, hb, eb, ho, tb, rpb, cfcCached>>

Bg ==
    /\ bg < NBg
    /\ bg' = bg + 1
    /\ up' = CUp(BgU) /\ cy' = CEl
    /\ ev' = [NoEv EXCEPT !.m = "bg", !.th = ReachedH, !.tf = ReachedF]
    /\ UNCHANGED <<qt, st, rt, conn, ga, nga, gq, q, df, sm, bf, tk, mu, sv, rdp, hb, eb, ho, tb, srv, rpb, cfcCached>>

Tick ==
    /\ tk < MaxTk
    /\ tk' = tk + 1
    /\ cy' = IF cy = -1 \/ cy > C THEN cy ELSE cy + 1
    /\ tb' = 0
    /\ ev' = [NoEv EXCEPT !.m = "tick", !.th = ReachedH, !.tf = ReachedF]
    /\ UNCHANGED <<qt, st, rt, conn, ga, nga, gq, q, df, sm, bf, up, mu, bg, sv, rdp, hb, eb, ho, tb, srv, rpb, cfcCached>>

Seqs == UNION {[1..n -> Req] : n \in 1..GD}

Step ==
    \/ \E p \in P :
        \/ \E s \in Seqs : GetData(p, s)
        \/ Proc(p)
        \/ \E d \in Loc : GetHeaders(p, d) \/ GetBlocks(p, d)
        \/ \E b \in Blk : GetBlockTxn(p, b)
        \/ \E t \in {"cf", "cfh", "cfc"}, b \in Blk, nc \in Nc : GetCf(p, t, b, nc)
        \/ \E nf \in Nf : NotFound(p, nf)
        \/ GetAddr(p) \/ MemPool(p) \/ FilterLoad(p) \/ Send(p) \/ Flush(p) \/ Reconnect(p)
    \/ Bg
    \/ Tick

Next == Step /\ TgNext

Spec == Init /\ [][Next]_vars

ProcStep(p) == Proc(p) /\ TgNext
SendStep(p) == Send(p) /\ TgNext
FlushStep(p) == Flush(p) /\ TgNext

LiveSpec ==
    Spec
    /\ \A p \in P : WF_vars(ProcStep(p)) /\ WF_vars(SendStep(p)) /\ WF_vars(FlushStep(p))

Served == ev.r \in BlockResp
ServedDistinct(p) == Cardinality(srv[p])
Evs == {"none", "getdata", "proc", "getheaders", "getblocks", "getblocktxn", "cf", "cfh", "cfc", "notfound", "getaddr", "mempool", "filterload", "send", "flush", "reconnect", "bg", "tick"}
Rs == {"none", "disc", "read", "headers", "inv", "txn", "queue", "addr", "ok", "deferred", "cf", "cfh", "cfc", "nf_ok", "nf_drop", "tx", "notfound"} \cup BlockResp
Big == Cap.hdr + Cap.inv + Cap.cf + Cap.cfh + NfCap + 2

TypeOK ==
    /\ conn \in [P -> BOOLEAN] /\ ga \in [P -> BOOLEAN] /\ sm \in [P -> BOOLEAN] /\ bf \in [P -> BOOLEAN]
    /\ cfcCached \in [Blk -> BOOLEAN]
    /\ tg \in [h : BOOLEAN, f : BOOLEAN]
    /\ nga \in [P -> 0..M]
    /\ \A p \in P : Len(gq[p]) <= GD /\ \A i \in 1..Len(gq[p]) : gq[p][i] \in Req
    /\ up >= 0
    /\ cy \in -1..C + 1 /\ tk \in 0..MaxTk /\ mu \in [P -> 0..M] /\ bg \in 0..NBg
    /\ \A p \in P : q[p] >= 0 /\ df[p] >= 0 /\ sv[p] >= 0 /\ rdp[p] >= 0 /\ srv[p] \subseteq Req /\ ServedDistinct(p) <= Cardinality(Req) /\ rpb[p] >= 0
    /\ hb >= 0 /\ eb >= 0 /\ ho >= 0 /\ tb >= 0
    /\ ev.p \in P \cup {"none"} /\ ev.m \in Evs /\ ev.r \in Rs /\ ev.k \in Kinds \cup {"none", "one", "cap", "over", "neg"} \cup Nf
    /\ ev.b \in Blk \cup {"none"} /\ ev.n \in 0..Big /\ ev.th \in BOOLEAN /\ ev.tf \in BOOLEAN

HistTarget == Served /\ (Old[ev.b] \/ ev.k = "fblk") /\ ev.p \notin Dl \cup NB => ~ev.th
DlServed == ev.m \in {"getdata", "proc"} /\ ev.p \in Dl \cup NB /\ ev.k \in {"blk", "wblk", "cblk", "cmp"} /\ Allow[ev.b] /\ Have[ev.b]
            /\ (~Lim \/ ev.p \in NB \/ Dep[ev.b] <= LimD) => Served
LimDepth == Served /\ Lim /\ ev.p \notin NB => Dep[ev.b] <= LimD
NoStale == Served \/ ev.r = "read" => Allow[ev.b] /\ Have[ev.b]
CmpctRecent == ev.r = "cmp" => Dep[ev.b] <= CmpctD
TxnRecent == ev.r = "txn" => Dep[ev.b] <= TxnD
Caps == /\ ev.r = "headers" => ev.n <= Cap.hdr
        /\ ev.r = "inv" => ev.n <= Cap.inv
        /\ ev.r = "cf" => ev.n <= Cap.cf
        /\ ev.r = "cfh" => ev.n <= Cap.cfh
GetAddrOnce == \A p \in P : nga[p] <= 1 /\ (p \notin Inb => nga[p] = 0)
MempoolOK == ev.m = "mempool" /\ ev.r = "ok" => (Bloom \/ ev.p \in Mp) /\ (~ev.tf \/ ev.p \in Mp)
NfCapOK == ev.m = "notfound" => ev.n <= NfCap
NoRepeatTargetExhaust ==
    ~(ev.r = "disc" /\ ev.m \in {"getdata", "proc"} /\ ev.th /\ \E q0 \in P : q0 # ev.p /\ rpb[q0] > 0)
NoUnboundedRepeatServe ==
    /\ \A p \in P : rpb[p] = 0
    /\ NoRepeatTargetExhaust

WNoTargetDisc == ~(ev.r = "disc" /\ ev.m \in {"getdata", "proc"} /\ ev.th)
WNoDlHist == ~(Served /\ Old[ev.b] /\ ev.p \in Dl /\ ev.th)
WNoRecentUnderTarget == ~(Served /\ ~Old[ev.b] /\ ev.th)
WNoLimDisc == ~(ev.r = "disc" /\ Lim /\ ev.m \in {"getdata", "proc"} /\ Have[ev.b] /\ ~ev.th)
WNoFreeRead == ~(ev.r = "read")
WNoQueuedHist == ho = 0
WNoTxnUncached == ~(ev.m = "getblocktxn" /\ ev.r = "txn" /\ ev.rd = 1 /\ ev.th)
WNoCfPauseBypass == ~(ev.m = "cf" /\ ev.r = "cf" /\ Lazy /\ ev.n > 1 /\ q[ev.p] > SB)
WNoCfUnderTarget == ~(ev.m = "cf" /\ ev.r = "cf" /\ Old[ev.b] /\ ev.th)
WNoNfSilentDrop == ~(ev.m = "notfound" /\ ev.r = "nf_drop" /\ conn[ev.p])

MsgBytes == ev.sz
MsgReads == ev.rd
PeerBytes == LET S == {sv[p] : p \in P} IN CHOOSE x \in S : \A y \in S : y <= x
PeerReads == LET S == {rdp[p] : p \in P} IN CHOOSE x \in S : \A y \in S : y <= x
TotBytes == st
HistBytes == hb
ExemptBytes == eb
HistOver == ho
TickBytes == tb
CycBytes == up

GetDataQueueDrains == \A p \in P : (gq[p] # <<>>) ~> (gq[p] = <<>> \/ ~conn[p])
DeferredDrains == \A p \in P : (df[p] > 0) ~> (df[p] = 0 \/ ~conn[p])
SendBufDrains == \A p \in P : (q[p] > 0) ~> (q[p] = 0)

=============================================================================
