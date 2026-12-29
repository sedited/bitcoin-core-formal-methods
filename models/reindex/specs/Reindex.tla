------------------------------- MODULE Reindex -------------------------------
EXTENDS Integers, Sequences, FiniteSets, Util, BlockTree

CONSTANTS Bad,
          Layout,
          Ext,
          Start,
          Buf,
          Cap,
          Submit,
          MaxSubmit, MaxABC, MaxCrash, MaxStop,
          Restarts,
          GateWritesOn,
          FlushBeforeClearOn,
          GenesisDataOn,
          QueueOnFailOn,
          SizeMaxOn,
          MutNoQueueOn,
          MutForgetSizeOn,
          MutNoNotifyOn,
          MutABCIgnoresStopOn,
          Faults, MaxFault, Old, Fix, NoFallocOn

Blocks == 0..(N-1)
ABCStep == 32
ASSUME N <= ABCStep
NF == Len(Layout) + 2
Files == 0..(NF-1)
NoPos == <<-1, 0>>
Rec(b) == [b |-> b, ok |-> TRUE]
Mut(b) == [b |-> b, ok |-> FALSE]
Junk == [b |-> NoBlock, ok |-> FALSE]

Disk0 == [f \in Files |-> IF Start \in {"reindex", "noindex"} /\ f < Len(Layout) THEN Layout[f + 1] ELSE <<>>]
OkCopy(b) == \E f \in 1..Len(Layout) : \E s \in 1..Len(Layout[f]) : Layout[f][s] = Rec(b)
Recov == {b \in Blocks : \A a \in AOS[b] : a \notin Bad /\ (a = 0 \/ OkCopy(a))}
NoHave == [b \in Blocks |-> NoPos]
NoSize == [f \in Files |-> 0]

VARIABLES disk, hdr, have, failed, nsz, cur,
          tip, tipSet, indexed,
          ph, cx, rf, rs, tf, bf, bd, unk, q, es,
          iw, pend, up, stopReq,
          dbHdr, dbHave, dbFailed, dbNsz, dbCur, dbR, dbTip,
          done, nSubmit, nABC, nCrash, nStop, flags,
          rep, nFault

vars == <<disk, hdr, have, failed, nsz, cur, tip, tipSet, indexed, ph, cx, rf, rs, tf, bf, bd, unk, q, es, iw, pend,
          up, stopReq, dbHdr, dbHave, dbFailed, dbNsz, dbCur, dbR, dbTip, done, nSubmit, nABC, nCrash, nStop, flags,
          rep, nFault>>
idxVars == <<disk, hdr, have, failed, nsz, cur>>
impVars == <<ph, cx, rf, rs, tf, bf, bd, unk, q, es>>
flushVars == <<dbHdr, dbHave, dbFailed, dbNsz, dbCur, dbTip>>
dbVars == <<dbHdr, dbHave, dbFailed, dbNsz, dbCur, dbR, dbTip>>
cntVars == <<nSubmit, nABC, nCrash, nStop>>
fVars == <<rep, nFault>>

At(d, p) == IF p[1] \in Files /\ p[2] \in 1..Len(d[p[1]]) THEN d[p[1]][p[2]] ELSE Junk
HaveSet(h) == {b \in Blocks : h[b] # NoPos}

CS == INSTANCE ChainSelect_If WITH
    N <- N,
    Par <- Par,
    W <- W,
    absHdr <- hdr,
    absData <- HaveSet(have),
    absFailed <- failed,
    absTip <- tip

RECURSIVE FreeFile(_, _)
FreeFile(nz, f) == IF f >= NF - 1 THEN NF - 1 ELSE IF nz[f] < Cap THEN f ELSE FreeFile(nz, f + 1)
WFile(nz, c) == IF nz[c] < Cap THEN c ELSE FreeFile(nz, c + 1)
WSlot(nz, c) == nz[WFile(nz, c)] + 1
Truncated(d, f, n) == [d EXCEPT ![f] = SubSeq(d[f], 1, Min(n, Len(d[f])))]
PutAt(d, f, s, r) ==
    IF s <= Len(d[f]) THEN [d EXCEPT ![f][s] = r]
    ELSE [d EXCEPT ![f] = d[f] \o [i \in 1..(s - Len(d[f]) - 1) |-> Junk] \o <<r>>]
WDisk0(d, nz, c, r) == PutAt(IF nz[c] < Cap THEN d ELSE Truncated(d, c, nz[c]), WFile(nz, c), WSlot(nz, c), r)
WDisk(d, nz, c, r) ==
    LET d1 == WDisk0(d, nz, c, r)
        f == WFile(nz, c)
    IN IF NoFallocOn /\ WSlot(nz, c) = 1 THEN [d1 EXCEPT ![f] = [i \in DOMAIN d1[f] |-> IF i = 1 THEN r ELSE Junk]]
       ELSE d1
WNsz(nz, c) == [nz EXCEPT ![WFile(nz, c)] = WSlot(nz, c)]

RECURSIVE TFR(_, _)
TFR(d, f) == IF f < NF /\ (f < Len(Layout) \/ Len(d[f]) > 0) THEN TFR(d, f + 1) ELSE f

Targets(h, hv, fl, t) == CS!MostWorkTargets(h, HaveSet(hv), fl, t)
Path(t, g) == IF t = NoBlock THEN AOS[g] ELSE AOS[g] \ AOS[t]
ReadsOk(hv, d, t, g) == \A a \in Path(t, g) : At(d, hv[a]) = Rec(a)
Deepest(S) == CHOOSE a \in S : \A c \in S : c \in AOS[a]
Partial(hv, d, t, g) ==
    LET P == {a \in Path(t, g) : \A c \in Path(t, g) \cap AOS[a] : At(d, hv[c]) = Rec(c)}
    IN IF P # {} THEN Deepest(P) ELSE IF t = NoBlock THEN NoBlock ELSE Deepest(AOS[g] \cap AOS[t])

Flush(h, hv, fl, nz, c, t) ==
    /\ dbHdr' = h /\ dbHave' = hv /\ dbFailed' = fl /\ dbNsz' = nz /\ dbCur' = c /\ dbTip' = t

TipCW(t) == IF t = NoBlock THEN 0 ELSE CW[t]
StepTip(t, g) == CHOOSE a \in AOS[g] : CW[a] > TipCW(t) /\ \A o \in AOS[g] : CW[o] > TipCW(t) => Height[a] <= Height[o]
Reach(t, g) == IF stopReq /\ ~MutABCIgnoresStopOn THEN StepTip(t, g) ELSE g

ABCDo(h, hv, fl, d, nz, c, fg, pn) ==
    \E g \in Targets(h, hv, fl, tip) :
       LET r == Reach(tip, g)
       IN IF g = tip
          THEN /\ flags' = fg /\ pend' = pn /\ UNCHANGED <<tip, tipSet, stopReq, flushVars>>
          ELSE IF ReadsOk(hv, d, tip, r)
               THEN /\ tip' = r /\ tipSet' = TRUE /\ flags' = fg /\ pend' = TRUE /\ UNCHANGED stopReq
                    /\ \/ UNCHANGED flushVars
                       \/ Flush(h, hv, fl, nz, c, r)
               ELSE /\ tip' = Partial(hv, d, tip, r) /\ flags' = fg \cup {"ReadFail"} /\ stopReq' = TRUE
                    /\ pend' = pn
                    /\ UNCHANGED <<tipSet, flushVars>>

HdrOk(x) == CS!HeaderAcceptable(hdr, failed, x)
AccR(x, ok, pos) ==
    LET hok == HdrOk(x)
        h1 == IF hok THEN hdr \cup {x} ELSE hdr
        already == hok /\ have[x] # NoPos
        good == hok /\ ~already /\ ok /\ x \notin Bad
        bad == hok /\ ~already /\ ok /\ x \in Bad
        wr == good /\ pos = NoPos
        p == IF wr THEN <<WFile(nsz, cur), WSlot(nsz, cur)>> ELSE pos
    IN [hdr |-> h1,
        failed |-> IF bad THEN CS!MarkFailed(h1, failed, x) ELSE failed,
        have |-> IF good THEN [have EXCEPT ![x] = p] ELSE have,
        disk |-> IF wr THEN WDisk(disk, nsz, cur, Rec(x)) ELSE disk,
        nsz |-> IF ~good THEN nsz ELSE IF wr THEN WNsz(nsz, cur)
                ELSE [nsz EXCEPT ![pos[1]] = IF SizeMaxOn THEN Max(@, pos[2]) ELSE pos[2]],
        cur |-> IF ~good THEN cur ELSE IF wr THEN WFile(nsz, cur) ELSE Max(cur, pos[1]),
        res |-> already \/ good,
        wr |-> wr,
        p |-> p,
        cbi |-> tip = NoBlock /\ Cardinality(h1) > 1,
        fits |-> ~wr \/ WSlot(nsz, cur) <= Cap]
ApplyAcc(r) ==
    /\ r.fits
    /\ disk' = r.disk /\ hdr' = r.hdr /\ have' = r.have /\ failed' = r.failed /\ nsz' = r.nsz /\ cur' = r.cur
    /\ flags' = IF r.cbi THEN flags \cup {"CBI"} ELSE flags

BootRec(m, d, H0, HV0, FL0, NZ0, C0, R0, T0, dn) ==
    LET wipe == m = "reindex"
        H == IF wipe THEN {} ELSE H0
        HV == IF wipe THEN NoHave ELSE HV0
        FL == IF wipe THEN {} ELSE FL0
        NZ == IF wipe \/ MutForgetSizeOn THEN NoSize ELSE NZ0
        C == IF wipe THEN 0 ELSE C0
        R == wipe \/ R0
        T == IF m \in {"reindex", "chainstate"} THEN NoBlock ELSE T0
        gw == ~R /\ (IF GenesisDataOn THEN HV[0] = NoPos ELSE 0 \notin H)
        gd == gw /\ "35524" \in Fix /\ At(d, <<0, 1>>) = Rec(0)
        d1 == IF gw /\ ~gd THEN WDisk(d, NZ, C, Rec(0)) ELSE d
    IN [ok |-> (T = NoBlock \/ T \in H) /\ (~gw \/ gd \/ WSlot(NZ, C) <= Cap),
        dbHdr |-> H, dbHave |-> HV, dbFailed |-> FL, dbNsz |-> NZ, dbCur |-> C, dbR |-> R, dbTip |-> T,
        disk |-> d1,
        hdr |-> IF gw THEN H \cup {0} ELSE H,
        have |-> IF gd THEN [HV EXCEPT ![0] = <<0, 1>>]
                 ELSE IF gw THEN [HV EXCEPT ![0] = <<WFile(NZ, C), WSlot(NZ, C)>>] ELSE HV,
        failed |-> FL,
        nsz |-> IF gd THEN [NZ EXCEPT ![0] = Max(@, 1)] ELSE IF gw THEN WNsz(NZ, C) ELSE NZ,
        cur |-> IF gw /\ ~gd THEN WFile(NZ, C) ELSE C,
        tip |-> T,
        indexed |-> ~R,
        ph |-> IF R THEN "scan" ELSE IF Ext = <<>> THEN "abc" ELSE "load",
        tf |-> TFR(d1, 0),
        done |-> IF wipe THEN FALSE ELSE dn]

Init ==
    LET s == BootRec(IF Start = "reindex" THEN "reindex" ELSE "none", Disk0, {}, NoHave, {}, NoSize, 0, FALSE,
                     NoBlock, FALSE)
    IN /\ dbHdr = s.dbHdr /\ dbHave = s.dbHave /\ dbFailed = s.dbFailed /\ dbNsz = s.dbNsz /\ dbCur = s.dbCur
       /\ dbR = s.dbR /\ dbTip = s.dbTip
       /\ disk = s.disk /\ hdr = s.hdr /\ have = s.have /\ failed = s.failed /\ nsz = s.nsz /\ cur = s.cur
       /\ tip = s.tip /\ tipSet = (s.tip # NoBlock) /\ indexed = s.indexed
       /\ ph = s.ph /\ cx = NoBlock /\ rf = 0 /\ rs = 1 /\ tf = s.tf /\ bf = 1 /\ bd = <<>> /\ unk = {} /\ q = <<>>
       /\ es = 1
       /\ iw = "wait" /\ pend = TRUE /\ up = TRUE /\ stopReq = FALSE
       /\ done = s.done /\ nSubmit = 0 /\ nABC = 0 /\ nCrash = 0 /\ nStop = 0 /\ flags = {}
       /\ rep = {} /\ nFault = 0

-----------------------------------------------------------------------------
Scan ==
    /\ up /\ ph = "scan"
    /\ IF stopReq
       THEN /\ ph' = "off" /\ pend' = (pend \/ ~MutNoNotifyOn)
            /\ UNCHANGED <<idxVars, cx, rf, rs, tf, bf, bd, unk, q, es, flags>>
       ELSE LET inb == rs >= bf /\ rs < bf + Len(bd)
                eofd == bd # <<>> /\ Len(bd) < Buf
            IN IF ~inb /\ (rs > Len(disk[rf]) \/ eofd)
               THEN /\ IF rf + 1 < tf
                       THEN /\ rf' = rf + 1 /\ rs' = 1 /\ bf' = 1 /\ bd' = <<>> /\ UNCHANGED ph
                       ELSE /\ ph' = "endscan" /\ UNCHANGED <<rf, rs, bf, bd>>
                    /\ UNCHANGED <<idxVars, cx, tf, unk, q, es, pend, flags>>
               ELSE LET rec == IF inb THEN bd[rs - bf + 1] ELSE disk[rf][rs]
                        x == rec.b
                    IN /\ bd' = IF inb THEN bd ELSE SubSeq(disk[rf], rs, Min(rs + Buf - 1, Len(disk[rf])))
                       /\ bf' = IF inb THEN bf ELSE rs
                       /\ rs' = rs + 1
                       /\ IF x = NoBlock
                          THEN UNCHANGED <<idxVars, cx, unk, ph, flags>>
                          ELSE IF x # 0 /\ Par[x] \notin hdr
                          THEN /\ unk' = unk \cup {<<Par[x], rf, rs>>}
                               /\ UNCHANGED <<idxVars, cx, ph, flags>>
                          ELSE /\ cx' = x /\ ph' = "post"
                               /\ IF have[x] = NoPos
                                  THEN ApplyAcc(AccR(x, rec.ok, <<rf, rs>>))
                                  ELSE UNCHANGED <<idxVars, flags>>
                               /\ UNCHANGED unk
                       /\ UNCHANGED <<rf, tf, q, es, pend>>
    /\ UNCHANGED <<tip, tipSet, indexed, iw, up, stopReq, dbVars, done, cntVars, fVars>>

LoadFF ==
    /\ up /\ ph = "load" /\ ~stopReq /\ "ffail" \in Faults /\ nFault < MaxFault /\ es <= Len(Ext)
    /\ LET rec == Ext[es]
           x == rec.b
           r == AccR(x, rec.ok, NoPos)
       IN /\ x # NoBlock /\ (x = 0 \/ Par[x] \in hdr) /\ have[x] = NoPos /\ r.res
          /\ r.fits
          /\ disk' = r.disk /\ hdr' = r.hdr /\ have' = r.have /\ failed' = r.failed /\ nsz' = r.nsz /\ cur' = r.cur
          /\ cx' = x
          /\ LET f0 == IF r.cbi THEN flags \cup {"CBI"} ELSE flags
             IN IF "b19" \in Old
                THEN ph' = "load" /\ flags' = f0 \cup {"SkipPost"}
                ELSE ph' = "lpost" /\ flags' = f0
    /\ stopReq' = TRUE
    /\ nFault' = nFault + 1
    /\ UNCHANGED <<rf, rs, tf, bf, bd, es, unk, q, pend, tip, tipSet, indexed, iw, up, dbVars, done, cntVars, rep>>

Post ==
    /\ up /\ ph = "post"
    /\ IF cx = 0 /\ tip = NoBlock
       THEN ABCDo(hdr, have, failed, disk, nsz, cur, flags, pend)
       ELSE UNCHANGED <<tip, tipSet, stopReq, flags, flushVars, pend>>
    /\ ph' = "queue" /\ q' = <<cx>>
    /\ UNCHANGED <<idxVars, indexed, cx, rf, rs, tf, bf, bd, unk, es, iw, up, dbR, done, cntVars, fVars>>

FirstUnk(E) == CHOOSE e \in E : \A o \in E : e[2] < o[2] \/ (e[2] = o[2] /\ e[3] <= o[3])

Queue ==
    /\ up /\ ph = "queue"
    /\ IF q = <<>>
       THEN /\ ph' = "scan" /\ UNCHANGED <<idxVars, q, unk, flags>>
       ELSE LET E == {e \in unk : e[1] = Head(q)}
            IN IF E = {}
               THEN /\ q' = Tail(q) /\ UNCHANGED <<idxVars, ph, unk, flags>>
               ELSE LET e == FirstUnk(E)
                        rec == At(disk, <<e[2], e[3]>>)
                        r == AccR(rec.b, rec.ok, <<e[2], e[3]>>)
                    IN /\ unk' = unk \ {e}
                       /\ UNCHANGED ph
                       /\ IF rec.b = NoBlock
                          THEN UNCHANGED <<idxVars, q, flags>>
                          ELSE /\ ApplyAcc(r)
                               /\ q' = IF ~MutNoQueueOn
                                          /\ (r.res \/ (QueueOnFailOn /\ rec.b \in r.hdr /\ rec.b \notin r.failed))
                                       THEN Append(q, rec.b) ELSE q
    /\ UNCHANGED <<tip, tipSet, indexed, cx, rf, rs, tf, bf, bd, es, iw, pend, up, stopReq, dbVars, done, cntVars,
                   fVars>>

EndScan ==
    /\ up /\ ph = "endscan"
    /\ LET gw == IF GenesisDataOn THEN have[0] = NoPos ELSE 0 \notin hdr
       IN /\ ~gw \/ WSlot(nsz, cur) <= Cap
          /\ disk' = IF gw THEN WDisk(disk, nsz, cur, Rec(0)) ELSE disk
          /\ hdr' = IF gw THEN hdr \cup {0} ELSE hdr
          /\ have' = IF gw THEN [have EXCEPT ![0] = <<WFile(nsz, cur), WSlot(nsz, cur)>>] ELSE have
          /\ nsz' = IF gw THEN WNsz(nsz, cur) ELSE nsz
          /\ cur' = IF gw THEN WFile(nsz, cur) ELSE cur
    /\ dbR' = FALSE
    /\ IF FlushBeforeClearOn THEN Flush(hdr', have', failed, nsz', cur', tip) ELSE UNCHANGED flushVars
    /\ indexed' = TRUE /\ done' = TRUE
    /\ es' = 1
    /\ ph' = IF Ext = <<>> THEN "abc" ELSE "load"
    /\ UNCHANGED <<failed, tip, tipSet, cx, rf, rs, tf, bf, bd, unk, q, iw, pend, up, stopReq, cntVars, flags, fVars>>

Load ==
    /\ up /\ ph = "load"
    /\ IF stopReq
       THEN /\ ph' = "off" /\ pend' = (pend \/ ~MutNoNotifyOn) /\ UNCHANGED <<idxVars, cx, es, flags>>
       ELSE IF es > Len(Ext)
       THEN /\ ph' = "abc" /\ UNCHANGED <<idxVars, cx, es, pend, flags>>
       ELSE LET rec == Ext[es]
                x == rec.b
            IN IF x = NoBlock \/ (x # 0 /\ Par[x] \notin hdr)
               THEN /\ es' = es + 1 /\ UNCHANGED <<idxVars, cx, ph, pend, flags>>
               ELSE /\ cx' = x /\ ph' = "lpost" /\ UNCHANGED <<es, pend>>
                    /\ IF have[x] = NoPos
                       THEN ApplyAcc(AccR(x, rec.ok, NoPos))
                       ELSE UNCHANGED <<idxVars, flags>>
    /\ UNCHANGED <<tip, tipSet, indexed, rf, rs, tf, bf, bd, unk, q, iw, up, stopReq, dbVars, done, cntVars, fVars>>

LPost ==
    /\ up /\ ph = "lpost"
    /\ IF cx = 0 /\ tip = NoBlock
       THEN ABCDo(hdr, have, failed, disk, nsz, cur, flags, pend)
       ELSE UNCHANGED <<tip, tipSet, stopReq, flags, flushVars, pend>>
    /\ ph' = "load" /\ es' = es + 1
    /\ UNCHANGED <<idxVars, indexed, cx, rf, rs, tf, bf, bd, unk, q, iw, up, dbR, done, cntVars, fVars>>

Final ==
    /\ up /\ ph = "abc"
    /\ ABCDo(hdr, have, failed, disk, nsz, cur, flags, pend \/ ~MutNoNotifyOn)
    /\ ph' = "off"
    /\ UNCHANGED <<idxVars, indexed, cx, rf, rs, tf, bf, bd, unk, q, es, iw, up, dbR, done, cntVars, fVars>>

-----------------------------------------------------------------------------
Wake ==
    /\ up /\ iw = "wait" /\ pend
    /\ pend' = FALSE
    /\ iw' = IF stopReq THEN "exit" ELSE IF tipSet THEN "run" ELSE "wait"
    /\ UNCHANGED <<idxVars, tip, tipSet, indexed, impVars, up, stopReq, dbVars, done, cntVars, flags, fVars>>

SubmitBlock(x) ==
    /\ up /\ iw = "run" /\ ~stopReq /\ nSubmit < MaxSubmit /\ x \in Submit
    /\ GateWritesOn => indexed
    /\ LET r == AccR(x, TRUE, NoPos)
       IN /\ r.fits
          /\ disk' = r.disk /\ hdr' = r.hdr /\ have' = r.have /\ failed' = r.failed /\ nsz' = r.nsz /\ cur' = r.cur
          /\ IF r.res
             THEN ABCDo(r.hdr, r.have, r.failed, r.disk, r.nsz, r.cur, IF r.cbi THEN flags \cup {"CBI"} ELSE flags, pend)
             ELSE /\ flags' = IF r.cbi THEN flags \cup {"CBI"} ELSE flags
                  /\ UNCHANGED <<tip, tipSet, stopReq, flushVars, pend>>
    /\ rep' = IF LET r == AccR(x, TRUE, NoPos) IN r.wr THEN rep \cup {x} ELSE rep
    /\ nSubmit' = nSubmit + 1
    /\ UNCHANGED <<indexed, impVars, iw, up, dbR, done, nABC, nCrash, nStop, nFault>>

SubmitFail(x, k) ==
    /\ up /\ iw = "run" /\ ~stopReq /\ nSubmit < MaxSubmit /\ x \in Submit
    /\ GateWritesOn => indexed
    /\ k \in Faults \cap {"wclose", "wshort"} /\ nFault < MaxFault
    /\ LET r == AccR(x, TRUE, NoPos)
           dj == [r.disk EXCEPT ![r.p[1]][r.p[2]] = Junk]
           f0 == IF r.cbi THEN flags \cup {"CBI"} ELSE flags
       IN /\ r.fits /\ r.wr
          /\ disk' = dj
          /\ IF k = "wclose" /\ "b23" \in Old
             THEN /\ hdr' = r.hdr /\ have' = r.have /\ failed' = r.failed /\ nsz' = r.nsz /\ cur' = r.cur
                  /\ rep' = rep \cup {x}
                  /\ ABCDo(r.hdr, r.have, r.failed, dj, r.nsz, r.cur, f0, pend)
                  /\ UNCHANGED up
             ELSE IF k = "wshort" /\ "36049" \notin Fix
             THEN /\ up' = FALSE /\ flags' = f0 \cup {"Terminate"}
                  /\ UNCHANGED <<hdr, have, failed, nsz, cur, rep, tip, tipSet, stopReq, flushVars, pend>>
             ELSE /\ hdr' = r.hdr /\ nsz' = r.nsz /\ cur' = r.cur
                  /\ rep' = IF "37028" \in Fix THEN rep ELSE rep \cup {x}
                  /\ stopReq' = TRUE /\ flags' = f0
                  /\ UNCHANGED <<have, failed, tip, tipSet, flushVars, pend, up>>
    /\ nSubmit' = nSubmit + 1 /\ nFault' = nFault + 1
    /\ UNCHANGED <<indexed, impVars, iw, dbR, done, nABC, nCrash, nStop>>

PeerABC ==
    /\ up /\ iw = "run" /\ ~stopReq /\ nABC < MaxABC
    /\ ABCDo(hdr, have, failed, disk, nsz, cur, flags, pend)
    /\ nABC' = nABC + 1
    /\ UNCHANGED <<idxVars, indexed, impVars, iw, up, dbR, done, nSubmit, nCrash, nStop, fVars>>

Stop ==
    /\ up /\ ~stopReq /\ nStop < MaxStop
    /\ stopReq' = TRUE /\ nStop' = nStop + 1
    /\ UNCHANGED <<idxVars, tip, tipSet, indexed, impVars, iw, pend, up, dbVars, done, nSubmit, nABC, nCrash, flags,
                   fVars>>

Down ==
    /\ up /\ stopReq /\ iw # "wait" /\ ph = "off"
    /\ Flush(hdr, have, failed, nsz, cur, tip)
    /\ up' = FALSE
    /\ UNCHANGED <<idxVars, tip, tipSet, indexed, impVars, iw, pend, stopReq, dbR, done, cntVars, flags, fVars>>

Crash ==
    /\ up /\ nCrash < MaxCrash
    /\ LET loseR == "unsync_flag" \in Faults /\ "sync_flag" \notin Fix /\ dbR /\ dbHdr = {} /\ nFault < MaxFault
       IN /\ dbR' = IF loseR THEN FALSE ELSE dbR
          /\ nFault' = IF loseR THEN nFault + 1 ELSE nFault
    /\ up' = FALSE /\ nCrash' = nCrash + 1
    /\ UNCHANGED <<idxVars, tip, tipSet, indexed, impVars, iw, pend, stopReq, flushVars, done, nSubmit, nABC, nStop,
                   flags, rep>>

RestartWith(m, nz0) ==
    /\ ~up /\ m \in Restarts
    /\ LET s == BootRec(m, disk, dbHdr, dbHave, dbFailed, nz0, dbCur, dbR, dbTip, done)
       IN /\ s.ok
          /\ dbHdr' = s.dbHdr /\ dbHave' = s.dbHave /\ dbFailed' = s.dbFailed /\ dbNsz' = s.dbNsz
          /\ dbCur' = s.dbCur /\ dbR' = s.dbR /\ dbTip' = s.dbTip
          /\ disk' = s.disk /\ hdr' = s.hdr /\ have' = s.have /\ failed' = s.failed /\ nsz' = s.nsz
          /\ cur' = s.cur
          /\ tip' = s.tip /\ tipSet' = (s.tip # NoBlock) /\ indexed' = s.indexed
          /\ ph' = s.ph /\ tf' = s.tf /\ done' = s.done
    /\ cx' = NoBlock /\ rf' = 0 /\ rs' = 1 /\ bf' = 1 /\ bd' = <<>> /\ unk' = {} /\ q' = <<>> /\ es' = 1
    /\ iw' = "wait" /\ pend' = TRUE /\ up' = TRUE /\ stopReq' = FALSE
    /\ rep' = {}
    /\ UNCHANGED <<cntVars, flags>>

Restart(m) == RestartWith(m, dbNsz) /\ UNCHANGED nFault

RestartCorrupt(m, f) ==
    /\ ~up /\ m \in Restarts \ {"reindex"} /\ "corrupt" \in Faults /\ nFault < MaxFault
    /\ f \in Files /\ dbNsz[f] > 0
    /\ nFault' = nFault + 1
    /\ IF "34132" \in Fix
       THEN /\ flags' = flags \cup {"InitError"}
            /\ UNCHANGED <<idxVars, tip, tipSet, indexed, impVars, iw, pend, up, stopReq, dbVars, done, cntVars, rep>>
       ELSE RestartWith(m, [dbNsz EXCEPT ![f] = 0])

Next ==
    \/ Scan \/ Post \/ Queue \/ EndScan \/ Load \/ LPost \/ LoadFF \/ Final
    \/ Wake \/ PeerABC \/ Stop \/ Down \/ Crash
    \/ \E x \in Blocks : SubmitBlock(x)
    \/ \E x \in Blocks, k \in Faults : SubmitFail(x, k)
    \/ \E m \in Restarts : Restart(m)
    \/ \E m \in Restarts, f \in Files : RestartCorrupt(m, f)
Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(Scan)
    /\ WF_vars(Post)
    /\ WF_vars(Queue)
    /\ WF_vars(EndScan)
    /\ WF_vars(Load)
    /\ WF_vars(LPost)
    /\ WF_vars(Final)
    /\ WF_vars(Wake)
    /\ WF_vars(Down)

-----------------------------------------------------------------------------
IndexOnDisk == up => \A b \in Blocks : have[b] # NoPos => At(disk, have[b]) = Rec(b)
DbIndexOnDisk == \A b \in Blocks : dbHave[b] # NoPos => At(disk, dbHave[b]) = Rec(b)
InfoCoversIndex == up => \A b \in Blocks : have[b] # NoPos => nsz[have[b][1]] >= have[b][2] /\ cur >= have[b][1]
ReindexComplete == (up /\ done /\ indexed) => Recov \subseteq HaveSet(have)
IndexedCoversRecov == (up /\ indexed) => Recov \subseteq HaveSet(have)
DurableReindex == (done /\ ~dbR) => Recov \subseteq HaveSet(dbHave)
UsableIndexed == (up /\ done /\ indexed) =>
    \A b \in Blocks \ Bad : (b # 0 /\ OkCopy(b) /\ Par[b] \in hdr /\ Par[b] \notin failed) => have[b] # NoPos
FailedClosed == CS!AbsFailedClosed
IsRestartStep == (\E m \in Restarts : Restart(m)) \/ (\E m \in Restarts, f \in Files : RestartCorrupt(m, f))
ComponentSteps == [][(~IsRestartStep => CS!AbsBatchStep) /\ (IsRestartStep => CS!AbsRestartStep)]_vars
InitNotStuck == ~(up /\ iw = "wait" /\ ~pend /\ ph = "off")
NoCBIAssert == "CBI" \notin flags
NoReadFail == "ReadFail" \notin flags
NoNewUnstored == up => \A b \in rep : have[b] # NoPos
NoTerminate == "Terminate" \notin flags
AcceptedPostProcessed == "SkipPost" \notin flags
WReindexDone == ~(up /\ done /\ indexed /\ ph = "off" /\ tip = 3)
WQueueChild == ~(have[3] # NoPos /\ ~indexed)
WResume == ~(up /\ ph = "scan" /\ dbR /\ dbHdr # {})
WSubmitScan == ~(nSubmit > 0 /\ ~indexed)
WPartial == ~("ReadFail" \in flags /\ tip \notin {NoBlock, 0})

ReindexEventuallyDone ==
    <>(~up \/ (done /\ indexed /\ ph = "off" /\ iw = "run" /\ Recov \subseteq HaveSet(have)))

StopEventuallyShutsDown ==
    stopReq ~> ~up

InitEventuallyWakes ==
    <>(~up \/ iw = "run")

MaxLay == IF Layout = <<>> THEN 0
          ELSE CHOOSE n \in {Len(Layout[i]) : i \in 1..Len(Layout)} : \A i \in 1..Len(Layout) : Len(Layout[i]) <= n
MaxRecs == Max(Cap, MaxLay)
BlockOrNone == Blocks \cup {NoBlock}
Recs == [b : BlockOrNone, ok : BOOLEAN]
Pos == (-1..(NF-1)) \X (0..MaxRecs)
TypeOK ==
    /\ disk \in [Files -> Seq(Recs)]
    /\ hdr \subseteq Blocks
    /\ have \in [Blocks -> Pos]
    /\ failed \subseteq Blocks
    /\ nsz \in [Files -> 0..MaxRecs]
    /\ cur \in Files
    /\ tip \in BlockOrNone
    /\ tipSet \in BOOLEAN
    /\ indexed \in BOOLEAN
    /\ ph \in {"scan", "post", "queue", "endscan", "load", "lpost", "abc", "off"}
    /\ cx \in BlockOrNone
    /\ rf \in Files
    /\ rs \in 1..(MaxRecs + 1)
    /\ tf \in 0..NF
    /\ bf \in 1..MaxRecs
    /\ bd \in Seq(Recs)
    /\ unk \subseteq Blocks \X Files \X (1..MaxRecs)
    /\ q \in Seq(Blocks)
    /\ es \in 1..(Len(Ext) + 1)
    /\ iw \in {"wait", "run", "exit"}
    /\ pend \in BOOLEAN
    /\ up \in BOOLEAN
    /\ stopReq \in BOOLEAN
    /\ dbHdr \subseteq Blocks
    /\ dbHave \in [Blocks -> Pos]
    /\ dbFailed \subseteq Blocks
    /\ dbNsz \in [Files -> 0..MaxRecs]
    /\ dbCur \in Files
    /\ dbR \in BOOLEAN
    /\ dbTip \in BlockOrNone
    /\ done \in BOOLEAN
    /\ nSubmit \in 0..MaxSubmit
    /\ nABC \in 0..MaxABC
    /\ nCrash \in 0..MaxCrash
    /\ nStop \in 0..MaxStop
    /\ flags \subseteq {"CBI", "ReadFail", "SkipPost", "Terminate", "InitError"}
    /\ rep \subseteq Blocks
    /\ nFault \in 0..MaxFault
    /\ \A f \in Files : Len(disk[f]) <= MaxRecs
    /\ Len(bd) <= Buf
    /\ Len(q) <= N
=============================================================================
