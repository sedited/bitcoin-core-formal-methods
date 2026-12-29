------------------------------- MODULE LevelDB -------------------------------
EXTENDS Integers, Sequences, FiniteSets, Util

CONSTANTS NB, SyncB, BigB, MemCap, MaxFile, MaxCrash, MajorOn,
          DataMode, DirMode, Garbage, Fresh, Mut,
          FixSwitchSync, FixNewDBSync, FixDirSync, Script, HeadKind, ManFault

Kinds == {"log", "tbl", "man"}
FileIds == Kinds \X (1..MaxFile)
NoF == <<"none", 0>>
Parts(b) == IF b \in BigB THEN {1, 2} ELSE {1}
ItemsOf(b) == {<<b, p>> : p \in Parts(b)}
ItemsOfSet(S) == UNION {ItemsOf(b) : b \in S}
SeqSet(s) == {s[i] : i \in DOMAIN s}
Free == Script = <<>>
PosixDir == DirMode = "posix" /\ DataMode = "perfile"
HeadsOf(v) == LET hs == {b \in 1..NB : HeadKind[b] # "" /\ <<b, 1>> \in v}
              IN IF hs = {} \/ Mut = "noheads" THEN "" ELSE HeadKind[CHOOSE b \in hs : \A c \in hs : c <= b]

Rec(k, it, add, del, log, nf, g, i, n) ==
    [k |-> k, it |-> it, add |-> add, del |-> del, log |-> log, nf |-> nf, g |-> g, i |-> i, n |-> n]
Bad == Rec("bad", {}, {}, {}, 0, 0, 0, 0, 0)
Tbl(it) == Rec("tbl", it, {}, {}, 0, 0, 0, 0, 0)
Snap(ts) == Rec("snap", {}, ts, {}, 0, 0, 0, 0, 0)
Edit(add, del, log, nf) == Rec("edit", {}, add, del, log, nf, 0, 0, 0)

RECURSIVE FragSets(_)
FragSets(g) ==
    IF g = <<>> THEN <<>>
    ELSE LET b == Head(g)
             r == FragSets(Tail(g))
             h == IF r = <<>> THEN {} ELSE Head(r)
             t == IF r = <<>> THEN <<>> ELSE Tail(r)
         IN IF b \in BigB THEN <<{<<b, 1>>}, {<<b, 2>>} \cup h>> \o t
            ELSE <<{<<b, 1>>} \cup h>> \o t
Frag(g, i) == LET fs == FragSets(g) IN Rec("frag", fs[i], {}, {}, 0, 0, g[1], i, Len(fs))

RECURSIVE RL(_, _, _, _)
RL(s, acc, part, inr) ==
    IF s = <<>> THEN [ok |-> TRUE, it |-> IF Mut = "tornvalid" /\ inr THEN acc \cup part ELSE acc, torn |-> inr]
    ELSE LET r == Head(s) IN
         IF r.k = "bad" THEN [ok |-> FALSE, it |-> acc, torn |-> FALSE]
         ELSE IF inr /\ r.i = 1 THEN [ok |-> FALSE, it |-> acc, torn |-> FALSE]
         ELSE IF r.i = r.n THEN RL(Tail(s), acc \cup part \cup r.it, {}, FALSE)
         ELSE RL(Tail(s), acc, part \cup r.it, TRUE)
Replay(s) == RL(s, {}, {}, FALSE)

RECURSIVE Recs(_, _, _)
Recs(s, part, inr) ==
    IF s = <<>> THEN IF Mut = "tornvalid" /\ inr THEN <<part>> ELSE <<>>
    ELSE IF Head(s).k = "bad" THEN <<>>
    ELSE LET r == Head(s) IN
         IF r.i = r.n THEN <<part \cup r.it>> \o Recs(Tail(s), {}, FALSE)
         ELSE Recs(Tail(s), part \cup r.it, TRUE)
Batches(it) == {x[1] : x \in it}
RECURSIVE Flush(_, _)
Flush(rs, m) ==
    IF rs = <<>> THEN IF m = {} THEN <<>> ELSE <<m>>
    ELSE LET m2 == m \cup Head(rs) IN
         IF Cardinality(Batches(m2)) >= MemCap THEN <<m2>> \o Flush(Tail(rs), {}) ELSE Flush(Tail(rs), m2)

RECURSIVE MS(_, _)
MS(s, st) ==
    IF s = <<>> THEN st
    ELSE LET r == Head(s) IN
         IF r.k = "bad" THEN [st EXCEPT !.ok = FALSE]
         ELSE IF r.k = "snap" THEN MS(Tail(s), [st EXCEPT !.tabs = @ \cup r.add])
         ELSE MS(Tail(s), [st EXCEPT !.tabs = (@ \cup r.add) \ r.del, !.log = r.log, !.nf = r.nf, !.meta = TRUE])
ManOf(s) == LET st == MS(s, [ok |-> TRUE, tabs |-> {}, log |-> 0, nf |-> 0, meta |-> FALSE])
            IN [st EXCEPT !.ok = st.ok /\ st.meta]

Op(k, f, m) == [k |-> k, f |-> f, m |-> m]
IsMeta(o) == o.k # "app"
Name(o) == IF o.k = "cur" THEN NoF ELSE o.f

ApplyOp(s, o) ==
    CASE o.k = "add" -> [s EXCEPT !.dd = @ \cup {o.f}]
      [] o.k = "del" -> [s EXCEPT !.dd = @ \ {o.f}]
      [] o.k = "cur" -> [s EXCEPT !.cd = o.m]
      [] OTHER -> [s EXCEPT !.l[o.f] = @ + 1]
RECURSIVE ApplyAll(_, _)
ApplyAll(s, ops) == IF ops = <<>> THEN s ELSE ApplyAll(ApplyOp(s, Head(ops)), Tail(ops))

CommitMeta(s) == [ApplyAll(s, SelectSeq(s.pend, IsMeta)) EXCEPT !.pend = SelectSeq(s.pend, LAMBDA o : o.k = "app")]
CommitAll(s) == [ApplyAll(s, s.pend) EXCEPT !.pend = <<>>]

FCreate(s, f) ==
    [s EXCEPT !.v[f] = <<>>, !.l[f] = 0, !.dv = @ \cup {f},
              !.pend = Append(SelectSeq(@, LAMBDA o : ~(o.k = "app" /\ o.f = f)), Op("add", f, 0))]
FApp(s, f, r) ==
    [s EXCEPT !.v[f] = Append(@, r), !.pend = IF DataMode = "ordered" THEN Append(@, Op("app", f, 0)) ELSE @]
FSync(s, f) ==
    IF DataMode = "ordered" THEN CommitAll(s)
    ELSE LET s1 == [s EXCEPT !.l[f] = Len(s.v[f])] IN IF DirMode = "journal" THEN CommitMeta(s1) ELSE s1
FDirSync(s) == IF DataMode = "ordered" THEN CommitAll(s) ELSE CommitMeta(s)
FSyncD(s, f) == IF FixDirSync THEN FDirSync(FSync(s, f)) ELSE FSync(s, f)
FUnlink(s, f) == [s EXCEPT !.dv = @ \ {f}, !.pend = Append(@, Op("del", f, 0))]
FSetCur(s, m) ==
    LET s1 == IF DataMode = "ordered" THEN CommitAll(s) ELSE IF DirMode = "journal" THEN CommitMeta(s) ELSE s
        s2 == [s1 EXCEPT !.cv = m, !.pend = Append(@, Op("cur", NoF, m))]
    IN IF FixDirSync THEN FDirSync(s2) ELSE s2

RECURSIVE UnlinkAll(_, _)
UnlinkAll(s, D) == IF D = {} THEN s ELSE LET f == CHOOSE x \in D : TRUE IN UnlinkAll(FUnlink(s, f), D \ {f})

NeedOf(m, st) ==
    IF st.ok THEN {<<"man", m>>} \cup {<<"tbl", t>> : t \in st.tabs} \cup {<<"log", n>> : n \in {x \in 1..MaxFile : x >= st.log}}
    ELSE {}
PossibleCur(s) == IF PosixDir THEN {s.cd} \cup {s.pend[i].m : i \in {j \in DOMAIN s.pend : s.pend[j].k = "cur"}} ELSE {s.cv}
Needed(s) ==
    UNION {UNION {NeedOf(m, ManOf(SubSeq(s.v[<<"man", m>>], 1, k))) : k \in s.l[<<"man", m>>]..Len(s.v[<<"man", m>>])} :
           m \in PossibleCur(s) \ {0}}

Obsolete(s, ts, lg, mn) ==
    {f \in s.dv : \/ f[1] = "log" /\ f[2] < lg
                  \/ f[1] = "man" /\ f[2] < mn
                  \/ f[1] = "tbl" /\ f[2] \notin ts}

VARIABLES ph, mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos, gst, bg, bk, bt, bin, nextB,
          fs, cn, ct,
          base, epoch, sAck, crashes, badDel, vis, chkBase, chkEpoch, chkAck, why, out,
          wGroup, wTorn, wMan, wL0, si, dn, ioe

proc == <<ph, mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos, gst, bg, bk, bt, bin>>
hist == <<base, epoch, sAck, crashes, badDel, vis, chkBase, chkEpoch, chkAck, why, out, wGroup, wTorn, wMan, wL0, si, dn, ioe>>
vars == <<proc, nextB, fs, cn, ct, hist>>

EmptyFS == [v |-> [f \in FileIds |-> <<>>], l |-> [f \in FileIds |-> 0], dv |-> {}, dd |-> {}, cv |-> 0, cd |-> 0,
            pend |-> <<>>]
CleanFS ==
    LET m2 == <<Snap({}), Edit({}, {}, 3, 4)>>
    IN [EmptyFS EXCEPT !.v[<<"man", 2>>] = m2, !.l[<<"man", 2>>] = 2,
                       !.dv = {<<"man", 2>>, <<"log", 3>>}, !.dd = {<<"man", 2>>, <<"log", 3>>}, !.cv = 2, !.cd = 2]

Ev == IF si <= Len(Script) THEN Script[si] ELSE <<"none">>
Gate(k) == Free \/ (crashes = 0 /\ Ev[1] = k)
Adv == si' = IF Free THEN si ELSE si + 1

ResetProc ==
    /\ mem' = {} /\ imm' = {} /\ hasImm' = FALSE /\ logNo' = 0 /\ vT' = {} /\ vLog' = 0 /\ manNo' = 0
    /\ nextF' = 0 /\ l0' = <<>> /\ l0No' = {} /\ q' = <<>> /\ grp' = <<>> /\ gpos' = 0 /\ gst' = "none"
    /\ bg' = "idle" /\ bk' = "imm" /\ bt' = 0 /\ bin' = {}

Init ==
    /\ IF Fresh
       THEN /\ ph = "ndb1" /\ fs = EmptyFS /\ logNo = 0 /\ vLog = 0 /\ manNo = 0 /\ nextF = 0
       ELSE /\ ph = "up" /\ fs = CleanFS /\ logNo = 3 /\ vLog = 3 /\ manNo = 2 /\ nextF = 4
    /\ mem = {} /\ imm = {} /\ hasImm = FALSE /\ vT = {} /\ l0 = <<>> /\ l0No = {} /\ q = <<>> /\ grp = <<>>
    /\ gpos = 0 /\ gst = "none" /\ bg = "idle" /\ bk = "imm" /\ bt = 0 /\ bin = {} /\ nextB = 1
    /\ cn = {} /\ ct = {}
    /\ base = {} /\ epoch = <<>> /\ sAck = {} /\ crashes = 0 /\ badDel = FALSE /\ vis = {} /\ chkBase = {}
    /\ chkEpoch = <<>> /\ chkAck = {} /\ why = "" /\ out = <<>>
    /\ wGroup = FALSE /\ wTorn = FALSE /\ wMan = FALSE /\ wL0 = FALSE /\ si = 1 /\ dn = 0 /\ ioe = 0

Fail(r) ==
    /\ ph' = "failed" /\ why' = r
    /\ out' = <<crashes, dn, FALSE, {}, IF Mut = "onewhy" THEN "manifest corrupt or incomplete" ELSE r, {}, {}, ioe>>
    /\ UNCHANGED <<mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos, gst, bg, bk, bt, bin>>
    /\ UNCHANGED <<nextB, fs, cn, ct, base, epoch, sAck, crashes, badDel, vis, chkBase, chkEpoch, chkAck>>
    /\ UNCHANGED <<wGroup, wTorn, wMan, wL0, si, dn, ioe>>

Faulting == ManFault /\ crashes > 0 /\ ioe = 0

FaultRetry(f) ==
    /\ fs' = FUnlink(FCreate(fs, f), f)
    /\ ph' = "rec" /\ ioe' = 1
    /\ ResetProc
    /\ UNCHANGED <<nextB, cn, ct, base, epoch, sAck, crashes, badDel, vis, chkBase, chkEpoch, chkAck, why, out>>
    /\ UNCHANGED <<wGroup, wTorn, wMan, wL0, si, dn>>

NewDB1 ==
    /\ ph = "ndb1"
    /\ IF Faulting
       THEN FaultRetry(<<"man", 1>>)
       ELSE /\ LET s1 == FApp(FCreate(fs, <<"man", 1>>), <<"man", 1>>, Edit({}, {}, 0, 2))
               IN fs' = IF FixNewDBSync THEN FSync(s1, <<"man", 1>>) ELSE s1
            /\ ph' = "ndb2"
            /\ UNCHANGED <<mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos, gst, bg, bk, bt>>
            /\ UNCHANGED <<bin, nextB, cn, ct, hist>>

NewDB2 ==
    /\ ph = "ndb2"
    /\ fs' = FSetCur(fs, 1)
    /\ ph' = "rec"
    /\ UNCHANGED <<mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos, gst, bg, bk, bt, bin>>
    /\ UNCHANGED <<nextB, cn, ct, hist>>

LogsFrom(lg) == {n \in 1..MaxFile : <<"log", n>> \in fs.dv /\ n >= lg}
RECURSIVE Plan(_, _)
Plan(L, nx) ==
    IF L = {} THEN [tabs |-> <<>>, next |-> nx]
    ELSE LET n == CHOOSE x \in L : \A y \in L : x <= y
             ts == Flush(Recs(fs.v[<<"log", n>>], {}, FALSE), {})
             nx1 == nx + Len(ts)
             rest == Plan(L \ {n}, IF nx1 <= n THEN n + 1 ELSE nx1)
         IN [tabs |-> [i \in 1..Len(ts) |-> [n |-> nx + i - 1, it |-> ts[i]]] \o rest.tabs, next |-> rest.next]

Recover ==
    /\ ph = "rec"
    /\ IF fs.cv = 0 THEN /\ ph' = "ndb1"
                         /\ UNCHANGED <<mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos>>
                         /\ UNCHANGED <<gst, bg, bk, bt, bin, nextB, fs, cn, ct, hist>>
       ELSE IF <<"man", fs.cv>> \notin fs.dv THEN Fail("current points to a non-existent file")
       ELSE LET st == ManOf(fs.v[<<"man", fs.cv>>]) IN
            IF ~st.ok THEN Fail("manifest corrupt or incomplete")
            ELSE IF \E t \in st.tabs : <<"tbl", t>> \notin fs.dv THEN Fail("missing files")
            ELSE IF \E t \in st.tabs : fs.v[<<"tbl", t>>] = <<>> THEN Fail("table unreadable")
            ELSE LET lgs == LogsFrom(st.log)
                     rs == [n \in lgs |-> Replay(fs.v[<<"log", n>>])]
                     pl == Plan(lgs, st.nf + 1)
                 IN IF \E n \in lgs : ~rs[n].ok THEN Fail("log corrupt (paranoid_checks)")
                    ELSE /\ vT' = st.tabs /\ vLog' = st.log /\ manNo' = st.nf /\ nextF' = pl.next /\ l0' = pl.tabs
                         /\ ph' = IF pl.tabs = <<>> THEN "nlog" ELSE "l0w"
                         /\ wTorn' = (wTorn \/ \E n \in lgs : rs[n].torn)
                         /\ UNCHANGED <<mem, imm, hasImm, logNo, l0No, q, grp, gpos, gst, bg, bk, bt, bin>>
                         /\ UNCHANGED <<nextB, fs, cn, ct, base, epoch, sAck, crashes, badDel, vis, chkBase>>
                         /\ UNCHANGED <<chkEpoch, chkAck, why, out, wGroup, wMan, wL0, si, dn, ioe>>

OpenStep(from, to) == ph = from /\ ph' = to

L0Write ==
    /\ OpenStep("l0w", "l0s") /\ Head(l0).n <= MaxFile
    /\ fs' = FApp(FCreate(fs, <<"tbl", Head(l0).n>>), <<"tbl", Head(l0).n>>, Tbl(Head(l0).it))
    /\ l0No' = l0No \cup {Head(l0).n}
    /\ UNCHANGED <<mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, q, grp, gpos, gst, bg, bk, bt, bin, nextB, cn, ct, hist>>

L0Sync ==
    /\ OpenStep("l0s", IF Len(l0) = 1 THEN "nlog" ELSE "l0w")
    /\ fs' = FSyncD(fs, <<"tbl", Head(l0).n>>)
    /\ l0' = Tail(l0)
    /\ UNCHANGED <<mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0No, q, grp, gpos, gst, bg, bk, bt, bin>>
    /\ UNCHANGED <<nextB, cn, ct, hist>>

NewLog ==
    /\ OpenStep("nlog", "manc") /\ nextF <= MaxFile
    /\ fs' = FCreate(fs, <<"log", nextF>>)
    /\ logNo' = nextF /\ nextF' = nextF + 1 /\ mem' = {}
    /\ UNCHANGED <<imm, hasImm, vT, vLog, manNo, l0, l0No, q, grp, gpos, gst, bg, bk, bt, bin, nextB, cn, ct, hist>>

AddL0 == l0No

ManCreate ==
    /\ ph = "manc" /\ manNo <= MaxFile
    /\ IF Faulting
       THEN FaultRetry(<<"man", manNo>>)
       ELSE /\ ph' = IF Mut = "renamefirst" THEN "setcur" ELSE "mdir"
            /\ fs' = FApp(FApp(FCreate(fs, <<"man", manNo>>), <<"man", manNo>>, Snap(vT)),
                          <<"man", manNo>>, Edit(AddL0, {}, logNo, nextF))
            /\ UNCHANGED <<mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos, gst, bg, bk, bt>>
            /\ UNCHANGED <<bin, nextB, cn, ct, hist>>

ManDirSync ==
    /\ OpenStep("mdir", "msync")
    /\ fs' = FDirSync(fs)
    /\ UNCHANGED <<mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos, gst, bg, bk, bt, bin>>
    /\ UNCHANGED <<nextB, cn, ct, hist>>

ManSync ==
    /\ OpenStep("msync", IF Mut = "renamefirst" THEN "odel" ELSE "setcur")
    /\ fs' = FSync(fs, <<"man", manNo>>)
    /\ UNCHANGED <<mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos, gst, bg, bk, bt, bin>>
    /\ UNCHANGED <<nextB, cn, ct, hist>>

SetCurrent ==
    /\ OpenStep("setcur", IF Mut = "renamefirst" THEN "mdir" ELSE "odel")
    /\ fs' = FSetCur(fs, manNo)
    /\ UNCHANGED <<mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos, gst, bg, bk, bt, bin>>
    /\ UNCHANGED <<nextB, cn, ct, hist>>

TItems(s, ts) == UNION {IF s.v[<<"tbl", t>>] = <<>> THEN {} ELSE s.v[<<"tbl", t>>][1].it : t \in ts}

OpenDelete ==
    /\ ph = "odel"
    /\ Mut # "stall_open_delete"
    /\ LET ts == vT \cup AddL0
           D == Obsolete(fs, ts, logNo, manNo)
           v == TItems(fs, ts)
           live == fs.dv \ D
       IN /\ fs' = UnlinkAll(fs, D)
          /\ badDel' = (badDel \/ D \cap Needed(fs) # {})
          /\ vT' = ts /\ vLog' = logNo /\ ph' = "up"
          /\ vis' = v /\ chkBase' = base /\ chkEpoch' = epoch /\ chkAck' = sAck
          /\ base' = v /\ epoch' = <<>> /\ sAck' = {}
          /\ out' = <<crashes, dn, TRUE, v, HeadsOf(v), {f[2] : f \in {g \in live : g[1] = "log"}},
                      {f[2] : f \in {g \in live : g[1] = "man"}}, ioe>>
          /\ wL0' = (wL0 \/ (l0No # {} /\ crashes > 0))
    /\ l0' = <<>> /\ l0No' = {}
    /\ UNCHANGED <<mem, imm, hasImm, logNo, manNo, nextF, q, grp, gpos, gst, bg, bk, bt, bin, nextB, cn, ct>>
    /\ UNCHANGED <<crashes, why, wGroup, wTorn, wMan, si, dn, ioe>>

Enqueue ==
    /\ ph = "up" /\ nextB <= NB
    /\ \/ Free
       \/ crashes = 0 /\ Ev = <<"enq", nextB>>
    /\ q' = Append(q, nextB) /\ epoch' = Append(epoch, nextB) /\ nextB' = nextB + 1 /\ Adv
    /\ UNCHANGED <<ph, mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, grp, gpos, gst, bg, bk, bt, bin>>
    /\ UNCHANGED <<fs, cn, ct, base, sAck, crashes, badDel, vis, chkBase, chkEpoch, chkAck, why, out>>
    /\ UNCHANGED <<wGroup, wTorn, wMan, wL0, dn, ioe>>

GroupOK(k) == \A j \in 2..k : ~(q[j] \in SyncB /\ q[1] \notin SyncB)
MaxK == CHOOSE k \in 1..Len(q) : GroupOK(k) /\ (k = Len(q) \/ ~GroupOK(k + 1))

Lead ==
    /\ ph = "up" /\ gst = "none" /\ q # <<>> /\ bg # "err" /\ Gate("lead")
    /\ \/ /\ Cardinality(mem) < MemCap
          /\ UNCHANGED <<mem, imm, hasImm, logNo, nextF, fs>>
       \/ /\ Cardinality(mem) >= MemCap /\ ~hasImm /\ nextF <= MaxFile
          /\ fs' = FCreate(IF FixSwitchSync THEN FSync(fs, <<"log", logNo>>) ELSE fs, <<"log", nextF>>)
          /\ imm' = mem /\ hasImm' = TRUE /\ mem' = {} /\ logNo' = nextF /\ nextF' = nextF + 1
    /\ \E k \in (IF Free THEN {x \in 1..Len(q) : GroupOK(x)} ELSE {MaxK}) :
          /\ grp' = SubSeq(q, 1, k) /\ q' = SubSeq(q, k + 1, Len(q))
          /\ wGroup' = (wGroup \/ k >= 2)
    /\ gpos' = 0 /\ gst' = "app" /\ Adv
    /\ UNCHANGED <<ph, vT, vLog, manNo, l0, l0No, bg, bk, bt, bin, nextB, cn, ct>>
    /\ UNCHANGED <<base, epoch, sAck, crashes, badDel, vis, chkBase, chkEpoch, chkAck, why, out>>
    /\ UNCHANGED <<wTorn, wMan, wL0, dn, ioe>>

Append1 ==
    /\ ph = "up" /\ gst = "app" /\ Gate("fin")
    /\ fs' = FApp(fs, <<"log", logNo>>, Frag(grp, gpos + 1))
    /\ gpos' = gpos + 1
    /\ gst' = IF gpos + 1 < Len(FragSets(grp)) THEN "app"
              ELSE IF grp[1] \in SyncB /\ Mut # "nologsync" THEN "sync" ELSE "ins"
    /\ UNCHANGED <<ph, mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, bg, bk, bt, bin>>
    /\ UNCHANGED <<nextB, cn, ct, hist>>

SyncLog ==
    /\ ph = "up" /\ gst = "sync" /\ Gate("fin")
    /\ fs' = FSyncD(fs, <<"log", logNo>>)
    /\ gst' = "ins"
    /\ UNCHANGED <<ph, mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos, bg, bk, bt, bin>>
    /\ UNCHANGED <<nextB, cn, ct, hist>>

AddRecFail ==
    /\ ph = "up" /\ gst = "app" /\ gpos > 0 /\ gpos < Len(FragSets(grp))
    /\ Mut \in {"addrecerr", "addrecerr_fixed"}
    /\ gst' = "none" /\ grp' = <<>> /\ gpos' = 0
    /\ IF Mut = "addrecerr_fixed" THEN bg' = "err" ELSE UNCHANGED bg
    /\ UNCHANGED <<ph, mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, bk, bt, bin, nextB, fs, cn, ct, hist>>

Insert ==
    /\ ph = "up" /\ gst = "ins" /\ Gate("fin")
    /\ mem' = mem \cup SeqSet(grp)
    /\ sAck' = sAck \cup (SeqSet(grp) \cap SyncB)
    /\ gst' = "none" /\ grp' = <<>> /\ gpos' = 0 /\ Adv
    /\ UNCHANGED <<ph, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, bg, bk, bt, bin, nextB, fs, cn, ct>>
    /\ UNCHANGED <<base, epoch, crashes, badDel, vis, chkBase, chkEpoch, chkAck, why, out>>
    /\ UNCHANGED <<wGroup, wTorn, wMan, wL0, dn, ioe>>

Mark ==
    /\ ph = "up" /\ ~Free /\ crashes = 0 /\ Ev[1] = "end"
    /\ dn' = dn + 1 /\ Adv
    /\ UNCHANGED <<proc, nextB, fs, cn, ct>>
    /\ UNCHANGED <<base, epoch, sAck, crashes, badDel, vis, chkBase, chkEpoch, chkAck, why, out>>
    /\ UNCHANGED <<wGroup, wTorn, wMan, wL0, ioe>>

ForceSwitch ==
    /\ ph = "up" /\ ~Free /\ crashes = 0 /\ Ev[1] = "force" /\ gst = "none" /\ ~hasImm /\ nextF <= MaxFile
    /\ fs' = FCreate(IF FixSwitchSync THEN FSync(fs, <<"log", logNo>>) ELSE fs, <<"log", nextF>>)
    /\ imm' = mem /\ hasImm' = TRUE /\ mem' = {} /\ logNo' = nextF /\ nextF' = nextF + 1 /\ Adv
    /\ UNCHANGED <<ph, vT, vLog, manNo, l0, l0No, q, grp, gpos, gst, bg, bk, bt, bin, nextB, cn, ct>>
    /\ UNCHANGED <<base, epoch, sAck, crashes, badDel, vis, chkBase, chkEpoch, chkAck, why, out>>
    /\ UNCHANGED <<wGroup, wTorn, wMan, wL0, dn, ioe>>

BgSkip ==
    /\ ph = "up" /\ ~Free /\ crashes = 0 /\ bg = "idle"
    /\ \/ Ev[1] = "bg" /\ ~hasImm
       \/ Ev[1] = "maj" /\ (hasImm \/ vT = {})
    /\ Adv
    /\ UNCHANGED <<proc, nextB, fs, cn, ct>>
    /\ UNCHANGED <<base, epoch, sAck, crashes, badDel, vis, chkBase, chkEpoch, chkAck, why, out>>
    /\ UNCHANGED <<wGroup, wTorn, wMan, wL0, dn, ioe>>

EarlyDel(s) ==
    IF Mut = "earlydelete" THEN {f \in s.dv : f[1] = "log" /\ f[2] < logNo} ELSE {}

BgStart ==
    /\ ph = "up" /\ bg = "idle" /\ hasImm /\ Gate("bg")
    /\ IF imm = {}
       THEN /\ bg' = "ma" /\ bt' = 0 /\ fs' = fs /\ UNCHANGED <<nextF, badDel>>
       ELSE /\ nextF <= MaxFile
            /\ LET t == <<"tbl", nextF>>
                   s1 == FApp(FCreate(fs, t), t, Tbl(ItemsOfSet(imm)))
                   D == EarlyDel(s1)
               IN /\ fs' = UnlinkAll(s1, D)
                  /\ badDel' = (badDel \/ D \cap Needed(s1) # {})
            /\ bt' = nextF /\ nextF' = nextF + 1 /\ bg' = "ts"
    /\ bk' = "imm" /\ bin' = {}
    /\ UNCHANGED <<ph, mem, imm, hasImm, logNo, vT, vLog, manNo, l0, l0No, q, grp, gpos, gst, nextB, cn, ct>>
    /\ UNCHANGED <<base, epoch, sAck, crashes, vis, chkBase, chkEpoch, chkAck, why, out, wGroup, wTorn, wMan, wL0>>
    /\ UNCHANGED <<si, dn, ioe>>

MajStart ==
    /\ ph = "up" /\ bg = "idle" /\ ~hasImm /\ nextF <= MaxFile
    /\ IF Free THEN MajorOn /\ Cardinality(vT) >= 2 ELSE crashes = 0 /\ Ev[1] = "maj" /\ vT # {}
    /\ LET t == <<"tbl", nextF>> IN fs' = FApp(FCreate(fs, t), t, Tbl(TItems(fs, vT)))
    /\ bt' = nextF /\ nextF' = nextF + 1 /\ bg' = "ts" /\ bk' = "maj" /\ bin' = vT
    /\ UNCHANGED <<ph, mem, imm, hasImm, logNo, vT, vLog, manNo, l0, l0No, q, grp, gpos, gst, nextB, cn, ct, hist>>

BgGate == Free \/ (crashes = 0 /\ Ev[1] \in {"bg", "maj"})

BgTblSync ==
    /\ ph = "up" /\ bg = "ts" /\ BgGate
    /\ fs' = FSyncD(fs, <<"tbl", bt>>) /\ bg' = "ma"
    /\ UNCHANGED <<ph, mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos, gst, bk, bt, bin>>
    /\ UNCHANGED <<nextB, cn, ct, hist>>

BgManAppend ==
    /\ ph = "up" /\ bg = "ma" /\ BgGate
    /\ LET add == IF bt = 0 THEN {} ELSE {bt}
           e == IF bk = "imm" THEN Edit(add, {}, logNo, nextF) ELSE Edit(add, bin, vLog, nextF)
       IN fs' = FApp(fs, <<"man", manNo>>, e)
    /\ bg' = "ds"
    /\ UNCHANGED <<ph, mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos, gst, bk, bt, bin>>
    /\ UNCHANGED <<nextB, cn, ct, hist>>

BgDirSync ==
    /\ ph = "up" /\ bg = "ds" /\ BgGate
    /\ fs' = FDirSync(fs) /\ bg' = "ms"
    /\ UNCHANGED <<ph, mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos, gst, bk, bt, bin>>
    /\ UNCHANGED <<nextB, cn, ct, hist>>

BgManSync ==
    /\ ph = "up" /\ bg = "ms" /\ BgGate
    /\ fs' = FSync(fs, <<"man", manNo>>) /\ bg' = "del"
    /\ LET add == IF bt = 0 THEN {} ELSE {bt} IN
       IF bk = "imm" THEN /\ vT' = vT \cup add /\ vLog' = logNo /\ hasImm' = FALSE /\ imm' = {}
       ELSE /\ vT' = (vT \ bin) \cup add /\ UNCHANGED <<vLog, hasImm, imm>>
    /\ UNCHANGED <<ph, mem, logNo, manNo, nextF, l0, l0No, q, grp, gpos, gst, bk, bt, bin, nextB, cn, ct, hist>>

BgDelete ==
    /\ ph = "up" /\ bg = "del" /\ BgGate
    /\ Mut # "stall_bg_delete"
    /\ LET D == Obsolete(fs, vT, vLog, manNo)
       IN /\ fs' = UnlinkAll(fs, D)
          /\ badDel' = (badDel \/ D \cap Needed(fs) # {})
    /\ bg' = "idle" /\ bt' = 0 /\ bin' = {} /\ Adv
    /\ UNCHANGED <<ph, mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos, gst, bk, nextB, cn, ct>>
    /\ UNCHANGED <<base, epoch, sAck, crashes, vis, chkBase, chkEpoch, chkAck, why, out, wGroup, wTorn, wMan, wL0, dn, ioe>>

DirtyFiles(s) == {f \in s.dd : Len(s.v[f]) > s.l[f]}

OpenPhases == {"ndb1", "ndb2", "rec", "l0w", "l0s", "nlog", "manc", "mdir", "msync", "setcur", "odel"}
ManSwitch == {"mdir", "msync", "setcur", "odel"}

Crash ==
    /\ crashes < MaxCrash /\ ph \in OpenPhases \cup {"up"}
    /\ ph' = "crash" /\ crashes' = crashes + 1
    /\ wMan' = (wMan \/ ph \in ManSwitch)
    /\ ResetProc
    /\ IF DataMode = "ordered"
       THEN fs' = fs /\ cn' = {} /\ ct' = {}
       ELSE IF DirMode = "posix" /\ fs.pend # <<>>
       THEN fs' = fs /\ cn' = {Name(fs.pend[i]) : i \in DOMAIN fs.pend} /\ ct' = {}
       ELSE \E j \in 0..Len(fs.pend) :
              LET s1 == [ApplyAll(fs, SubSeq(fs.pend, 1, j)) EXCEPT !.pend = <<>>]
              IN fs' = s1 /\ cn' = {} /\ ct' = DirtyFiles(s1)
    /\ UNCHANGED <<nextB, base, epoch, sAck, badDel, vis, chkBase, chkEpoch, chkAck, why, out>>
    /\ UNCHANGED <<wGroup, wTorn, wL0, si, dn, ioe>>

CrashOrdered ==
    /\ ph = "crash" /\ DataMode = "ordered"
    /\ \E j \in 0..Len(fs.pend) :
       LET s1 == ApplyAll(fs, SubSeq(fs.pend, 1, j))
           nxt == IF j < Len(fs.pend) /\ fs.pend[j + 1].k = "app" THEN {fs.pend[j + 1].f} ELSE {}
       IN \E G \in IF Garbage THEN SUBSET nxt ELSE {{}} :
            LET s2 == [s1 EXCEPT !.v = [f \in FileIds |-> IF f \in s1.dd
                                          THEN SubSeq(s1.v[f], 1, s1.l[f]) \o (IF f \in G THEN <<Bad>> ELSE <<>>)
                                          ELSE <<>>]]
            IN fs' = [s2 EXCEPT !.l = [f \in FileIds |-> Len(s2.v[f])], !.dv = s1.dd, !.cv = s1.cd, !.pend = <<>>]
    /\ ph' = IF fs'.cv = 0 THEN "ndb1" ELSE "rec"
    /\ UNCHANGED <<mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos, gst, bg, bk, bt, bin>>
    /\ UNCHANGED <<nextB, cn, ct, hist>>

CrashName ==
    /\ ph = "crash" /\ cn # {}
    /\ LET x == CHOOSE y \in cn : TRUE
           ops == SelectSeq(fs.pend, LAMBDA o : Name(o) = x)
       IN \E c \in 0..Len(ops) :
            LET s1 == ApplyAll(fs, SubSeq(ops, 1, c))
            IN IF cn = {x}
               THEN /\ fs' = [s1 EXCEPT !.pend = <<>>] /\ cn' = {} /\ ct' = DirtyFiles(s1)
               ELSE /\ fs' = s1 /\ cn' = cn \ {x} /\ ct' = ct
    /\ UNCHANGED <<proc, nextB, hist>>

CrashFile ==
    /\ ph = "crash" /\ DataMode = "perfile" /\ cn = {} /\ ct # {}
    /\ LET f == CHOOSE y \in ct : TRUE IN
       \E k \in fs.l[f]..Len(fs.v[f]) :
       \E g \in IF Garbage /\ k < Len(fs.v[f]) THEN BOOLEAN ELSE {FALSE} :
          LET c == SubSeq(fs.v[f], 1, k) \o (IF g THEN <<Bad>> ELSE <<>>)
          IN /\ fs' = [fs EXCEPT !.v[f] = c, !.l[f] = Len(c)]
             /\ ct' = ct \ {f}
    /\ UNCHANGED <<proc, nextB, cn, hist>>

CrashDone ==
    /\ ph = "crash" /\ DataMode = "perfile" /\ cn = {} /\ ct = {}
    /\ LET s2 == [fs EXCEPT !.v = [f \in FileIds |-> IF f \in fs.dd THEN SubSeq(fs.v[f], 1, fs.l[f]) ELSE <<>>]]
       IN fs' = [s2 EXCEPT !.l = [f \in FileIds |-> Len(s2.v[f])], !.dv = fs.dd, !.cv = fs.cd]
    /\ ph' = IF fs.cd = 0 THEN "ndb1" ELSE "rec"
    /\ UNCHANGED <<mem, imm, hasImm, logNo, vT, vLog, manNo, nextF, l0, l0No, q, grp, gpos, gst, bg, bk, bt, bin>>
    /\ UNCHANGED <<nextB, cn, ct, hist>>

Next ==
    \/ NewDB1 \/ NewDB2 \/ Recover \/ L0Write \/ L0Sync \/ NewLog \/ ManCreate \/ ManDirSync \/ ManSync
    \/ SetCurrent \/ OpenDelete
    \/ Enqueue \/ Lead \/ Append1 \/ AddRecFail \/ SyncLog \/ Insert \/ Mark \/ ForceSwitch
    \/ BgSkip \/ BgStart \/ MajStart \/ BgTblSync \/ BgManAppend \/ BgDirSync \/ BgManSync \/ BgDelete
    \/ Crash \/ CrashOrdered \/ CrashName \/ CrashFile \/ CrashDone

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(NewDB1) /\ WF_vars(NewDB2) /\ WF_vars(Recover)
    /\ WF_vars(L0Write) /\ WF_vars(L0Sync) /\ WF_vars(NewLog)
    /\ WF_vars(ManCreate) /\ WF_vars(ManDirSync) /\ WF_vars(ManSync)
    /\ WF_vars(SetCurrent) /\ WF_vars(OpenDelete)
    /\ WF_vars(Lead) /\ WF_vars(Append1) /\ WF_vars(SyncLog) /\ WF_vars(Insert)
    /\ WF_vars(BgStart) /\ WF_vars(BgTblSync) /\ WF_vars(BgManAppend)
    /\ WF_vars(BgDirSync) /\ WF_vars(BgManSync) /\ WF_vars(BgDelete)

RecoveryTerminates ==
    (ph \in OpenPhases /\ crashes = MaxCrash) ~> (ph \in {"up", "failed"})

PostCrashRecovery ==
    (ph \in OpenPhases /\ crashes = MaxCrash) ~> (ph = "up")

CompactionCompletes ==
    (ph = "up" /\ (hasImm \/ bg \in {"ts", "ma", "ds", "ms", "del"})) ~> (bg = "idle" /\ ~hasImm)

WriteGroupCompletes ==
    (ph = "up" /\ (q # <<>> \/ gst # "none")) ~> (q = <<>> /\ gst = "none")

PrefixOf(e, k) == ItemsOfSet(SeqSet(SubSeq(e, 1, k)))
Opened == out # <<>> /\ out[3]

OpenOK == ph # "failed"
Prefix == Opened => \E k \in 0..Len(chkEpoch) : vis = chkBase \cup PrefixOf(chkEpoch, k)
Durable == Opened => ItemsOfSet(chkAck) \subseteq vis
NoBadDelete == ~badDel

OpenFailsOnlyOnLog == ph = "failed" => why = "log corrupt (paranoid_checks)"

W_Group == ~wGroup
W_TornTail == ~(wTorn /\ ph = "up")
W_ManSwitchCrash == ~(wMan /\ ph = "up")
W_ReplayL0 == ~wL0

Items == (1..NB) \X {1, 2}
FMax == IF 2 * NB + 1 >= MaxFile + 2 THEN 2 * NB + 1 ELSE MaxFile + 2
RecSet == [k : {"bad", "tbl", "snap", "edit", "frag"}, it : SUBSET Items, add : SUBSET (1..MaxFile),
           del : SUBSET (1..MaxFile), log : 0..MaxFile, nf : 0..(MaxFile + 1), g : 0..NB, i : 0..(2 * NB),
           n : 0..(2 * NB)]
OpSet == [k : {"add", "del", "cur", "app"}, f : FileIds \cup {NoF}, m : 0..MaxFile]
FSOK == /\ \A f \in FileIds : Len(fs.v[f]) <= (CASE f[1] = "log" -> 2 * NB + 1 [] f[1] = "tbl" -> 1 [] OTHER -> MaxFile + 2)
        /\ Len(fs.pend) <= 2 * MaxFile + 2 * NB
Why == {"", "current points to a non-existent file", "manifest corrupt or incomplete", "missing files",
        "table unreadable", "log corrupt (paranoid_checks)"}
TypeOK ==
    /\ ph \in OpenPhases \cup {"up", "failed", "crash"}
    /\ mem \subseteq 1..NB
    /\ imm \subseteq 1..NB
    /\ hasImm \in BOOLEAN
    /\ logNo \in 0..MaxFile
    /\ vT \subseteq 1..MaxFile
    /\ vLog \in 0..MaxFile
    /\ manNo \in 0..(MaxFile + 1)
    /\ nextF \in 0..(MaxFile + 2)
    /\ l0 \in Seq([n : 1..(MaxFile + 1), it : SUBSET Items])
    /\ l0No \subseteq 1..MaxFile
    /\ q \in Seq(1..NB)
    /\ grp \in Seq(1..NB)
    /\ gpos \in 0..(2 * NB)
    /\ gst \in {"none", "app", "sync", "ins"}
    /\ bg \in {"idle", "ts", "ma", "ds", "ms", "del", "err"}
    /\ bk \in {"imm", "maj"}
    /\ bt \in 0..MaxFile
    /\ bin \subseteq 1..MaxFile
    /\ nextB \in 1..(NB + 1)
    /\ fs \in [v : [FileIds -> Seq(RecSet)], l : [FileIds -> 0..FMax], dv : SUBSET FileIds, dd : SUBSET FileIds,
               cv : 0..MaxFile, cd : 0..MaxFile, pend : Seq(OpSet)]
    /\ cn \subseteq FileIds \cup {NoF}
    /\ ct \subseteq FileIds
    /\ base \subseteq Items
    /\ epoch \in Seq(1..NB)
    /\ sAck \subseteq 1..NB
    /\ crashes \in 0..MaxCrash
    /\ badDel \in BOOLEAN
    /\ vis \subseteq Items
    /\ chkBase \subseteq Items
    /\ chkEpoch \in Seq(1..NB)
    /\ chkAck \subseteq 1..NB
    /\ why \in Why
    /\ out \in {<<>>} \cup ((0..MaxCrash) \X (0..Len(Script)) \X BOOLEAN \X (SUBSET Items) \X (Why \cup {"P", "M", "F"})
                         \X (SUBSET (1..MaxFile)) \X (SUBSET (1..(MaxFile + 1))) \X {0, 1})
    /\ wGroup \in BOOLEAN
    /\ wTorn \in BOOLEAN
    /\ wMan \in BOOLEAN
    /\ wL0 \in BOOLEAN
    /\ si \in 1..(Len(Script) + 1)
    /\ dn \in 0..Len(Script)
    /\ ioe \in {0, 1}
    /\ Len(q) <= NB /\ Len(grp) <= NB /\ Len(epoch) <= NB /\ Len(chkEpoch) <= NB
    /\ FSOK
=============================================================================
