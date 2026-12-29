------------------------------ MODULE Connman ------------------------------
EXTENDS Integers, Sequences, FiniteSets, Util

CONSTANTS N, Typ, Grp, MaxFull, MaxBlock, MaxAnc, Anc0, R, TPing, TSync, TStale, TBack, Pol,
          DropB, RestB, OptOn, BudgetOn, CapT, CapA, FillG, WaitOn, Mut

A == 1..N
Gs == {Grp[a] : a \in A}
HonestA == {a \in A : Typ[a] = "h"}
TP == IF Pol = "fastrep" THEN 1 ELSE TPing
TS == IF Pol = "fastrep" THEN 2 ELSE TSync
TW == IF TP > TS THEN TP ELSE TS

VARIABLES c, hs, w, cid, st, rec, good, att, cnt, since, tryNew, xbr, ph, fe, xb, anc, bo, nd, nr, la, lc,
          dt, da, dh, dn, dhn, tie, cln, wt, cnow
vars == <<c, hs, w, cid, st, rec, good, att, cnt, since, tryNew, xbr, ph, fe, xb, anc, bo, nd, nr, la, lc,
          dt, da, dh, dn, dhn, tie, cln, wt, cnow>>

OB == INSTANCE Outbound_If WITH
    Peers <- A,
    MaxFull <- MaxFull,
    MaxBlock <- MaxBlock,
    MaxProtect <- 0,
    absSt <- [a \in A |-> IF c[a] = "-" THEN "new" ELSE "conn"],
    absProt <- [a \in A |-> FALSE],
    absNProt <- 0,
    absTryNew <- tryNew,
    absCause <- [a \in A |-> "none"]

RECURSIVE MaxValRec(_, _, _)
MaxValRec(f, i, m) ==
    IF i > N THEN m
    ELSE MaxValRec(f, i + 1, IF f[i] > m THEN f[i] ELSE m)
MaxVal(f) == MaxValRec(f, 1, 0)

RECURSIVE ShiftDownRec(_, _, _, _)
ShiftDownRec(f, v, i, acc) ==
    IF i > N THEN acc
    ELSE ShiftDownRec(f, v, i + 1, IF f[i] > v THEN [acc EXCEPT ![i] = f[i] - 1] ELSE acc)

Stamp(f, p) ==
    LET m == MaxVal(f)
        v == f[p]
    IN IF v = 0 THEN [f EXCEPT ![p] = m + 1]
       ELSE IF v = m THEN f
       ELSE [ShiftDownRec(f, v, 1, f) EXCEPT ![p] = m]

RECURSIVE CountDroppedLt(_, _, _, _)
CountDroppedLt(f, S, v, i) ==
    IF i > N THEN 0
    ELSE (IF i \in S /\ f[i] > 0 /\ f[i] < v THEN 1 ELSE 0) + CountDroppedLt(f, S, v, i + 1)

RECURSIVE Drop0Rec(_, _, _, _)
Drop0Rec(f, S, i, acc) ==
    IF i > N THEN acc
    ELSE LET fi == f[i]
         IN Drop0Rec(f, S, i + 1,
              IF fi = 0 THEN acc
              ELSE IF i \in S THEN [acc EXCEPT ![i] = 0]
              ELSE LET d == CountDroppedLt(f, S, fi, 1)
                   IN IF d = 0 THEN acc ELSE [acc EXCEPT ![i] = fi - d])

Drop0(f, S) == IF S = {} THEN f ELSE Drop0Rec(f, S, 1, f)

FS == {a \in A : c[a] = "F"}
BS == {a \in A : c[a] = "B"}
ES == {a \in A : c[a] = "E"}
Con == FS \cup BS
nF == Cardinality(FS)
nB == Cardinality(BS)
UsedG == {Grp[a] : a \in Con}
Grant == nF + nB + Cardinality(ES) < MaxFull + MaxBlock + 1
Slot == Grant \/ Mut = "noslotcap"
InSeq(a, s) == \E i \in 1..Len(s) : s[i] = a
FullOf(cc, hh) == Cardinality({a \in A : cc[a] = "F" /\ hh[a]}) >= MaxFull
                  /\ Cardinality({a \in A : cc[a] = "B" /\ hh[a]}) >= MaxBlock
HonestOf(cc) == Cardinality({a \in HonestA : cc[a] = "F"}) >= MaxFull
                /\ Cardinality({a \in HonestA : cc[a] = "B"}) >= MaxBlock
Full == FullOf(c, hs)
FullHonest == HonestOf(c)

Mand ==
    IF anc # <<>> /\ nB < MaxBlock /\ Mut # "noanchor" THEN "anchor"
    ELSE IF nF < MaxFull THEN "F"
    ELSE IF nB < MaxBlock THEN "B"
    ELSE IF (tryNew /\ Mut # "notrynew") \/ Mut = "noslotcap" THEN "F"
    ELSE "none"
TimerT == IF Mand # "none" \/ ~OptOn THEN "none" ELSE IF xbr /\ ~xb THEN "XB" ELSE IF ~fe THEN "E" ELSE "none"

Base(t) == {a \in A : /\ c[a] = "-"
                      /\ (t # "E" /\ Mut # "nogroup") => Grp[a] \notin UsedG
                      /\ t = "E" => ~good[a]
                      /\ Pol = "backoff" => bo[Grp[a]] = 0}
Fresh(t) == {a \in Base(t) : rec[a] = R \/ Mut = "norecent"}
Pref(t) == IF Pol = "prefer" /\ t # "E" /\ \E a \in Fresh(t) : good[a] THEN {a \in Fresh(t) : good[a]} ELSE Fresh(t)
Pick(t) == IF Fresh(t) # {} THEN Pref(t) ELSE IF Pol = "backoff" THEN {} ELSE Base(t)
Urgent == Slot /\ (Mand = "anchor" \/ (Mand \in {"F", "B"} /\ Fresh(Mand) # {}))

Usable(a) == c[a] = "-" /\ Grp[a] \notin UsedG
AncIdx == {i \in 1..Len(anc) : Usable(anc[i])}

Fail(a) == IF Pol = "backoff" THEN [bo EXCEPT ![Grp[a]] = TBack] ELSE bo

Budget(cc, hh, open) ==
    IF ~BudgetOn THEN UNCHANGED <<dt, da, dh, dn, dhn>>
    ELSE /\ da' = IF ~dn /\ open THEN Min(da + 1, CapA) ELSE da
         /\ dn' = (dn \/ FullOf(cc, hh))
         /\ dhn' = (dhn \/ HonestOf(cc))
         /\ UNCHANGED <<dt, dh>>

Connect(a, t, byAddrman) ==
    LET count == Cardinality(UsedG) + FillG >= 2
        isGood == Typ[a] \notin {"dead", "mute"}
        keep == Typ[a] # "dead" /\ (t # "E" \/ (WaitOn /\ Typ[a] = "mute" /\ Mut # "feelergone"))
        ct == IF t = "XB" THEN "B" ELSE t
        did == count /\ (~cnt[a] \/ Mut = "nocnt")
        now1 == IF WaitOn /\ did THEN cnow \cup {a} ELSE cnow
        cc == [c EXCEPT ![a] = IF keep THEN ct ELSE "-"]
        hh == [hs EXCEPT ![a] = keep /\ isGood]
    IN /\ c' = cc
       /\ hs' = hh
       /\ w' = [w EXCEPT ![a] = IF keep /\ isGood /\ Typ[a] = "stall" THEN 1 ELSE 0]
       /\ cid' = IF keep /\ t # "E" THEN Stamp(cid, a) ELSE cid
       /\ st' = IF keep /\ t # "E" THEN Drop0(st, {a}) ELSE st
       /\ rec' = [rec EXCEPT ![a] = 0]
       /\ good' = IF isGood THEN [good EXCEPT ![a] = TRUE] ELSE good
       /\ att' = IF isGood THEN [att EXCEPT ![a] = 0]
                 ELSE IF did THEN [att EXCEPT ![a] = Min(@ + 1, 2)] ELSE att
       /\ cnt' = IF isGood THEN [x \in A |-> x \in now1]
                 ELSE IF did THEN [cnt EXCEPT ![a] = TRUE] ELSE cnt
       /\ cnow' = now1
       /\ bo' = IF Typ[a] = "dead" THEN Fail(a) ELSE bo
       /\ la' = IF byAddrman THEN a ELSE -a
       /\ lc' = count
       /\ fe' = (fe \/ t = "E")
       /\ xb' = (xb \/ t \in {"XB", "E"})
       /\ tie' = IF WaitOn /\ byAddrman THEN Pick(t) \ {a} ELSE {}
       /\ Budget(cc, hh, t # "E")

OpenAnchor ==
    /\ Mand = "anchor" /\ Slot /\ ~wt
    /\ IF AncIdx # {}
       THEN LET k == CHOOSE i \in AncIdx : \A j \in AncIdx : j <= i
            IN /\ anc' = SubSeq(anc, 1, k - 1)
               /\ Connect(anc[k], "B", FALSE)
       ELSE /\ anc' = <<>>
            /\ IF Pick("B") = {}
               THEN /\ la' = 0 /\ lc' = FALSE /\ tie' = {}
                    /\ UNCHANGED <<c, hs, w, cid, st, rec, good, att, cnt, bo, fe, xb, dt, da, dh, dn, dhn, cnow>>
               ELSE \E a \in Pick("B") : Connect(a, "B", TRUE)
    /\ UNCHANGED <<since, tryNew, xbr, ph, nd, nr, cln, wt>>

Open(a) ==
    /\ Mand \in {"F", "B"} /\ Slot /\ ~wt /\ a \in Pick(Mand) /\ Connect(a, Mand, TRUE)
    /\ UNCHANGED <<anc, since, tryNew, xbr, ph, nd, nr, cln, wt>>

Timer ==
    /\ TimerT # "none" /\ Slot /\ ~wt
    /\ IF Base(TimerT) = {}
       THEN /\ WaitOn
            /\ fe' = (fe \/ TimerT = "E")
            /\ xb' = TRUE
            /\ la' = 0 /\ lc' = FALSE /\ tie' = {}
            /\ UNCHANGED <<c, hs, w, cid, st, rec, good, att, cnt, bo, dt, da, dh, dn, dhn, cnow>>
       ELSE \E a \in IF WaitOn THEN Pref(TimerT) ELSE Pick(TimerT) : Connect(a, TimerT, TRUE)
    /\ UNCHANGED <<anc, since, tryNew, xbr, ph, nd, nr, cln, wt>>

Mute == {a \in Con \cup ES : ~hs[a]}

Wait ==
    /\ WaitOn /\ ~wt /\ ~Urgent
    /\ wt' = TRUE
    /\ LET gone == IF Mut = "mutewait" THEN Mute ELSE {}
       IN /\ c' = [a \in A |-> IF a \in gone THEN "-" ELSE c[a]]
          /\ cid' = Drop0(cid, gone)
          /\ st' = Drop0(st, gone)
    /\ la' = 0 /\ lc' = FALSE /\ tie' = {} /\ cnow' = {}
    /\ UNCHANGED <<hs, w, rec, good, att, cnt, since, tryNew, xbr, ph, fe, xb, anc, bo, nd, nr, dt, da, dh, dn, dhn, cln>>

TO(a) == IF Typ[a] = "stall" THEN (IF Mut = "noping" THEN TW + 1 ELSE TP) ELSE IF Mut = "nochainsync" THEN TW + 1 ELSE TS

Tick ==
    /\ ~Urgent
    /\ LET G1 == {a \in Con \cup ES : (~hs[a] /\ Mut # "nomutetimeout") \/ (hs[a] /\ w[a] # 0 /\ w[a] >= TO(a))}
           L1 == Con \ G1
           HL == {a \in L1 : Typ[a] = "h"}
           blk == HL # {}
           since1 == IF blk THEN 0 ELSE IF since = -1 THEN (IF ph = 0 THEN 0 ELSE -1) ELSE Min(since + 1, TStale)
       IN \E p \in IF blk THEN HL ELSE {0} :
          LET s1 == Drop0(st, G1)
              s2 == IF blk THEN Stamp(s1, p) ELSE s1
              BL == {a \in L1 : c[a] = "B"}
              FL == {a \in L1 : c[a] = "F"}
              eb == IF Mut # "noevict" /\ Cardinality(BL) > MaxBlock
                    THEN {OB!PickExtraBlockVictim(BL, cid, s2, TRUE)}
                    ELSE {}
              ef == IF Mut # "noevict" /\ Cardinality(FL) > MaxFull
                    THEN {OB!PickExtraFullVictim(FL, s2, cid)}
                    ELSE {}
              gone == G1 \cup eb \cup ef
              cc == IF gone = {} THEN c ELSE [a \in A |-> IF a \in gone THEN "-" ELSE c[a]]
              hh == IF gone = {} THEN hs ELSE [a \in A |-> hs[a] /\ a \notin gone]
              tn == IF ef # {} THEN FALSE ELSE tryNew
          IN /\ c' = cc
             /\ hs' = hh
             /\ w' = [a \in A |-> IF a \in gone \/ a \notin L1 THEN 0
                                  ELSE IF w[a] # 0 THEN Min(w[a] + 1, TW)
                                  ELSE IF hs[a] /\ blk /\ Typ[a] = "stale" THEN 1 ELSE 0]
             /\ cid' = Drop0(cid, gone)
             /\ st' = Drop0(s2, gone)
             /\ since' = since1
             /\ tryNew' = IF ph = 0 THEN since1 >= TStale /\ Mut # "notrynew" ELSE tn
             /\ ph' = 1 - ph
             /\ xbr' = TRUE
             /\ rec' = [a \in A |-> Min(rec[a] + 1, R)]
             /\ bo' = IF Pol # "backoff" THEN bo
                      ELSE [g \in Gs |-> IF \E a \in G1 : Grp[a] = g THEN TBack ELSE IF bo[g] > 0 THEN bo[g] - 1 ELSE 0]
             /\ fe' = FALSE /\ xb' = FALSE /\ la' = -p /\ lc' = FALSE /\ tie' = {} /\ wt' = FALSE /\ cnow' = {}
             /\ IF BudgetOn
                THEN /\ dt' = IF dn THEN dt ELSE Min(dt + 1, CapT)
                     /\ dh' = IF dhn THEN dh ELSE Min(dh + 1, CapT)
                     /\ dn' = (dn \/ FullOf(cc, hh))
                     /\ dhn' = (dhn \/ HonestOf(cc))
                     /\ UNCHANGED da
                ELSE UNCHANGED <<dt, da, dh, dn, dhn>>
    /\ UNCHANGED <<good, att, cnt, anc, nd, nr, cln>>

Drop(a) ==
    /\ Typ[a] = "drop" /\ c[a] # "-" /\ nd < DropB /\ ~wt
    /\ c' = [c EXCEPT ![a] = "-"]
    /\ hs' = [hs EXCEPT ![a] = FALSE]
    /\ w' = [w EXCEPT ![a] = 0]
    /\ cid' = Drop0(cid, {a})
    /\ st' = Drop0(st, {a})
    /\ bo' = Fail(a)
    /\ nd' = nd + 1
    /\ la' = 0 /\ lc' = FALSE /\ tie' = {}
    /\ Budget([c EXCEPT ![a] = "-"], [hs EXCEPT ![a] = FALSE], FALSE)
    /\ UNCHANGED <<rec, good, att, cnt, since, tryNew, xbr, ph, fe, xb, anc, nr, cln, wt, cnow>>

Dump == LET k == Min(nB, MaxAnc)
        IN [i \in 1..k |-> CHOOSE a \in BS : Cardinality({b \in BS : cid[b] <= cid[a]}) = i]

Reset ==
    /\ c' = [a \in A |-> "-"]
    /\ hs' = [a \in A |-> FALSE]
    /\ w' = [a \in A |-> 0]
    /\ cid' = [a \in A |-> 0]
    /\ st' = [a \in A |-> 0]
    /\ since' = -1 /\ tryNew' = FALSE /\ xbr' = FALSE /\ ph' = 0 /\ fe' = FALSE /\ xb' = FALSE
    /\ bo' = [g \in Gs |-> 0]
    /\ la' = 0 /\ lc' = FALSE /\ tie' = {} /\ cnow' = {}
    /\ IF BudgetOn THEN dt' = 0 /\ da' = 0 /\ dh' = 0 /\ dn' = FALSE /\ dhn' = FALSE
       ELSE UNCHANGED <<dt, da, dh, dn, dhn>>

Restart(clean) ==
    /\ nr < RestB /\ ~wt
    /\ nr' = nr + 1
    /\ cln' = clean
    /\ anc' = IF clean THEN Dump ELSE <<>>
    /\ rec' = [a \in A |-> R]
    /\ cnt' = [a \in A |-> FALSE]
    /\ Reset
    /\ UNCHANGED <<good, att, nd, wt>>

Init ==
    /\ c = [a \in A |-> "-"]
    /\ hs = [a \in A |-> FALSE]
    /\ w = [a \in A |-> 0]
    /\ cid = [a \in A |-> 0]
    /\ st = [a \in A |-> 0]
    /\ rec = [a \in A |-> R]
    /\ good = [a \in A |-> FALSE]
    /\ att = [a \in A |-> 0]
    /\ cnt = [a \in A |-> FALSE]
    /\ since = -1 /\ tryNew = FALSE /\ xbr = FALSE /\ ph = 0 /\ fe = FALSE /\ xb = FALSE
    /\ anc = Anc0
    /\ bo = [g \in Gs |-> 0]
    /\ nd = 0 /\ nr = 0 /\ la = 0 /\ lc = FALSE
    /\ dt = 0 /\ da = 0 /\ dh = 0 /\ dn = FALSE /\ dhn = FALSE
    /\ tie = {} /\ cln = FALSE /\ wt = FALSE /\ cnow = {}

Next ==
    \/ OpenAnchor \/ Tick \/ Timer \/ Wait
    \/ \E a \in A : Open(a) \/ Drop(a)
    \/ \E b \in BOOLEAN : Restart(b)
Spec == Init /\ [][Next]_vars

UrgentOpen == OpenAnchor \/ \E a \in A : Mand \in {"F", "B"} /\ a \in Fresh(Mand) /\ Open(a)
OpenMand(a) == Mand \in {"F", "B"} /\ Slot /\ ~wt /\ a \in Pick(Mand) /\ Connect(a, Mand, TRUE) /\ UNCHANGED <<anc, since, tryNew, xbr, ph, nd, nr, cln, wt>>
Expiry == Tick /\ ~xb /\ \E a \in Con : w[a] # 0 /\ w[a] >= TO(a)
LiveSpec == Spec /\ WF_vars(Tick) /\ WF_vars(UrgentOpen) /\ SF_vars(Expiry) /\ \A a \in HonestA : SF_vars(OpenMand(a))

SlotLimits == nF <= MaxFull + 1 /\ nB <= MaxBlock + 1 /\ nF + nB <= MaxFull + MaxBlock + 1
DistinctGroups == \A a, b \in Con : a # b => Grp[a] # Grp[b]
NoThrash == [][la' > 0 => rec[la'] = R]_vars
AnchorFirst ==
    [][\A a \in A : (c[a] = "-" /\ c'[a] # "-" /\ ~InSeq(a, anc)) => ~(nB < MaxBlock /\ AncIdx # {})]_vars
AnchorsVetted == [][\A i \in 1..Len(anc') : nr' = nr + 1 => hs[anc'[i]]]_vars
StaleTriggersExtra ==
    [][(ph = 0 /\ ph' = 1 /\ nr' = nr /\ since' >= TStale) => tryNew']_vars
AnchorPreservedOnRestart ==
    [][(nr' = nr + 1 /\ cln') => (nB > 0 => anc' # <<>>)]_vars
HonestAdvancingNotEvicted ==
    [][\A a, b \in FS :
        ~(nr' = nr /\ la' <= 0 /\ c'[a] = "-" /\ c'[b] = "F"
          /\ hs[a] /\ hs[b] /\ Typ[a] = "h" /\ Typ[b] \in {"stale", "stall"}
          /\ w[b] < TO(b) /\ (st[a] > st[b] \/ la' = -a))]_vars
Recovers == []<>Full
Settles == <>[]FullHonest
ExtraGone == [][(nF > MaxFull /\ nr' = nr /\ ph' # ph) => nF' <= MaxFull]_vars
ExtraBGone == (nB > MaxBlock) ~> (nB <= MaxBlock)

WNoFull == ~Full
WNoHonest == ~FullHonest
WNoExtraF == nF <= MaxFull
WNoExtraB == nB <= MaxBlock
WNoTryNew == ~tryNew
WNoCount == \A a \in A : att[a] = 0
WNoAnchorReuse == [][~(\E a \in A : c[a] = "-" /\ c'[a] = "B" /\ InSeq(a, anc) /\ hs'[a])]_vars
WNoStaleEvict == [][\A a \in A : ~(Typ[a] = "stale" /\ c[a] # "-" /\ w[a] >= TS /\ c'[a] = "-" /\ nr' = nr)]_vars
WNoPingEvict == [][\A a \in A : ~(Typ[a] = "stall" /\ c[a] # "-" /\ w[a] >= TP /\ c'[a] = "-" /\ nr' = nr)]_vars
WNoFeelerGood == [][\A a \in A : ~(fe' /\ ~fe /\ ~good[a] /\ good'[a] /\ c'[a] = "-")]_vars
WNoExtraEvict == [][~(nF > MaxFull /\ nF' = MaxFull /\ nr' = nr /\ tryNew /\ ~tryNew')]_vars

TypeOK ==
    /\ c \in [A -> {"-", "F", "B", "E"}]
    /\ hs \in [A -> BOOLEAN]
    /\ w \in [A -> 0..TW]
    /\ cid \in [A -> 0..N]
    /\ st \in [A -> 0..N]
    /\ rec \in [A -> 0..R]
    /\ good \in [A -> BOOLEAN]
    /\ att \in [A -> 0..2]
    /\ cnt \in [A -> BOOLEAN]
    /\ since \in -1..TStale
    /\ tryNew \in BOOLEAN /\ xbr \in BOOLEAN /\ ph \in 0..1 /\ fe \in BOOLEAN /\ xb \in BOOLEAN
    /\ anc \in UNION {[1..k -> A] : k \in 0..MaxAnc}
    /\ bo \in [Gs -> 0..TBack]
    /\ nd \in 0..DropB /\ nr \in 0..RestB
    /\ la \in -N..N /\ lc \in BOOLEAN
    /\ dt \in 0..CapT /\ da \in 0..CapA /\ dh \in 0..CapT /\ dn \in BOOLEAN /\ dhn \in BOOLEAN
    /\ tie \in SUBSET A /\ cln \in BOOLEAN /\ wt \in BOOLEAN /\ cnow \in SUBSET A
=============================================================================
