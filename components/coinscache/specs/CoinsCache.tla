---- MODULE CoinsCache ----
EXTENDS Naturals, Sequences, FiniteSets, Util

CONSTANTS NC, NO, NV, Contract, Obs, Mut, Ops, Corrupt

Outs == 1..NO
Vals == 1..NV
Levels == 1..NC
Coins == 0..NV \cup {10 + v : v \in Vals}

VARIABLES base, ent, lst, dc, us, err, last, ret, bad
vars == <<base, ent, lst, dc, us, err, last, ret, bad>>

CCF == INSTANCE CoinsCacheFlags

None == [in |-> FALSE, coin |-> 0, h |-> 0, d |-> FALSE, f |-> FALSE]
Empty == [None EXCEPT !.in = TRUE]
U(x) == IF x \in Vals /\ x % 2 = 0 THEN 1 ELSE 0
Moved(x) == IF x \in Vals THEN 10 + x ELSE x
TrySub(a, b) == IF b <= a THEN a - b ELSE a
Flagged(e) == e.in /\ (e.d \/ e.f)
New(c, d, f) == [in |-> TRUE, coin |-> c, h |-> U(c), d |-> d, f |-> f]

RECURSIVE SumH(_)
SumH(S) == IF S = {} THEN 0 ELSE LET x == CHOOSE y \in S : TRUE IN x[2] + SumH(S \ {x})

W == [base |-> base, ent |-> ent, lst |-> lst, dc |-> dc, us |-> us]

RECURSIVE ViewW(_, _, _)
ViewW(X, l, o) == IF l = 0 THEN X.base[o] ELSE IF X.ent[l][o].in THEN X.ent[l][o].coin ELSE ViewW(X, l - 1, o)
View(l, o) == ViewW(W, l, o)
TopView == [o \in Outs |-> View(NC, o)]

RECURSIVE FetchW(_, _, _), GetFrom(_, _, _)
GetFrom(X, k, o) ==
  IF k = 0 THEN [w |-> X, coin |-> IF o \in bad /\ Mut = "g6" THEN 0 ELSE X.base[o], rerr |-> o \in bad /\ Mut /= "g6"]
  ELSE LET r == FetchW(X, k, o) IN [w |-> r.w, coin |-> IF r.found THEN r.w.ent[k][o].coin ELSE 0, rerr |-> r.rerr]
FetchW(X, l, o) ==
  IF X.ent[l][o].in THEN [w |-> X, found |-> TRUE, rerr |-> FALSE]
  ELSE LET r == GetFrom(X, l - 1, o) IN
       IF r.rerr THEN [w |-> IF Mut = "noemptyonerr" THEN X ELSE [r.w EXCEPT !.ent[l][o] = Empty], found |-> FALSE,
                       rerr |-> TRUE]
       ELSE IF r.coin = 0 THEN [w |-> r.w, found |-> FALSE, rerr |-> FALSE]
       ELSE [w |-> [r.w EXCEPT !.ent[l][o] = New(r.coin, FALSE, FALSE), !.us[l] = @ + U(r.coin)], found |-> TRUE,
             rerr |-> FALSE]

AddW(X, o, v, ow) ==
  LET e == X.ent[NC][o]
      fNew == IF ~ow /\ Mut = "nofreshguard" THEN TRUE ELSE CCF!FreshOnAdd(e.in, e.d, e.f, ow)
      dc0 == IF e.in THEN TrySub(X.dc[NC], B2I(e.d)) ELSE X.dc[NC]
      us0 == IF e.in THEN TrySub(X.us[NC], e.h) ELSE X.us[NC]
  IN IF ~ow /\ e.in /\ e.coin /= 0 THEN [w |-> X, err |-> "overwrite"]
     ELSE [w |-> [X EXCEPT !.ent[NC][o] = New(v, TRUE, fNew),
                           !.lst[NC] = IF Flagged(e) THEN @ ELSE Append(@, o),
                           !.dc[NC] = dc0 + 1, !.us[NC] = us0 + U(v)], err |-> "none"]

SpendW(X0, o) ==
  LET r == FetchW(X0, NC, o)
      X == r.w
      e == X.ent[NC][o]
      sp == CCF!Spend(e.f)
      dc0 == TrySub(X.dc[NC], B2I(e.d))
      us0 == TrySub(X.us[NC], e.h)
  IN IF r.rerr THEN [w |-> X, ret |-> 0, rerr |-> TRUE]
     ELSE IF ~r.found THEN [w |-> X, ret |-> 0, rerr |-> FALSE]
     ELSE IF sp.erase
          THEN [w |-> [X EXCEPT !.ent[NC][o] = None, !.lst[NC] = Remove(@, o), !.dc[NC] = dc0, !.us[NC] = us0], ret |-> 1,
                rerr |-> FALSE]
          ELSE [w |-> [X EXCEPT !.ent[NC][o] = [e EXCEPT !.coin = 0, !.h = 0, !.d = sp.d, !.f = sp.f],
                                !.lst[NC] = IF Flagged(e) THEN @ ELSE Append(@, o),
                                !.dc[NC] = dc0 + 1, !.us[NC] = us0], ret |-> 1, rerr |-> FALSE]

UncacheW(X, l, o) ==
  LET e == X.ent[l][o] IN
  IF CCF!UncacheOk(e.in, e.d, e.f)
  THEN [X EXCEPT !.ent[l][o] = None, !.lst[l] = IF Flagged(e) THEN Remove(@, o) ELSE @, !.us[l] = TrySub(@, e.h)]
  ELSE X

EmplaceW(X, o, v) ==
  IF X.ent[NC][o].in THEN X
  ELSE [X EXCEPT !.ent[NC][o] = New(v, TRUE, FALSE), !.lst[NC] = Append(@, o), !.dc[NC] = @ + 1, !.us[NC] = @ + U(v)]

ResetW(X) == [X EXCEPT !.ent[NC] = [o \in Outs |-> None], !.lst[NC] = <<>>, !.us[NC] = 0, !.dc[NC] = 0]

BWEntry(X, k, we, o) ==
  LET e == X.ent[k][o]
      p == k - 1
      q == X.ent[p][o]
      mv == we \/ (e.coin = 0 /\ Mut /= "nospentmove")
      after == IF mv THEN [e EXCEPT !.coin = Moved(e.coin), !.h = 0] ELSE e
      hin == IF mv THEN e.h ELSE U(e.coin)
      hup == IF mv THEN e.h ELSE Max(q.h, U(e.coin))
      m == CCF!Merge(e.in, e.d, e.f, e.coin = 0, q.in, q.f, q.coin = 0)
  IN IF ~e.d THEN [w |-> X, err |-> "none"]
     ELSE IF k = 1 THEN [w |-> [X EXCEPT !.base[o] = e.coin], err |-> "none"]
     ELSE IF m.act = "noop" THEN [w |-> X, err |-> "none"]
     ELSE IF m.act = "err_fresh" THEN [w |-> X, err |-> "fresh"]
     ELSE IF m.act = "insert"
          THEN [w |-> [X EXCEPT !.ent[p][o] = [in |-> TRUE, coin |-> e.coin, h |-> hin, d |-> m.d, f |-> m.f],
                                !.lst[p] = Append(@, o), !.dc[p] = @ + 1, !.us[p] = @ + hin,
                                !.ent[k][o] = after], err |-> "none"]
     ELSE IF m.act = "erase"
          THEN [w |-> [X EXCEPT !.dc[p] = TrySub(@, B2I(q.d)), !.us[p] = TrySub(@, q.h),
                                !.ent[p][o] = None, !.lst[p] = Remove(@, o)], err |-> "none"]
     ELSE [w |-> [X EXCEPT !.us[p] = TrySub(@, q.h) + hup,
                           !.ent[p][o] = [q EXCEPT !.coin = e.coin, !.h = hup, !.d = m.d, !.f = m.f],
                           !.lst[p] = IF Flagged(q) THEN @ ELSE Append(@, o),
                           !.dc[p] = IF q.d THEN @ ELSE @ + 1, !.ent[k][o] = after], err |-> "none"]

Advance(X, k, we, o) ==
  LET e == X.ent[k][o]
      X1 == [X EXCEPT !.dc[k] = TrySub(@, B2I(e.d))]
      sc == CCF!SyncClean(e.in, e.coin = 0)
  IN IF we THEN [w |-> X1, err |-> "none"]
     ELSE IF sc.erase
          THEN IF e.h /= 0 THEN [w |-> X1, err |-> "assert"]
               ELSE [w |-> [X1 EXCEPT !.ent[k][o] = None, !.lst[k] = Remove(@, o)], err |-> "none"]
     ELSE IF Mut = "nosyncclean" THEN [w |-> X1, err |-> "none"]
     ELSE [w |-> [X1 EXCEPT !.ent[k][o] = [e EXCEPT !.d = sc.d, !.f = sc.f], !.lst[k] = Remove(@, o)], err |-> "none"]

RECURSIVE BWLoop(_, _, _, _, _)
BWLoop(X, k, we, s, i) ==
  IF i > Len(s) THEN [w |-> X, err |-> "none"]
  ELSE LET r == BWEntry(X, k, we, s[i]) IN
       IF r.err /= "none" THEN r
       ELSE LET a == Advance(r.w, k, we, s[i]) IN
            IF a.err /= "none" THEN a ELSE BWLoop(a.w, k, we, s, i + 1)

FlushW(X, k) ==
  LET r == BWLoop(X, k, TRUE, X.lst[k], 1) IN
  IF r.err /= "none" THEN r
  ELSE [w |-> [r.w EXCEPT !.ent[k] = [o \in Outs |-> None], !.lst[k] = <<>>, !.us[k] = 0], err |-> "none"]

SyncW(X, k) ==
  LET r == BWLoop(X, k, FALSE, X.lst[k], 1) IN
  IF r.err /= "none" THEN r
  ELSE IF r.w.lst[k] /= <<>> THEN [w |-> r.w, err |-> "sync"]
  ELSE r

FailW(X, we) ==
  LET r == BWLoop(X, 1, we, X.lst[1], 1) IN
  IF Mut = "g2c" THEN [w |-> IF we THEN [X EXCEPT !.us[1] = 0] ELSE X, err |-> "write"]
  ELSE [w |-> [r.w EXCEPT !.base = X.base], err |-> IF r.err /= "none" THEN r.err ELSE "write"]

BaseReached(o) == \A l \in Levels : ~ent[l][o].in
Rewritten(op, l, er) ==
  IF op \in {"Flush", "Sync"} /\ l = 1 /\ er = "none" THEN {o \in Outs : ent[1][o].in /\ ent[1][o].d} ELSE {}

Halt == err \in {"fresh", "sync", "assert", "read"}

Step(op, l, o, v, ow, X, rv, er) ==
  /\ ~Halt
  /\ op \in Ops
  /\ base' = X.base /\ ent' = X.ent /\ lst' = X.lst /\ dc' = X.dc /\ us' = X.us
  /\ err' = er
  /\ last' = IF Obs THEN <<op, l, o, v, B2I(ow)>> ELSE last
  /\ ret' = IF Obs THEN rv ELSE ret
  /\ bad' = bad \ Rewritten(op, l, er)

Init ==
  /\ base \in [Outs -> 0..NV]
  /\ \A o \in Corrupt : base[o] = 0
  /\ ent = [l \in Levels |-> [o \in Outs |-> None]]
  /\ lst = [l \in Levels |-> <<>>]
  /\ dc = [l \in Levels |-> 0]
  /\ us = [l \in Levels |-> 0]
  /\ err = "none"
  /\ last = <<"Init", 0, 0, 0, 0>>
  /\ ret = 0
  /\ bad = Corrupt

RE(r) == IF r.rerr THEN "read" ELSE "none"
Get(o) == LET r == FetchW(W, NC, o) IN
  Step("Get", NC, o, 0, FALSE, r.w, IF r.found THEN r.w.ent[NC][o].coin ELSE 0, RE(r))
Have(o) == LET r == FetchW(W, NC, o) IN
  Step("Have", NC, o, 0, FALSE, r.w, B2I(r.found /\ r.w.ent[NC][o].coin /= 0), RE(r))
Access(o) == LET r == FetchW(W, NC, o) IN
  Step("Access", NC, o, 0, FALSE, r.w, IF r.found THEN r.w.ent[NC][o].coin ELSE 0, RE(r))
Peek(o) == LET hit == BaseReached(o) /\ o \in bad IN
  Step("Peek", NC, o, 0, FALSE, W, IF hit THEN 0 ELSE View(NC, o),
       IF hit /\ Mut /= "g6" THEN "read" ELSE "none")
InCache(o) == Step("InCache", NC, o, 0, FALSE, W, B2I(ent[NC][o].in /\ ent[NC][o].coin /= 0), "none")
AddUnsp(o, ow) ==
  IF Mut = "addunsp" THEN LET r == AddW(W, o, 1, ow) IN Step("AddUnsp", NC, o, 0, ow, r.w, 0, r.err)
  ELSE Step("AddUnsp", NC, o, 0, ow, W, 0, "none")
Add(o, v, ow) ==
  /\ Contract => (ow \/ View(NC, o) = 0)
  /\ LET r == AddW(W, o, v, ow) IN Step("Add", NC, o, v, ow, r.w, 0, r.err)
Spend(o) == LET r == SpendW(W, o) IN Step("Spend", NC, o, 0, FALSE, r.w, r.ret, RE(r))
Uncache(l, o) == Step("Uncache", l, o, 0, FALSE, UncacheW(W, l, o), 0, "none")
Emplace(o, v) == Step("Emplace", NC, o, v, FALSE, EmplaceW(W, o, v), 0, "none")
Reset == Step("Reset", NC, 0, 0, FALSE, ResetW(W), 0, "none")
Flush(k) == LET r == FlushW(W, k) IN Step("Flush", k, 0, 0, FALSE, r.w, 0, r.err)
Sync(k) == LET r == SyncW(W, k) IN Step("Sync", k, 0, 0, FALSE, r.w, 0, r.err)
FlushFail == LET r == FailW(W, TRUE) IN Step("FlushFail", 1, 0, 0, FALSE, r.w, 0, r.err)
SyncFail == LET r == FailW(W, FALSE) IN Step("SyncFail", 1, 0, 0, FALSE, r.w, 0, r.err)

Next ==
  \/ \E o \in Outs : Get(o)
  \/ \E o \in Outs : Have(o)
  \/ \E o \in Outs : Access(o)
  \/ \E o \in Outs : Peek(o)
  \/ \E o \in Outs : InCache(o)
  \/ \E o \in Outs : Spend(o)
  \/ \E o \in Outs, v \in Vals, ow \in BOOLEAN : Add(o, v, ow)
  \/ \E o \in Outs, ow \in BOOLEAN : AddUnsp(o, ow)
  \/ \E o \in Outs, v \in Vals : Emplace(o, v)
  \/ \E l \in Levels, o \in Outs : Uncache(l, o)
  \/ \E k \in Levels : Flush(k)
  \/ \E k \in Levels : Sync(k)
  \/ Reset
  \/ FlushFail
  \/ SyncFail

Spec == Init /\ [][Next]_vars

Entries == [in : BOOLEAN, coin : Coins, h : 0..1, d : BOOLEAN, f : BOOLEAN]
TypeOK ==
  /\ base \in [Outs -> Coins]
  /\ ent \in [Levels -> [Outs -> Entries]]
  /\ lst \in [Levels -> Seq(Outs)]
  /\ dc \in [Levels -> 0..NO]
  /\ us \in [Levels -> 0..NO]
  /\ err \in {"none", "overwrite", "fresh", "sync", "assert", "read", "write"}
  /\ bad \subseteq Outs
  /\ last \in ({"Init"} \cup Ops) \X (0..NC) \X (0..NO) \X Coins \X {0, 1}
  /\ ret \in Coins \cup {0, 1}
  /\ \A l \in Levels : Len(lst[l]) <= NO

FreshParentNone == \A l \in Levels, o \in Outs : ent[l][o].in /\ ent[l][o].f => View(l - 1, o) = 0
CleanMatchesParent == \A l \in Levels, o \in Outs : ent[l][o].in /\ ~ent[l][o].d => ent[l][o].coin = View(l - 1, o)
ListExact == \A l \in Levels :
  /\ Range(lst[l]) = {o \in Outs : Flagged(ent[l][o])}
  /\ Len(lst[l]) = Cardinality(Range(lst[l]))
FreshIsDirty == \A l \in Levels, o \in Outs : ent[l][o].f => ent[l][o].d
SpentShape == \A l \in Levels, o \in Outs : ent[l][o].in /\ ent[l][o].coin = 0 => ent[l][o].d /\ ~ent[l][o].f
SpentNoHeap == \A l \in Levels, o \in Outs : ent[l][o].coin = 0 => ent[l][o].h = 0
HeapIsExact == \A l \in Levels, o \in Outs : ent[l][o].h = U(ent[l][o].coin)
DirtyCount == \A l \in Levels : dc[l] = Cardinality({o \in Outs : ent[l][o].in /\ ent[l][o].d})
UsageSum == \A l \in Levels : us[l] = SumH({<<o, ent[l][o].h>> : o \in {x \in Outs : ent[l][x].in}})
NoMoved == \A o \in Outs : base[o] <= NV /\ \A l \in Levels : ent[l][o].coin <= NV
NoSyncError == err /= "sync"
NoAssert == err /= "assert"
NoFreshError == err /= "fresh"
NoOverwriteError == err /= "overwrite"
ConsistentBeforeHalt == ~Halt => DirtyCount /\ UsageSum /\ NoMoved

FlushKeepsView == [][(\E k \in Levels : Flush(k) \/ Sync(k)) /\ ~Halt' => TopView' = TopView]_vars
FlushParentIsChild == [][\A k \in Levels : Flush(k) /\ ~Halt' => \A o \in Outs : ViewW(W', k - 1, o) = View(k, o)]_vars
DirtyZeroAfterWrite == [][\A k \in Levels : (Flush(k) \/ Sync(k)) /\ ~Halt' => dc'[k] = 0]_vars
ReadsKeepView == [][((\E o \in Outs : Get(o) \/ Have(o) \/ Access(o)) \/ (\E l \in Levels, o \in Outs : Uncache(l, o))) /\ ~Halt' => TopView' = TopView]_vars
FailKeepsUsage == err = "write" => UsageSum
FailKeepsDirty == err = "write" => DirtyCount
FailKeepsView == [][err' = "write" => TopView' = TopView]_vars
ReadsMatchView == [][(~Halt' /\ last'[1] \in {"Get", "Have", "Access", "Peek"})
                     => /\ ret' = IF last'[1] = "Have" THEN B2I(View(NC, last'[3]) /= 0) ELSE View(NC, last'[3])
                        /\ ~(BaseReached(last'[3]) /\ last'[3] \in bad)]_vars
FreshErrorAtomic == [][\A k \in Levels : Flush(k) /\ err' = "fresh" => ent'[k - 1] = ent[k - 1] /\ ent'[k] = ent[k]]_vars
UncacheKeepsView == [][(\E l \in Levels, o \in Outs : Uncache(l, o)) /\ ~Halt' => TopView' = TopView]_vars
EmplaceKeepsExisting == [][\A o \in Outs, v \in Vals : (Emplace(o, v) /\ ent[NC][o].in) => ent'[NC][o] = ent[NC][o]]_vars
SyncLeavesNoFlagged == [][\A k \in Levels : Sync(k) /\ ~Halt' => lst'[k] = <<>>]_vars
FlushClearsLevel == [][\A k \in Levels : Flush(k) /\ ~Halt' => (\A o \in Outs : ~ent'[k][o].in) /\ lst'[k] = <<>> /\ us'[k] = 0 /\ dc'[k] = 0]_vars
FlushKeepsParentBase == [][\A k \in Levels : (Flush(k) \/ Sync(k)) /\ k > 1 /\ ~Halt' => base' = base]_vars
ResetKeepsLowerLevels == [][Reset /\ NC > 1 /\ ~Halt' => (\A l \in 1..(NC - 1) : ent'[l] = ent[l]) /\ base' = base]_vars
DoubleFlushIdempotent == [][\A k \in Levels : (Flush(k) \/ Sync(k)) /\ ~Halt' /\ lst[k] = <<>> => base' = base /\ (\A l \in 1..(k - 1) : ent'[l] = ent[l])]_vars
SyncFailPreservesBase == [][SyncFail /\ err' = "write" => base' = base]_vars
FlushFailPreservesBase == [][FlushFail /\ err' = "write" => base' = base]_vars
SyncFailDropsFlagged == [][SyncFail /\ err' = "write" /\ lst[1] /= <<>> => lst'[1] = <<>>]_vars
FlushFailKeepsFlagged == [][FlushFail /\ err' = "write" => ent'[1] = ent[1] /\ lst'[1] = lst[1]]_vars
FlushFailNoFatal == [][(FlushFail \/ SyncFail) => err' = "write"]_vars
====
