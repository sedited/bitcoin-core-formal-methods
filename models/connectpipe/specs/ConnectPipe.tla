---------------------------- MODULE ConnectPipe ----------------------------

EXTENDS Naturals, Sequences, FiniteSets, TLC, Util

CONSTANTS Scenario, FW, CW, BatchMax, InjectOn, ExcOn, ExcInCheckOn, ExcInFlushOn, DisconnectOn, FlushOn,
          UncacheOn, SpuriousOn,
          MutNoStopOnReset, MutEarlyTodo, MutNoSwap, MutPeekInserts,
          MutTxsdataFirst, MutEarlyReturn, MaxInject, MutStaleLeak,
          MutNoFilter, MutNoReadyWait, MutNoNotifyMaster, MutBlockFreedEarly, MutDiscSkipOutputs,
          MutNoAtomicClaim, MutNoInputCheck, MutOutpointFilter

None == [op |-> "-", gen |-> "-"]
SpentC == [op |-> "-", gen |-> "spent"]
Absent == [p |-> FALSE, c |-> None, d |-> FALSE, f |-> FALSE]
G == "G"

CB(o) == [cb |-> TRUE, ins |-> <<>>, outs |-> <<o>>]
T(i, o) == [cb |-> FALSE, ins |-> i, outs |-> o]

ScBlocks ==
  CASE Scenario = "basic" ->
         [B1 |-> [p |-> G, txs |-> <<CB("c1"), T(<<"a">>, <<"d">>)>>],
          B2 |-> [p |-> "B1", txs |-> <<CB("c2"), T(<<"d", "b">>, <<"e">>), T(<<"e">>, <<"f">>)>>]]
    [] Scenario = "reorg" ->
         [B1 |-> [p |-> G, txs |-> <<CB("c1"), T(<<"a">>, <<"d">>)>>],
          B2 |-> [p |-> "B1", txs |-> <<CB("c2"), T(<<"d", "b">>, <<"e">>)>>],
          B3 |-> [p |-> "B1", txs |-> <<CB("c3"), T(<<"d", "b">>, <<"e">>), T(<<"e">>, <<"f">>)>>]]
    [] Scenario = "bad" ->
         [B1 |-> [p |-> G, txs |-> <<CB("c1"), T(<<"a">>, <<"d">>)>>],
          B2 |-> [p |-> "B1", txs |-> <<CB("c2"), T(<<"b">>, <<"e">>), T(<<"b">>, <<"f">>)>>],
          B3 |-> [p |-> "B1", txs |-> <<CB("c3"), T(<<"f">>, <<"g">>), T(<<"b">>, <<"f">>)>>],
          B4 |-> [p |-> "B1", txs |-> <<CB("c4"), T(<<"d", "e">>, <<"g">>)>>]]
    [] Scenario = "txidgap" ->
         [B1 |-> [p |-> G, txs |-> <<CB("c1"), T(<<"a">>, <<"d">>), T(<<"b", "d1">>, <<"e">>)>>],
          B2 |-> [p |-> G, txs |-> <<CB("c2"), T(<<"a">>, <<"d">>), T(<<"d", "b">>, <<"e">>)>>]]

TxidOf(o) == IF Scenario = "txidgap" /\ o = "d1" THEN "d" ELSE o

InitOps == {"a", "b"}

Blocks == DOMAIN ScBlocks
Txs(b) == ScBlocks[b].txs
Parent(b) == ScBlocks[b].p
OP == InitOps \cup UNION {UNION {Range(Txs(b)[i].ins) \cup Range(Txs(b)[i].outs) : i \in DOMAIN Txs(b)} : b \in Blocks}

Coin(o, g) == [op |-> o, gen |-> g]
Coins == {Coin(o, g) : o \in OP, g \in Blocks \cup {G}}
Entry == [p : {TRUE}, c : Coins \cup {SpentC}, d : BOOLEAN, f : BOOLEAN]
EmptyCache == [o \in OP |-> Absent]

RECURSIVE CatOuts(_, _)
CatOuts(b, i) == IF i > Len(Txs(b)) THEN <<>> ELSE Txs(b)[i].outs \o CatOuts(b, i + 1)
Bip30Ops(b) == CatOuts(b, 1)

RECURSIVE FetchIns(_, _)
FetchIns(b, i) ==
  IF i > Len(Txs(b)) THEN <<>>
  ELSE LET earlier == UNION {Range(Txs(b)[k].outs) : k \in 1..(i - 1)}
           earlierTxids == {TxidOf(x) : x \in earlier}
           ins == Txs(b)[i].ins
           Keep(o) == IF MutOutpointFilter THEN o \notin earlier ELSE TxidOf(o) \notin earlierTxids
       IN (IF MutNoFilter THEN ins ELSE SelectSeq(ins, Keep)) \o FetchIns(b, i + 1)
FetchList(b) == FetchIns(b, 2)
UseFetch(b) == FW > 0 /\ Len(Txs(b)) > 1 /\ FetchList(b) # <<>>

FailItems(b) ==
  {<<"tx", i>> : i \in 2..Len(Txs(b))}
  \cup UNION {{<<"scr", i, j>> : j \in DOMAIN Txs(b)[i].ins} : i \in 2..Len(Txs(b))}
FailOpts(b) ==
  IF ~InjectOn THEN {{}}
  ELSE {S \in SUBSET FailItems(b) : Cardinality(S) <= MaxInject}

EntCoin(e) == IF e = Absent THEN None ELSE IF e.c = SpentC THEN None ELSE e.c
View(dbm, tipm) == [o \in OP |-> IF tipm[o] # Absent THEN EntCoin(tipm[o]) ELSE dbm[o]]

RECURSIVE SpecTx(_, _, _, _)
SpecTx(b, i, st, inj) ==
  IF i > Len(Txs(b)) \/ ~st.ok THEN st
  ELSE LET tx == Txs(b)[i]
           m == st.m
           insOk == \A j \in DOMAIN tx.ins : m[tx.ins[j]] # None
           bad == <<"tx", i>> \in inj \/ \E j \in DOMAIN tx.ins : <<"scr", i, j>> \in inj
           m1 == [o \in OP |-> IF o \in Range(tx.ins) THEN None ELSE m[o]]
           m2 == [o \in OP |-> IF o \in Range(tx.outs) THEN Coin(o, b) ELSE m1[o]]
       IN IF tx.cb THEN SpecTx(b, i + 1, [ok |-> TRUE, m |-> m2], inj)
          ELSE IF ~insOk \/ bad THEN [ok |-> FALSE, m |-> m]
          ELSE SpecTx(b, i + 1, [ok |-> TRUE, m |-> m2], inj)
SpecRun(b, pre, inj) ==
  LET bip30ok == \A o \in Range(Bip30Ops(b)) : pre[o] = None
      r == SpecTx(b, 1, [ok |-> TRUE, m |-> pre], inj)
  IN [ok |-> bip30ok /\ r.ok, m |-> r.m]

VARIABLES
  db, tip, utxo, stack, tipB, invalid, undo,
  pc, cur, inj, inv, k, i, j, pre, tip0, uacc, succ, nadd, exc,
  ov, inp, rdy, fco, head, tail, tasks, tidx, tgen,
  cq, todo, res, ws, wb, wn, wloc, wdo, ms, mb, mn, mloc, mdo, mres, ctl,
  blk, txsd, gen,
  vw, dI, dPh, dJ, dClean,
  err, uo

vars == <<db, tip, utxo, stack, tipB, invalid, undo, pc, cur, inj, inv, k, i, j, pre, tip0, uacc, succ,
          nadd, exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, cq, todo, res, ws, wb, wn, wloc,
          wdo, ms, mb, mn, mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean, err, uo>>

CoinsErr ==
  IF "FreshMisapplied" \in err THEN "fresh"
  ELSE IF "OverwriteUnspent" \in err THEN "overwrite"
  ELSE IF "BaseReadWrong" \in err THEN "read"
  ELSE "none"

CCF == INSTANCE CoinsCache_If WITH
  Outs <- OP,
  Vals <- Coins,
  EmptyCoin <- None,
  absView <- View(db, tip),
  absBase <- db,
  absErr <- CoinsErr

BWEntry(ce, pe) ==
  LET m == CCF!Merge(ce # Absent, ce.d, ce.f, ce.c = SpentC, pe # Absent, pe.f, pe.c = SpentC)
  IN CASE m.act = "noop" -> [e |-> pe, err |-> FALSE]
       [] m.act = "err_fresh" -> [e |-> pe, err |-> TRUE]
       [] m.act = "erase" -> [e |-> Absent, err |-> FALSE]
       [] OTHER -> [e |-> [p |-> TRUE, c |-> ce.c, d |-> m.d, f |-> m.f], err |-> FALSE]
BatchWrite(child, parent) == [o \in OP |-> BWEntry(child[o], parent[o]).e]
BatchErr(child, parent) == \E o \in OP : BWEntry(child[o], parent[o]).err

AddE(e, c, po) == [p |-> TRUE, c |-> c, d |-> TRUE, f |-> CCF!FreshOnAdd(e # Absent, e.d, e.f, po)]
AddErr(e, po) == CCF!AddOverwriteErr(e # Absent, e.c = SpentC, po)

SpendE(e) ==
  LET sp == CCF!Spend(e.f)
  IN IF sp.erase THEN Absent ELSE [p |-> TRUE, c |-> SpentC, d |-> sp.d, f |-> sp.f]

TipPeek(tipm, dbm, o) == CCF!ViewAt(tipm[o] # Absent, EntCoin(tipm[o]), dbm[o])

Tasks == 1..FW
Workers == 1..CW
Chk(b, g, x, y) == [b |-> b, g |-> g, i |-> x, j |-> y]
Bad(c) == <<"scr", c.i, c.j>> \in inj

Init ==
  /\ db = [o \in OP |-> IF o \in InitOps THEN Coin(o, G) ELSE None]
  /\ uo = "none"
  /\ tip = EmptyCache
  /\ utxo = [o \in OP |-> IF o \in InitOps THEN Coin(o, G) ELSE None]
  /\ stack = <<>> /\ tipB = G /\ invalid = {} /\ undo = [b \in Blocks |-> <<>>]
  /\ pc = "idle" /\ cur = G /\ inj = {} /\ inv = FALSE /\ k = 1 /\ i = 1 /\ j = 1
  /\ pre = utxo /\ tip0 = EmptyCache /\ uacc = <<>> /\ succ = FALSE /\ nadd = 0 /\ exc = FALSE
  /\ ov = EmptyCache /\ inp = <<>> /\ rdy = <<>> /\ fco = <<>> /\ head = 0 /\ tail = 0
  /\ tasks = [t \in Tasks |-> "none"] /\ tidx = [t \in Tasks |-> 0] /\ tgen = [t \in Tasks |-> 0]
  /\ cq = <<>> /\ todo = 0 /\ res = FALSE
  /\ ws = [w \in Workers |-> "loop"] /\ wb = [w \in Workers |-> <<>>] /\ wn = [w \in Workers |-> 0]
  /\ wloc = [w \in Workers |-> FALSE] /\ wdo = [w \in Workers |-> FALSE]
  /\ ms = "off" /\ mb = <<>> /\ mn = 0 /\ mloc = FALSE /\ mdo = FALSE /\ mres = FALSE /\ ctl = FALSE
  /\ blk = FALSE /\ txsd = FALSE /\ gen = 0
  /\ vw = EmptyCache /\ dI = 0 /\ dPh = "out" /\ dJ = 0 /\ dClean = TRUE
  /\ err = {}

FlagErr(cond, name) == err \cup Flag(cond, name)
NoFetchRunning == \A t \in Tasks : tasks[t] \in {"none", "done"}

Begin(b) ==
  /\ pc = "idle" /\ Parent(b) = tipB /\ b \notin invalid
  /\ \E x \in FailOpts(b) : inj' = x
  /\ cur' = b /\ blk' = TRUE /\ gen' = 1 - gen
  /\ LET L == IF UseFetch(b) THEN FetchList(b) ELSE <<>>
     IN /\ inp' = L /\ rdy' = [n \in DOMAIN L |-> FALSE] /\ fco' = [n \in DOMAIN L |-> None]
        /\ tasks' = [t \in Tasks |-> IF UseFetch(b) THEN "queued" ELSE "none"]
        /\ tgen' = [t \in Tasks |-> 1 - gen]
  /\ pre' = View(db, tip) /\ tip0' = tip
  /\ inv' = FALSE /\ exc' = FALSE /\ k' = 1 /\ i' = 1 /\ j' = 1 /\ uacc' = [n \in DOMAIN Txs(b) |-> <<>>]
  /\ pc' = "bip30"
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, succ, nadd, ov, head, tail, tidx, cq, todo,
                 res, ws, wb, wn, wloc, wdo, ms, mb, mn, mloc, mdo, mres, ctl, txsd, vw, dI, dPh, dJ,
                 dClean, err>>

InOv(o) == ov[o] # Absent
Match(o) == tail < Len(inp) /\ inp[tail + 1] = o
LookupEnabled(o) == IF InOv(o) \/ ~Match(o) \/ MutNoReadyWait THEN TRUE ELSE rdy[tail + 1]
LookupVal(o) == IF InOv(o) THEN EntCoin(ov[o]) ELSE IF Match(o) THEN fco[tail + 1] ELSE TipPeek(tip, db, o)
LookupEffects(o) ==
  /\ ov' = IF ~InOv(o) /\ LookupVal(o) # None
           THEN [ov EXCEPT ![o] = [p |-> TRUE, c |-> LookupVal(o), d |-> FALSE, f |-> FALSE]] ELSE ov
  /\ tail' = IF ~InOv(o) /\ Match(o) THEN tail + 1 ELSE tail
  /\ tip' = IF MutPeekInserts /\ ~InOv(o) /\ ~Match(o) /\ tip[o] = Absent /\ db[o] # None
            THEN [tip EXCEPT ![o] = [p |-> TRUE, c |-> db[o], d |-> FALSE, f |-> FALSE]] ELSE tip
LookupErr(o) ==
  LET e1 == FlagErr(~InOv(o) /\ LookupVal(o) # pre[o], "BaseReadWrong")
      e2 == IF ~InOv(o) /\ Match(o) THEN e1 \cup (IF blk THEN {} ELSE {"InputsAfterBlock"}) ELSE e1
      e3 == IF MutPeekInserts /\ ~InOv(o) /\ ~Match(o) /\ tip[o] = Absent /\ db[o] # None /\ ~NoFetchRunning
            THEN e2 \cup {"TipWriteDuringFetch"} ELSE e2
  IN e3

Bip30Step ==
  /\ pc = "bip30"
  /\ IF k > Len(Bip30Ops(cur))
     THEN /\ pc' = "decl"
          /\ UNCHANGED <<uo, ov, tail, tip, inv, k, err>>
     ELSE LET o == Bip30Ops(cur)[k] IN
          /\ LookupEnabled(o) /\ LookupEffects(o)
          /\ inv' = (inv \/ LookupVal(o) # None) /\ k' = k + 1 /\ err' = LookupErr(o)
          /\ UNCHANGED pc
  /\ UNCHANGED <<uo, db, utxo, stack, tipB, invalid, undo, cur, inj, i, j, pre, tip0, uacc, succ, nadd, exc,
                 inp, rdy, fco, head, tasks, tidx, tgen, cq, todo, res, ws, wb, wn, wloc, wdo, ms, mb, mn,
                 mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean>>

Decl ==
  /\ pc = "decl"
  /\ txsd' = TRUE /\ ctl' = (CW > 0) /\ pc' = "tx"
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, cur, inj, inv, k, i, j, pre, tip0, uacc, succ,
                 nadd, exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, cq, todo, res, ws, wb, wn,
                 wloc, wdo, ms, mb, mn, mloc, mdo, mres, blk, gen, vw, dI, dPh, dJ, dClean, err>>

TxStep ==
  /\ pc = "tx"
  /\ pc' = IF inv \/ i > Len(Txs(cur)) THEN "end" ELSE IF Txs(cur)[i].cb THEN "upd" ELSE "in"
  /\ j' = 1
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, cur, inj, inv, k, i, pre, tip0, uacc, succ,
                 nadd, exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, cq, todo, res, ws, wb, wn,
                 wloc, wdo, ms, mb, mn, mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean, err>>

FailExit ==
  IF MutEarlyReturn
  THEN /\ pc' = "ret" /\ ms' = (IF ctl THEN "loop" ELSE ms) /\ mn' = 0 /\ mloc' = FALSE /\ mb' = <<>>
       /\ txsd' = (IF MutTxsdataFirst THEN FALSE ELSE txsd)
  ELSE pc' = "end" /\ UNCHANGED <<uo, ms, mn, mloc, mb, txsd>>
NoExit == UNCHANGED <<uo, ms, mn, mloc, mb, txsd>>

InStep ==
  /\ pc = "in"
  /\ LET ins == Txs(cur)[i].ins IN
     IF j > Len(ins)
     THEN /\ IF <<"tx", i>> \in inj THEN inv' = TRUE /\ FailExit ELSE pc' = "scr" /\ UNCHANGED inv /\ NoExit
          /\ UNCHANGED <<uo, ov, tail, tip, j, err>>
     ELSE LET o == ins[j] IN
          /\ LookupEnabled(o) /\ LookupEffects(o) /\ err' = LookupErr(o)
          /\ IF LookupVal(o) = None /\ ~MutNoInputCheck THEN inv' = TRUE /\ FailExit /\ UNCHANGED j
             ELSE j' = j + 1 /\ UNCHANGED <<uo, inv, pc>> /\ NoExit
  /\ UNCHANGED <<uo, db, utxo, stack, tipB, invalid, undo, cur, inj, k, i, pre, tip0, uacc, succ, nadd, exc,
                 inp, rdy, fco, head, tasks, tidx, tgen, cq, todo, res, ws, wb, wn, wloc, wdo,
                 mdo, mres, ctl, blk, gen, vw, dI, dPh, dJ, dClean>>

TxChecks == [n \in DOMAIN Txs(cur)[i].ins |-> Chk(cur, gen, i, n)]
ScrStep ==
  /\ pc = "scr"
  /\ IF CW = 0
     THEN /\ IF \E n \in DOMAIN TxChecks : Bad(TxChecks[n]) THEN inv' = TRUE /\ pc' = "end"
             ELSE pc' = "upd" /\ UNCHANGED inv
          /\ UNCHANGED <<uo, cq, todo, nadd>>
     ELSE /\ cq' = cq \o TxChecks /\ todo' = todo + Len(TxChecks) /\ nadd' = Len(TxChecks)
          /\ pc' = "notify" /\ UNCHANGED inv
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, cur, inj, k, i, j, pre, tip0, uacc, succ, exc,
                 ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, res, ws, wb, wn, wloc, wdo, ms, mb, mn,
                 mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean, err>>

Waiting == {w \in Workers : ws[w] = "wait"}
NotifyStep ==
  /\ pc = "notify"
  /\ IF nadd = 1 /\ Waiting # {}
     THEN \E w \in Waiting : ws' = [ws EXCEPT ![w] = "woken"]
     ELSE ws' = [w \in Workers |-> IF ws[w] = "wait" THEN "woken" ELSE ws[w]]
  /\ pc' = "upd"
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, cur, inj, inv, k, i, j, pre, tip0, uacc, succ,
                 nadd, exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, cq, todo, res, wb, wn, wloc,
                 wdo, ms, mb, mn, mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean, err>>

UpdStep ==
  /\ pc = "upd"
  /\ LET tx == Txs(cur)[i]
         ov1 == [o \in OP |-> IF ~tx.cb /\ o \in Range(tx.ins) /\ ov[o] # Absent THEN SpendE(ov[o]) ELSE ov[o]]
         missing == ~tx.cb /\ \E o \in Range(tx.ins) : ov[o] = Absent \/ ov[o].c = SpentC
         ov2 == [o \in OP |-> IF o \in Range(tx.outs) THEN AddE(ov1[o], Coin(o, cur), tx.cb) ELSE ov1[o]]
         ow == \E o \in Range(tx.outs) : AddErr(ov1[o], tx.cb)
     IN /\ ov' = ov2
        /\ uacc' = IF tx.cb THEN uacc ELSE [uacc EXCEPT ![i] = [n \in DOMAIN tx.ins |-> ov[tx.ins[n]].c]]
        /\ err' = FlagErr(missing, "SpendMissing") \cup (IF ow THEN {"OverwriteUnspent"} ELSE {})
  /\ i' = i + 1 /\ pc' = "tx"
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, cur, inj, inv, k, j, pre, tip0, succ, nadd, exc,
                 inp, rdy, fco, head, tail, tasks, tidx, tgen, cq, todo, res, ws, wb, wn, wloc, wdo, ms, mb,
                 mn, mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean>>

EndStep ==
  /\ pc = "end"
  /\ IF ctl THEN /\ pc' = "cmpl" /\ ms' = "loop" /\ mn' = 0 /\ mloc' = FALSE /\ mb' = <<>>
     ELSE /\ pc' = "ret" /\ UNCHANGED <<uo, ms, mn, mloc, mb>>
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, cur, inj, inv, k, i, j, pre, tip0, uacc, succ,
                 nadd, exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, cq, todo, res, ws, wb, wn,
                 wloc, wdo, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean, err>>

RetStep ==
  /\ pc = "ret" /\ ms = "off"
  /\ inv' = (inv \/ mres)
  /\ txsd' = FALSE /\ ctl' = FALSE
  /\ blk' = (blk /\ ~MutBlockFreedEarly)
  /\ succ' = (~exc /\ ~(inv \/ mres))
  /\ IF exc THEN UNCHANGED <<uo, invalid, undo, err>>
     ELSE /\ err' = FlagErr((~(inv \/ mres)) # SpecRun(cur, pre, inj).ok, "DecisionWrong")
          /\ IF inv \/ mres THEN invalid' = invalid \cup {cur} /\ UNCHANGED undo
             ELSE undo' = [undo EXCEPT ![cur] = uacc] /\ UNCHANGED invalid
  /\ pc' = "stop1"
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, cur, inj, k, i, j, pre, tip0, uacc, nadd, exc, ov, inp, rdy,
                 fco, head, tail, tasks, tidx, tgen, cq, todo, res, ws, wb, wn, wloc, wdo, ms, mb, mn, mloc,
                 mdo, mres, gen, vw, dI, dPh, dJ, dClean>>

Stop1 ==
  /\ pc = "stop1"
  /\ head' = IF \E t \in Tasks : tasks[t] # "none" THEN Len(inp) ELSE head
  /\ pc' = "stop2"
  /\ err' = FlagErr(succ /\ tail # Len(inp), "AssumeAllInputsConsumed")
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, cur, inj, inv, k, i, j, pre, tip0, uacc, succ,
                 nadd, exc, ov, inp, rdy, fco, tail, tasks, tidx, tgen, cq, todo, res, ws, wb, wn, wloc, wdo,
                 ms, mb, mn, mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean>>

Stop2 ==
  /\ pc = "stop2"
  /\ (NoFetchRunning \/ (MutNoStopOnReset /\ ~succ))
  /\ inp' = <<>> /\ rdy' = <<>> /\ fco' = <<>> /\ head' = 0 /\ tail' = 0
  /\ tasks' = IF NoFetchRunning THEN [t \in Tasks |-> "none"] ELSE tasks
  /\ IF succ
     THEN /\ tip' = BatchWrite(ov, tip)
          /\ utxo' = SpecRun(cur, pre, inj).m
          /\ stack' = Append(stack, utxo) /\ tipB' = cur
          /\ err' = FlagErr(BatchErr(ov, tip), "FreshMisapplied")
                    \cup (IF NoFetchRunning THEN {} ELSE {"TipWriteDuringFetch"})
     ELSE /\ UNCHANGED <<uo, tip, utxo, stack, tipB>>
          /\ err' = FlagErr(tip # tip0, "TipPolluted")
  /\ ov' = EmptyCache /\ blk' = FALSE /\ pc' = "idle"
  /\ UNCHANGED <<uo, db, invalid, undo, cur, inj, inv, k, i, j, pre, tip0, uacc, succ, nadd, exc, tidx, tgen,
                 cq, todo, res, ws, wb, wn, wloc, wdo, ms, mb, mn, mloc, mdo, mres, ctl, txsd, gen, vw, dI,
                 dPh, dJ, dClean>>

Throw ==
  /\ ExcOn /\ pc \in {"bip30", "tx", "in", "scr", "upd", "end"} /\ ~exc
  /\ exc' = TRUE
  /\ txsd' = IF MutTxsdataFirst THEN FALSE ELSE txsd
  /\ IF ctl /\ ms = "off"
     THEN /\ pc' = "ret" /\ ms' = "loop" /\ mn' = 0 /\ mloc' = FALSE /\ mb' = <<>>
     ELSE /\ pc' = "ret" /\ UNCHANGED <<uo, ms, mn, mloc, mb>>
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, cur, inj, inv, k, i, j, pre, tip0, uacc, succ,
                 nadd, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, cq, todo, res, ws, wb, wn, wloc,
                 wdo, mdo, mres, ctl, blk, gen, vw, dI, dPh, dJ, dClean, err>>

ThrowInCheck ==
  /\ ExcInCheckOn /\ pc = "cmpl" /\ ms = "exec" /\ mdo /\ ~exc
  /\ exc' = TRUE /\ mb' = <<>> /\ ms' = "loop" /\ mn' = 0 /\ mloc' = FALSE /\ pc' = "ret"
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, cur, inj, inv, k, i, j, pre, tip0, uacc, succ,
                 nadd, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, cq, todo, res, ws, wb, wn, wloc,
                 wdo, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean, err>>

ThrowInFlush ==
  /\ ExcInFlushOn /\ pc = "stop2" /\ succ /\ NoFetchRunning
  /\ \E S \in SUBSET OP :
       tip' = [o \in OP |-> IF o \in S THEN BatchWrite(ov, tip)[o] ELSE tip[o]]
  /\ inp' = <<>> /\ rdy' = <<>> /\ fco' = <<>> /\ head' = 0 /\ tail' = 0
  /\ tasks' = [t \in Tasks |-> "none"] /\ ov' = EmptyCache /\ blk' = FALSE /\ exc' = TRUE /\ pc' = "idle"
  /\ UNCHANGED <<uo, db, utxo, stack, tipB, invalid, undo, cur, inj, inv, k, i, j, pre, tip0, uacc, succ, nadd,
                 tidx, tgen, cq, todo, res, ws, wb, wn, wloc, wdo, ms, mb, mn, mloc, mdo, mres, ctl, txsd,
                 gen, vw, dI, dPh, dJ, dClean, err>>

TStart(t) ==
  /\ tasks[t] = "queued" /\ tasks' = [tasks EXCEPT ![t] = "idle"]
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, pc, cur, inj, inv, k, i, j, pre, tip0, uacc,
                 succ, nadd, exc, ov, inp, rdy, fco, head, tail, tidx, tgen, cq, todo, res, ws, wb, wn, wloc,
                 wdo, ms, mb, mn, mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean, err>>

TClaim(t) ==
  /\ tasks[t] = "idle"
  /\ IF head < Len(inp)
     THEN /\ tasks' = [tasks EXCEPT ![t] = "claim"] /\ tidx' = [tidx EXCEPT ![t] = head + 1]
          /\ (head' = head + 1 \/ (MutNoAtomicClaim /\ head' = head))
     ELSE tasks' = [tasks EXCEPT ![t] = "done"] /\ UNCHANGED <<uo, tidx, head>>
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, pc, cur, inj, inv, k, i, j, pre, tip0, uacc,
                 succ, nadd, exc, ov, inp, rdy, fco, tail, tgen, cq, todo, res, ws, wb, wn, wloc, wdo, ms, mb,
                 mn, mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean, err>>

TFetch(t) ==
  /\ tasks[t] = "claim"
  /\ LET n == tidx[t] IN
     IF n \in DOMAIN inp
     THEN /\ fco' = [fco EXCEPT ![n] = TipPeek(tip, db, inp[n])]
          /\ rdy' = [rdy EXCEPT ![n] = TRUE]
          /\ err' = FlagErr(rdy[n], "ReadyTwice") \cup (IF blk /\ tgen[t] = gen THEN {} ELSE {"FetchAfterBlock"})
     ELSE /\ err' = err \cup {"FetchAfterBlock"} /\ UNCHANGED <<uo, fco, rdy>>
  /\ tasks' = [tasks EXCEPT ![t] = "idle"]
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, pc, cur, inj, inv, k, i, j, pre, tip0, uacc,
                 succ, nadd, exc, ov, inp, head, tail, tidx, tgen, cq, todo, res, ws, wb, wn, wloc, wdo, ms,
                 mb, mn, mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean>>

TakeBatch(n, r) == [b |-> SubSeq(cq, Len(cq) - n + 1, Len(cq)), rest |-> SubSeq(cq, 1, Len(cq) - n), dw |-> ~r]
EvalLocal(batch, dw, old) ==
  IF dw THEN (\E x \in DOMAIN batch : Bad(batch[x])) \/ (MutStaleLeak /\ old) ELSE old

WLoop(w) ==
  /\ ws[w] = "loop"
  /\ LET swap == wn[w] > 0 /\ wloc[w] /\ ~res /\ ~MutNoSwap
         r1 == res \/ swap
         t1 == IF MutEarlyTodo THEN todo ELSE todo - wn[w]
         Wake(tf, dec) == IF dec /\ tf = 0 /\ ms = "wait" /\ ~MutNoNotifyMaster THEN "woken" ELSE ms
     IN /\ wloc' = [wloc EXCEPT ![w] = IF swap THEN FALSE ELSE wloc[w]]
        /\ res' = r1
        /\ IF cq = <<>>
           THEN /\ ws' = [ws EXCEPT ![w] = "wait"] /\ wn' = [wn EXCEPT ![w] = 0]
                /\ todo' = t1 /\ ms' = Wake(t1, ~MutEarlyTodo /\ wn[w] > 0)
                /\ UNCHANGED <<uo, cq, wb, wdo>>
           ELSE \E n \in 1..Min(BatchMax, Len(cq)) :
                  LET tb == TakeBatch(n, r1)
                      tf == IF MutEarlyTodo THEN t1 - n ELSE t1
                  IN /\ wb' = [wb EXCEPT ![w] = tb.b] /\ cq' = tb.rest /\ wn' = [wn EXCEPT ![w] = n]
                     /\ wdo' = [wdo EXCEPT ![w] = tb.dw] /\ ws' = [ws EXCEPT ![w] = "exec"]
                     /\ todo' = tf /\ ms' = Wake(tf, MutEarlyTodo \/ wn[w] > 0)
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, pc, cur, inj, inv, k, i, j, pre, tip0, uacc,
                 succ, nadd, exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, mb, mn, mloc, mdo, mres,
                 ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean, err>>

WWoken(w) ==
  /\ ws[w] = "woken"
  /\ IF cq = <<>>
     THEN ws' = [ws EXCEPT ![w] = "wait"] /\ UNCHANGED <<uo, cq, wb, wn, wdo, todo, ms>>
     ELSE \E n \in 1..Min(BatchMax, Len(cq)) :
            LET tb == TakeBatch(n, res)
                tf == IF MutEarlyTodo THEN todo - n ELSE todo
            IN /\ wb' = [wb EXCEPT ![w] = tb.b] /\ cq' = tb.rest /\ wn' = [wn EXCEPT ![w] = n]
               /\ wdo' = [wdo EXCEPT ![w] = tb.dw] /\ ws' = [ws EXCEPT ![w] = "exec"]
               /\ todo' = tf
               /\ ms' = IF MutEarlyTodo /\ tf = 0 /\ ms = "wait" THEN "woken" ELSE ms
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, pc, cur, inj, inv, k, i, j, pre, tip0, uacc,
                 succ, nadd, exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, res, wloc, mb, mn,
                 mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean, err>>

LiveCheck(c) == blk /\ txsd /\ c.g = gen /\ c.b = cur
WExec(w) ==
  /\ ws[w] = "exec"
  /\ wloc' = [wloc EXCEPT ![w] = EvalLocal(wb[w], wdo[w], wloc[w])]
  /\ err' = IF wdo[w] /\ \E x \in DOMAIN wb[w] : ~LiveCheck(wb[w][x]) THEN err \cup {"CheckAfterLifetime"} ELSE err
  /\ wb' = [wb EXCEPT ![w] = <<>>] /\ ws' = [ws EXCEPT ![w] = "loop"]
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, pc, cur, inj, inv, k, i, j, pre, tip0, uacc,
                 succ, nadd, exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, cq, todo, res, wn, wdo, ms,
                 mb, mn, mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean>>

Spurious(w) ==
  /\ SpuriousOn /\ ws[w] = "wait" /\ ws' = [ws EXCEPT ![w] = "woken"]
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, pc, cur, inj, inv, k, i, j, pre, tip0, uacc,
                 succ, nadd, exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, cq, todo, res, wb, wn, wloc,
                 wdo, ms, mb, mn, mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean, err>>

MaybeReturn(r1, t1) ==
  IF t1 = 0
  THEN /\ ms' = "off" /\ mres' = r1 /\ res' = FALSE /\ mn' = 0
       /\ pc' = IF pc = "cmpl" THEN "ret" ELSE pc
  ELSE /\ ms' = "wait" /\ mn' = 0 /\ res' = r1 /\ UNCHANGED <<uo, mres, pc>>
MLoop ==
  /\ ms = "loop"
  /\ LET swap == mn > 0 /\ mloc /\ ~res /\ ~MutNoSwap
         r1 == res \/ swap
         t1 == IF MutEarlyTodo THEN todo ELSE todo - mn
     IN /\ mloc' = IF swap THEN FALSE ELSE mloc
        /\ IF cq = <<>>
           THEN /\ MaybeReturn(r1, t1) /\ todo' = t1 /\ UNCHANGED <<uo, cq, mb, mdo>>
           ELSE \E n \in 1..Min(BatchMax, Len(cq)) :
                  LET tb == TakeBatch(n, r1) IN
                  /\ mb' = tb.b /\ cq' = tb.rest /\ mn' = n /\ mdo' = tb.dw /\ ms' = "exec"
                  /\ res' = r1 /\ todo' = IF MutEarlyTodo THEN t1 - n ELSE t1
                  /\ UNCHANGED <<uo, mres, pc>>
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, cur, inj, inv, k, i, j, pre, tip0, uacc, succ,
                 nadd, exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, ws, wb, wn, wloc, wdo, ctl, blk,
                 txsd, gen, vw, dI, dPh, dJ, dClean, err>>

MWoken ==
  /\ ms = "woken"
  /\ IF cq = <<>>
     THEN /\ MaybeReturn(res, todo) /\ UNCHANGED <<uo, cq, mb, mdo, todo, mloc>>
     ELSE \E n \in 1..Min(BatchMax, Len(cq)) :
            LET tb == TakeBatch(n, res) IN
            /\ mb' = tb.b /\ cq' = tb.rest /\ mn' = n /\ mdo' = tb.dw /\ ms' = "exec"
            /\ todo' = IF MutEarlyTodo THEN todo - n ELSE todo
            /\ UNCHANGED <<uo, mres, pc, res, mloc>>
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, cur, inj, inv, k, i, j, pre, tip0, uacc, succ,
                 nadd, exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, ws, wb, wn, wloc, wdo, ctl, blk,
                 txsd, gen, vw, dI, dPh, dJ, dClean, err>>

MExec ==
  /\ ms = "exec"
  /\ mloc' = EvalLocal(mb, mdo, mloc)
  /\ err' = IF mdo /\ \E x \in DOMAIN mb : ~LiveCheck(mb[x]) THEN err \cup {"CheckAfterLifetime"} ELSE err
  /\ mb' = <<>> /\ ms' = "loop"
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, pc, cur, inj, inv, k, i, j, pre, tip0, uacc,
                 succ, nadd, exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, cq, todo, res, ws, wb, wn,
                 wloc, wdo, mn, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean>>

MSpurious ==
  /\ SpuriousOn /\ ms = "wait" /\ ms' = "woken"
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, pc, cur, inj, inv, k, i, j, pre, tip0, uacc,
                 succ, nadd, exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, cq, todo, res, ws, wb, wn,
                 wloc, wdo, mb, mn, mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean, err>>

PlainFetch(o) ==
  IF vw[o] # Absent THEN [vw |-> vw, tip |-> tip, e |-> vw[o]]
  ELSE IF tip[o] # Absent THEN
         IF tip[o].c = SpentC THEN [vw |-> vw, tip |-> tip, e |-> Absent]
         ELSE LET ne == [p |-> TRUE, c |-> tip[o].c, d |-> FALSE, f |-> FALSE]
              IN [vw |-> [vw EXCEPT ![o] = ne], tip |-> tip, e |-> ne]
  ELSE IF db[o] # None THEN
         LET ne == [p |-> TRUE, c |-> db[o], d |-> FALSE, f |-> FALSE]
         IN [vw |-> [vw EXCEPT ![o] = ne], tip |-> [tip EXCEPT ![o] = ne], e |-> ne]
  ELSE [vw |-> vw, tip |-> tip, e |-> Absent]

DiscBegin ==
  /\ DisconnectOn /\ pc = "idle" /\ tipB # G
  /\ cur' = tipB /\ dI' = Len(Txs(tipB)) /\ dPh' = "out" /\ dJ' = 1 /\ dClean' = TRUE /\ pc' = "disc"
  /\ UNCHANGED <<uo, db, tip, utxo, stack, tipB, invalid, undo, inj, inv, k, i, j, pre, tip0, uacc, succ, nadd,
                 exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, cq, todo, res, ws, wb, wn, wloc, wdo,
                 ms, mb, mn, mloc, mdo, mres, ctl, blk, txsd, gen, vw, err>>

DiscStep ==
  /\ pc = "disc"
  /\ LET tx == Txs(cur)[dI] IN
     IF dPh = "out"
     THEN IF dJ > Len(tx.outs) \/ MutDiscSkipOutputs
          THEN /\ IF dI > 1 THEN dPh' = "in" /\ dJ' = Len(tx.ins) /\ UNCHANGED dI
                  ELSE dPh' = "fin" /\ UNCHANGED <<uo, dI, dJ>>
               /\ UNCHANGED <<uo, vw, tip, dClean>>
          ELSE LET o == tx.outs[dJ]
                   pf == PlainFetch(o)
                   okc == pf.e # Absent /\ pf.e.c = Coin(o, cur)
               IN /\ vw' = IF pf.e # Absent THEN [pf.vw EXCEPT ![o] = SpendE(pf.e)] ELSE pf.vw
                  /\ tip' = pf.tip /\ dClean' = (dClean /\ okc) /\ dJ' = dJ + 1
                  /\ UNCHANGED <<uo, dI, dPh>>
     ELSE IF dPh = "in"
     THEN IF dJ = 0
          THEN /\ dI' = dI - 1 /\ dPh' = "out" /\ dJ' = 1 /\ UNCHANGED <<uo, vw, tip, dClean>>
          ELSE LET o == tx.ins[dJ]
                   pf == PlainFetch(o)
                   have == pf.e # Absent /\ pf.e.c # SpentC
                   u == undo[cur][dI][dJ]
               IN /\ vw' = [pf.vw EXCEPT ![o] = AddE(pf.vw[o], u, have)]
                  /\ tip' = pf.tip /\ dClean' = (dClean /\ ~have) /\ dJ' = dJ - 1
                  /\ UNCHANGED <<uo, dI, dPh>>
     ELSE /\ IF dClean
             THEN /\ tip' = BatchWrite(vw, tip)
                  /\ utxo' = stack[Len(stack)] /\ stack' = SubSeq(stack, 1, Len(stack) - 1)
                  /\ tipB' = Parent(cur)
             ELSE UNCHANGED <<tip, utxo, stack, tipB>>
          /\ vw' = EmptyCache /\ pc' = "idle"
          /\ UNCHANGED <<uo, dI, dPh, dJ, dClean>>
  /\ err' = IF dPh = "fin" THEN FlagErr(~dClean, "DisconnectUnclean") \cup
                                   (IF dClean /\ BatchErr(vw, tip) THEN {"FreshMisapplied"} ELSE {})
            ELSE err
  /\ (dPh # "fin" => UNCHANGED <<uo, utxo, stack, tipB, pc>>)
  /\ UNCHANGED <<uo, db, invalid, undo, cur, inj, inv, k, i, j, pre, tip0, uacc, succ, nadd, exc, ov, inp, rdy,
                 fco, head, tail, tasks, tidx, tgen, cq, todo, res, ws, wb, wn, wloc, wdo, ms, mb, mn, mloc,
                 mdo, mres, ctl, blk, txsd, gen>>

Flush ==
  /\ FlushOn /\ pc = "idle"
  /\ db' = [o \in OP |-> IF tip[o] # Absent /\ tip[o].d THEN EntCoin(tip[o]) ELSE db[o]]
  /\ tip' = EmptyCache
  /\ err' = FlagErr(~NoFetchRunning, "TipWriteDuringFetch")
  /\ UNCHANGED <<uo, utxo, stack, tipB, invalid, undo, pc, cur, inj, inv, k, i, j, pre, tip0, uacc, succ, nadd,
                 exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, cq, todo, res, ws, wb, wn, wloc, wdo,
                 ms, mb, mn, mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean>>

Sync ==
  /\ FlushOn /\ pc = "idle"
  /\ db' = [o \in OP |-> IF tip[o] # Absent /\ tip[o].d THEN EntCoin(tip[o]) ELSE db[o]]
  /\ tip' = [o \in OP |-> LET sc == CCF!SyncClean(tip[o] # Absent, tip[o].c = SpentC)
                          IN IF sc.erase THEN Absent
                             ELSE [p |-> TRUE, c |-> tip[o].c, d |-> sc.d, f |-> sc.f]]
  /\ err' = FlagErr(~NoFetchRunning, "TipWriteDuringFetch")
  /\ UNCHANGED <<uo, utxo, stack, tipB, invalid, undo, pc, cur, inj, inv, k, i, j, pre, tip0, uacc, succ, nadd,
                 exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, cq, todo, res, ws, wb, wn, wloc, wdo,
                 ms, mb, mn, mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean>>

Uncache(o) ==
  /\ UncacheOn /\ pc = "idle" /\ tip[o] # Absent
  /\ tip' = IF CCF!UncacheOk(TRUE, tip[o].d, tip[o].f) THEN [tip EXCEPT ![o] = Absent] ELSE tip
  /\ uo' = o
  /\ err' = FlagErr(~NoFetchRunning, "TipWriteDuringFetch")
  /\ UNCHANGED <<db, utxo, stack, tipB, invalid, undo, pc, cur, inj, inv, k, i, j, pre, tip0, uacc, succ,
                 nadd, exc, ov, inp, rdy, fco, head, tail, tasks, tidx, tgen, cq, todo, res, ws, wb, wn, wloc,
                 wdo, ms, mb, mn, mloc, mdo, mres, ctl, blk, txsd, gen, vw, dI, dPh, dJ, dClean>>

Rest == pc = "idle" /\ UNCHANGED vars

Next ==
  \/ \E b \in Blocks : Begin(b)
  \/ Bip30Step \/ Decl \/ TxStep \/ InStep \/ ScrStep \/ NotifyStep \/ UpdStep \/ EndStep \/ RetStep
  \/ Stop1 \/ Stop2 \/ Throw \/ ThrowInCheck \/ ThrowInFlush
  \/ \E t \in Tasks : TStart(t) \/ TClaim(t) \/ TFetch(t)
  \/ \E w \in Workers : WLoop(w) \/ WWoken(w) \/ WExec(w) \/ Spurious(w)
  \/ MLoop \/ MWoken \/ MExec \/ MSpurious
  \/ DiscBegin \/ DiscStep
  \/ Flush \/ Sync
  \/ \E o \in OP : Uncache(o)
  \/ Rest

Spec == Init /\ [][Next]_vars

LiveSpec ==
  /\ Spec
  /\ WF_vars(Bip30Step)
  /\ WF_vars(Decl)
  /\ WF_vars(TxStep)
  /\ WF_vars(InStep)
  /\ WF_vars(ScrStep)
  /\ WF_vars(NotifyStep)
  /\ WF_vars(UpdStep)
  /\ WF_vars(EndStep)
  /\ WF_vars(RetStep)
  /\ WF_vars(Stop1)
  /\ WF_vars(Stop2)
  /\ WF_vars(DiscStep)
  /\ \A t \in Tasks : WF_vars(TStart(t)) /\ WF_vars(TClaim(t)) /\ WF_vars(TFetch(t))
  /\ \A w \in Workers : WF_vars(WLoop(w)) /\ WF_vars(WWoken(w)) /\ WF_vars(WExec(w))
  /\ WF_vars(MLoop)
  /\ WF_vars(MWoken)
  /\ WF_vars(MExec)

NoErrors == err = {}

ComponentInvs ==
  /\ CCF!AbsTypeOK
  /\ CCF!AbsNoFatal

IdleMatchesSpec == pc = "idle" => View(db, tip) = utxo

IdleQuiet ==
  pc = "idle" =>
    /\ cq = <<>> /\ todo = 0 /\ ~res /\ ms = "off"
    /\ \A w \in Workers : wb[w] = <<>> /\ ws[w] # "exec" /\ wn[w] = 0
    /\ NoFetchRunning /\ inp = <<>> /\ head = 0 /\ tail = 0
    /\ ov = EmptyCache /\ vw = EmptyCache /\ ~ctl /\ ~txsd /\ ~blk

ChecksLive ==
  /\ \A x \in DOMAIN cq : LiveCheck(cq[x])
  /\ \A w \in Workers : \A x \in DOMAIN wb[w] : LiveCheck(wb[w][x])
  /\ \A x \in DOMAIN mb : LiveCheck(mb[x])
InputsLive ==
  /\ inp # <<>> => blk
  /\ \A t \in Tasks : tasks[t] \in {"queued", "idle", "claim"} => (blk /\ tgen[t] = gen)
ControlBeforeTxsdata == ctl => txsd

CoinV == Coins \cup {None}
EntV == Entry \cup {Absent}
UndoC == Coins \cup {SpentC, None}
ChkT == [b : Blocks, g : 0..1, i : 1..3, j : 1..2]
FailT == ({"tx"} \X (2..3)) \cup ({"scr"} \X (2..3) \X (1..2))
Errs == {"AssumeAllInputsConsumed", "BaseReadWrong", "CheckAfterLifetime", "DecisionWrong", "DisconnectUnclean",
         "FetchAfterBlock", "FreshMisapplied", "InputsAfterBlock", "OverwriteUnspent", "ReadyTwice", "SpendMissing",
         "TipPolluted", "TipWriteDuringFetch"}
TypeOK ==
  /\ uo \in OP \cup {"none"}
  /\ db \in [OP -> CoinV]
  /\ tip \in [OP -> EntV]
  /\ utxo \in [OP -> CoinV]
  /\ stack \in Seq([OP -> CoinV])
  /\ tipB \in Blocks \cup {G}
  /\ invalid \subseteq Blocks
  /\ undo \in [Blocks -> Seq(Seq(UndoC))]
  /\ pc \in {"idle", "bip30", "decl", "tx", "in", "scr", "notify", "upd", "end", "cmpl", "ret", "stop1", "stop2", "disc"}
  /\ cur \in Blocks \cup {G}
  /\ inj \subseteq FailT
  /\ inv \in BOOLEAN
  /\ k \in 1..4
  /\ i \in 1..4
  /\ j \in 1..3
  /\ pre \in [OP -> CoinV]
  /\ tip0 \in [OP -> EntV]
  /\ uacc \in Seq(Seq(UndoC))
  /\ succ \in BOOLEAN
  /\ nadd \in 0..2
  /\ exc \in BOOLEAN
  /\ ov \in [OP -> EntV]
  /\ inp \in Seq(OP)
  /\ rdy \in Seq(BOOLEAN)
  /\ fco \in Seq(CoinV)
  /\ head \in 0..4
  /\ tail \in 0..4
  /\ tasks \in [Tasks -> {"none", "queued", "idle", "claim", "done"}]
  /\ tidx \in [Tasks -> 0..4]
  /\ tgen \in [Tasks -> 0..1]
  /\ cq \in Seq(ChkT)
  /\ todo \in 0..4
  /\ res \in BOOLEAN
  /\ ws \in [Workers -> {"loop", "wait", "woken", "exec"}]
  /\ wb \in [Workers -> Seq(ChkT)]
  /\ wn \in [Workers -> 0..BatchMax]
  /\ wloc \in [Workers -> BOOLEAN]
  /\ wdo \in [Workers -> BOOLEAN]
  /\ ms \in {"off", "loop", "wait", "woken", "exec"}
  /\ mb \in Seq(ChkT)
  /\ mn \in 0..BatchMax
  /\ mloc \in BOOLEAN
  /\ mdo \in BOOLEAN
  /\ mres \in BOOLEAN
  /\ ctl \in BOOLEAN
  /\ blk \in BOOLEAN
  /\ txsd \in BOOLEAN
  /\ gen \in 0..1
  /\ vw \in [OP -> EntV]
  /\ dI \in 0..3
  /\ dPh \in {"out", "in", "fin"}
  /\ dJ \in 0..2
  /\ dClean \in BOOLEAN
  /\ err \subseteq Errs
  /\ Len(stack) <= 2
  /\ \A b \in Blocks : Len(undo[b]) <= 3 /\ \A x \in DOMAIN undo[b] : Len(undo[b][x]) <= 2
  /\ Len(uacc) <= 3 /\ \A x \in DOMAIN uacc : Len(uacc[x]) <= 2
  /\ Len(inp) <= 4 /\ Len(rdy) <= 4 /\ Len(fco) <= 4
  /\ Len(cq) <= 4 /\ Len(mb) <= BatchMax
  /\ \A w \in Workers : Len(wb[w]) <= BatchMax

ConnectEventuallyReturnsIdle ==
  (pc # "idle") ~> (pc = "idle")

CheckQueueEventuallyDrains ==
  (todo > 0) ~> (todo = 0)

FetchTasksEventuallyStop ==
  (\E t \in Tasks : tasks[t] \in {"queued", "idle", "claim"}) ~> NoFetchRunning

=============================================================================
