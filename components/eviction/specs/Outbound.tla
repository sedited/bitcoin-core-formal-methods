------------------------------ MODULE Outbound ------------------------------
EXTENDS Naturals, Integers, FiniteSets, TLC, Util

CONSTANTS Peers, Kind, Net, Honest, MaxFull, MaxBlock, MaxProtect, MaxWork, StartExtra,
          ChainSyncOn, ExtraOn, OtherOn,
          ProtectOn, InflightOn, ExclMarkedOn, NetProtectOn, BlockTimeOn, GetHeadersOn, ReArmOn, AnnUniqueOn,
          ExpireOn, ExtraEvictOn

VARIABLES st, cid, nextid, best, sync, ts, wh, sg, prot, nprot, infl, ann, btime, old, tip, W, tryNew, cause, hb
vars == <<st, cid, nextid, best, sync, ts, wh, sg, prot, nprot, infl, ann, btime, old, tip, W, tryNew, cause, hb>>

Full == {p \in Peers : Kind[p] = "full"}
Blk == {p \in Peers : Kind[p] = "block"}
Live(p) == st[p] \in {"conn", "marked"}
Act(S) == {p \in S : st[p] = "conn"}
Norm(f) == [q \in Peers |-> IF f[q] = 0 THEN 0
                            ELSE Cardinality({f[r] : r \in {r \in Peers : f[r] # 0 /\ f[r] <= f[q]}})]
MaxVal(f) == MaxOf({f[q] : q \in Peers})
Stamp(f, p) == IF ExtraOn THEN Norm([f EXCEPT ![p] = MaxVal(f) + 1]) ELSE f
Clear(f, p) == Norm([f EXCEPT ![p] = 0])
Youngest(S) == CHOOSE q \in S : \A r \in S : cid[r] <= cid[q]
Evicting == {"chainsync", "extra", "extrablock"}

Init ==
    /\ st = [p \in Peers |-> "new"]
    /\ cid = [p \in Peers |-> 0]
    /\ nextid = 1
    /\ best = [p \in Peers |-> -1]
    /\ sync = [p \in Peers |-> FALSE]
    /\ ts = [p \in Peers |-> "off"]
    /\ wh = [p \in Peers |-> 0]
    /\ sg = [p \in Peers |-> FALSE]
    /\ prot = [p \in Peers |-> FALSE]
    /\ nprot = 0
    /\ infl = [p \in Peers |-> FALSE]
    /\ ann = [p \in Peers |-> 0]
    /\ btime = [p \in Peers |-> 0]
    /\ old = [p \in Peers |-> FALSE]
    /\ tip = 0 /\ W = 0
    /\ tryNew = FALSE
    /\ cause = [p \in Peers |-> "none"]
    /\ hb = 0

Connect(p) ==
    /\ st[p] = "new"
    /\ LET nF == Cardinality({q \in Full : Live(q)})
           nB == Cardinality({q \in Blk : Live(q)})
       IN IF Kind[p] = "full" THEN nF < MaxFull \/ (nB >= MaxBlock /\ tryNew)
          ELSE nF >= MaxFull /\ (nB < MaxBlock \/ (~tryNew /\ StartExtra))
    /\ st' = [st EXCEPT ![p] = "conn"]
    /\ cid' = [cid EXCEPT ![p] = nextid]
    /\ nextid' = nextid + 1
    /\ UNCHANGED <<best, sync, ts, wh, sg, prot, nprot, infl, ann, btime, old, tip, W, tryNew, cause, hb>>

Mine ==
    /\ W < MaxWork
    /\ W' = W + 1
    /\ UNCHANGED <<st, cid, nextid, best, sync, ts, wh, sg, prot, nprot, infl, ann, btime, old, tip, tryNew, cause, hb>>

Headers(p, w) ==
    /\ st[p] = "conn" /\ best[p] <= w /\ w <= W
    /\ best' = [best EXCEPT ![p] = w]
    /\ \E t \in IF AnnUniqueOn THEN {1} ELSE {0, 1} :
           ann' = IF w > tip /\ w > hb
                  THEN (IF t = 1 \/ MaxVal(ann) = 0 THEN Stamp(ann, p) ELSE Norm([ann EXCEPT ![p] = MaxVal(ann)]))
                  ELSE ann
    /\ hb' = IF w > hb THEN w ELSE hb
    /\ IF Kind[p] = "full" /\ nprot < MaxProtect /\ w >= tip /\ ~prot[p]
       THEN prot' = [prot EXCEPT ![p] = TRUE] /\ nprot' = nprot + 1
       ELSE UNCHANGED <<prot, nprot>>
    /\ UNCHANGED <<st, cid, nextid, sync, ts, wh, sg, infl, btime, old, tip, W, tryNew, cause>>

Request(p) ==
    /\ st[p] = "conn" /\ best[p] > tip /\ ~infl[p]
    /\ infl' = [infl EXCEPT ![p] = TRUE]
    /\ UNCHANGED <<st, cid, nextid, best, sync, ts, wh, sg, prot, nprot, ann, btime, old, tip, W, tryNew, cause, hb>>

Deliver(p) ==
    /\ st[p] = "conn" /\ infl[p] /\ best[p] > tip
    /\ tip' = tip + 1
    /\ infl' = [infl EXCEPT ![p] = FALSE]
    /\ btime' = Stamp(btime, p)
    /\ UNCHANGED <<st, cid, nextid, best, sync, ts, wh, sg, prot, nprot, ann, old, W, tryNew, cause, hb>>

Abort(p) ==
    /\ infl[p]
    /\ infl' = [infl EXCEPT ![p] = FALSE]
    /\ UNCHANGED <<st, cid, nextid, best, sync, ts, wh, sg, prot, nprot, ann, btime, old, tip, W, tryNew, cause, hb>>

Age(p) ==
    /\ ExtraOn /\ st[p] = "conn" /\ ~old[p]
    /\ old' = [old EXCEPT ![p] = TRUE]
    /\ UNCHANGED <<st, cid, nextid, best, sync, ts, wh, sg, prot, nprot, infl, ann, btime, tip, W, tryNew, cause, hb>>

StaleCheck ==
    /\ \/ tryNew' = FALSE
       \/ tryNew' = TRUE /\ \A q \in Peers : ~infl[q]
    /\ tryNew' # tryNew
    /\ UNCHANGED <<st, cid, nextid, best, sync, ts, wh, sg, prot, nprot, infl, ann, btime, old, tip, W, cause, hb>>

StartSync(p) ==
    /\ ChainSyncOn /\ st[p] = "conn" /\ ~sync[p]
    /\ sync' = [sync EXCEPT ![p] = TRUE]
    /\ UNCHANGED <<st, cid, nextid, best, ts, wh, sg, prot, nprot, infl, ann, btime, old, tip, W, tryNew, cause, hb>>

Expire ==
    /\ ChainSyncOn
    /\ ExpireOn
    /\ \A p \in Peers : (ts[p] = "armed" /\ p \in Honest /\ sg[p]) => best[p] >= wh[p]
    /\ ts' = [p \in Peers |-> IF ts[p] = "armed" THEN "expired" ELSE ts[p]]
    /\ UNCHANGED <<st, cid, nextid, best, sync, wh, sg, prot, nprot, infl, ann, btime, old, tip, W, tryNew, cause, hb>>

Consider(p) ==
    /\ ChainSyncOn /\ st[p] = "conn" /\ sync[p]
    /\ IF ProtectOn /\ prot[p]
       THEN UNCHANGED <<st, cause, ts, wh, sg>>
       ELSE IF best[p] >= tip
       THEN /\ ts' = [ts EXCEPT ![p] = "off"] /\ wh' = [wh EXCEPT ![p] = 0] /\ sg' = [sg EXCEPT ![p] = FALSE]
            /\ UNCHANGED <<st, cause>>
       ELSE IF ts[p] = "off" \/ (ReArmOn /\ best[p] >= wh[p])
       THEN /\ ts' = [ts EXCEPT ![p] = "armed"] /\ wh' = [wh EXCEPT ![p] = tip] /\ sg' = [sg EXCEPT ![p] = FALSE]
            /\ UNCHANGED <<st, cause>>
       ELSE IF ts[p] = "expired"
       THEN IF sg[p] \/ ~GetHeadersOn
            THEN /\ st' = [st EXCEPT ![p] = "marked"] /\ cause' = [cause EXCEPT ![p] = "chainsync"]
                 /\ UNCHANGED <<ts, wh, sg>>
            ELSE /\ sg' = [sg EXCEPT ![p] = TRUE] /\ ts' = [ts EXCEPT ![p] = "armed"]
                 /\ UNCHANGED <<st, cause, wh>>
       ELSE UNCHANGED <<st, cause, ts, wh, sg>>
    /\ UNCHANGED <<cid, nextid, best, sync, prot, nprot, infl, ann, btime, old, tip, W, tryNew, hb>>

ExtraEvict ==
    LET AB == Act(Blk)
        nB == IF ExclMarkedOn THEN Cardinality(AB) ELSE Cardinality({q \in Blk : Live(q)})
        y == Youngest(AB)
        n == Youngest(AB \ {y})
        toB == IF nB <= MaxBlock \/ AB = {} THEN "none"
               ELSE IF Cardinality(AB) = 1 THEN (IF BlockTimeOn /\ btime[y] > 0 THEN "none" ELSE y)
               ELSE IF BlockTimeOn /\ btime[y] > btime[n] THEN n ELSE y
        okB == toB # "none" /\ old[toB] /\ (InflightOn => ~infl[toB])
        AF == Act(Full)
        nF == IF ExclMarkedOn THEN Cardinality(AF) ELSE Cardinality({q \in Full : Live(q)})
        NetCnt(q) == Cardinality({r \in Full : Live(r) /\ Net[r] = Net[q]})
        cand == {q \in AF : ~(ProtectOn /\ prot[q]) /\ (NetProtectOn => NetCnt(q) > 1)}
        worst == CHOOSE q \in cand : \A r \in cand : ann[q] < ann[r] \/ (ann[q] = ann[r] /\ cid[q] >= cid[r])
        okF == nF > MaxFull /\ cand # {} /\ old[worst] /\ (InflightOn => ~infl[worst])
    IN /\ ExtraOn
       /\ ExtraEvictOn
       /\ okB \/ okF
       /\ st' = [q \in Peers |-> IF (okB /\ q = toB) \/ (okF /\ q = worst) THEN "marked" ELSE st[q]]
       /\ cause' = [q \in Peers |-> IF okB /\ q = toB THEN "extrablock"
                                    ELSE IF okF /\ q = worst THEN "extra" ELSE cause[q]]
       /\ tryNew' = IF okF THEN FALSE ELSE tryNew
       /\ UNCHANGED <<cid, nextid, best, sync, ts, wh, sg, prot, nprot, infl, ann, btime, old, tip, W, hb>>

Other(p) ==
    /\ OtherOn /\ st[p] = "conn"
    /\ st' = [st EXCEPT ![p] = "marked"]
    /\ cause' = [cause EXCEPT ![p] = "other"]
    /\ UNCHANGED <<cid, nextid, best, sync, ts, wh, sg, prot, nprot, infl, ann, btime, old, tip, W, tryNew, hb>>

RemovePeer(p) ==
    /\ st[p] = "marked"
    /\ st' = [st EXCEPT ![p] = "gone"]
    /\ nprot' = IF prot[p] THEN nprot - 1 ELSE nprot
    /\ prot' = [prot EXCEPT ![p] = FALSE]
    /\ infl' = [infl EXCEPT ![p] = FALSE]
    /\ best' = [best EXCEPT ![p] = -1]
    /\ sync' = [sync EXCEPT ![p] = FALSE]
    /\ ts' = [ts EXCEPT ![p] = "off"] /\ wh' = [wh EXCEPT ![p] = 0] /\ sg' = [sg EXCEPT ![p] = FALSE]
    /\ ann' = Clear(ann, p) /\ btime' = Clear(btime, p) /\ old' = [old EXCEPT ![p] = FALSE]
    /\ UNCHANGED <<cid, nextid, tip, W, tryNew, cause, hb>>

Next ==
    \/ Mine \/ StaleCheck \/ ExtraEvict \/ Expire
    \/ \E p \in Peers : \/ Connect(p) \/ Request(p) \/ Deliver(p) \/ Abort(p) \/ Age(p) \/ StartSync(p)
                        \/ Consider(p) \/ Other(p) \/ RemovePeer(p)
                        \/ \E w \in 0..MaxWork : Headers(p, w)
Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(Expire)
    /\ WF_vars(ExtraEvict)
    /\ \A p \in Peers : WF_vars(Consider(p)) /\ WF_vars(Age(p)) /\ WF_vars(RemovePeer(p))

FullNetCnt(q) == Cardinality({r \in Full : Live(r) /\ Net[r] = Net[q]})
ExtraFullCand == {q \in Act(Full) : ~(ProtectOn /\ prot[q]) /\ (NetProtectOn => FullNetCnt(q) > 1)}

MarkedPeerRemoved ==
    \A p \in Peers : (st[p] = "marked") ~> (st[p] = "gone")

StalePeerEvicted ==
    \A p \in Peers :
        (st[p] = "conn" /\ sync[p] /\ ~(ProtectOn /\ prot[p]) /\ best[p] < tip) ~>
            (st[p] = "gone" \/ best[p] >= tip \/ (ProtectOn /\ prot[p]))

ExtraFullEvicted ==
    (Cardinality(Act(Full)) > MaxFull) ~>
        (Cardinality(Act(Full)) <= MaxFull \/ ExtraFullCand = {} \/ (\E q \in Act(Full) : infl[q]))

ExtraBlockEvicted ==
    (Cardinality(Act(Blk)) > MaxBlock /\ Cardinality(Act(Blk)) >= 2) ~>
        (Cardinality(Act(Blk)) <= MaxBlock \/ (\E q \in Act(Blk) : infl[q]))

ProtCount == nprot = Cardinality({q \in Peers : prot[q] /\ Live(q)}) /\ nprot <= MaxProtect
ProtectedNotEvicted == \A q \in Peers : st[q] = "marked" /\ cause[q] \in Evicting => ~prot[q]
HonestNotChainSync == \A q \in Honest : cause[q] # "chainsync"
SyncBeforeEvict == \A q \in Peers : ts[q] # "off" => sync[q]

Marked(q, c) == st[q] = "conn" /\ st'[q] = "marked" /\ cause'[q] = c
TargetKept ==
    [][\A q \in Peers : /\ Marked(q, "extra") => Cardinality({r \in Full : st'[r] = "conn"}) >= MaxFull
                        /\ Marked(q, "extrablock") => Cardinality({r \in Blk : st'[r] = "conn"}) >= MaxBlock]_vars
NotWhileDownloading == [][\A q \in Peers : Marked(q, "extra") \/ Marked(q, "extrablock") => ~infl[q]]_vars
BlockKeepsFreshest ==
    [][\A q \in Peers : Marked(q, "extrablock") => btime[q] = 0 \/ \E r \in Act(Blk) \ {q} : btime[r] >= btime[q]]_vars
NetLast == [][\A q \in Peers : Marked(q, "extra") => \E r \in Full \ {q} : Live(r)' /\ Net[r] = Net[q]]_vars
NetLastActive == [][\A q \in Peers : Marked(q, "extra") => \E r \in Full \ {q} : st'[r] = "conn" /\ Net[r] = Net[q]]_vars
TipPeerRetained ==
    [][\A q \in Peers : (st[q] = "conn" /\ st'[q] = "marked" /\ cause'[q] \in Evicting /\ best[q] >= tip)
                        => \E r \in Peers \ {q} : st'[r] = "conn" /\ best[r] >= tip]_vars
NoChainSyncEvict == \A q \in Peers : cause[q] # "chainsync"
NoExtraFull == \A q \in Peers : cause[q] # "extra"
NoExtraBlock == \A q \in Peers : cause[q] # "extrablock"
NoProtectedLive == \A q \in Peers : ~(prot[q] /\ st[q] = "conn")
NoBlockTimeSwap == \A q \in Blk : cause[q] = "extrablock" => \A r \in Blk : cid[r] <= cid[q]
AnnStrict == \A q, r \in Peers : (q # r /\ Live(q) /\ Live(r) /\ ann[q] # 0) => ann[q] # ann[r]


TypeOK ==
    /\ st \in [Peers -> {"new", "conn", "marked", "gone"}]
    /\ cid \in [Peers -> 0..Cardinality(Peers)]
    /\ nextid \in 1..(Cardinality(Peers) + 1)
    /\ best \in [Peers -> -1..MaxWork]
    /\ sync \in [Peers -> BOOLEAN]
    /\ ts \in [Peers -> {"off", "armed", "expired"}]
    /\ wh \in [Peers -> 0..MaxWork]
    /\ sg \in [Peers -> BOOLEAN]
    /\ prot \in [Peers -> BOOLEAN]
    /\ nprot \in 0..MaxProtect
    /\ infl \in [Peers -> BOOLEAN]
    /\ ann \in [Peers -> 0..Cardinality(Peers)]
    /\ btime \in [Peers -> 0..Cardinality(Peers)]
    /\ old \in [Peers -> BOOLEAN]
    /\ tip \in 0..MaxWork
    /\ W \in 0..MaxWork
    /\ tryNew \in BOOLEAN
    /\ cause \in [Peers -> {"none", "chainsync", "extra", "extrablock", "other"}]
    /\ hb \in 0..MaxWork
=============================================================================
