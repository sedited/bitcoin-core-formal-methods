------------------------------- MODULE Mining -------------------------------
EXTENDS Naturals, FiniteSets

CONSTANTS SubtreeUpstream, Mut, NC, NW, NT, TipBudget, FeeBudget, CallBudget,
          Kinds, FeeModes, TimeoutOn, DisconnectOn, ShutdownOn,
          Fix36525, Fix405, Fix35932

ASSUME Mut \in {"none", "intr_ignored", "no_tip_notify", "no_shutdown_notify",
                "stale_template", "no_active_check", "no_destroy_check", "old_submit_ret",
                "no_disc_incoming", "drop_deferred"}
ASSUME NC \in 1..2 /\ NW \in 1..3 /\ NT \in NC..4
ASSUME FeeModes \subseteq {"max", "one"} /\ FeeModes # {}
ASSUME Fix36525 \in BOOLEAN /\ Fix405 \in BOOLEAN /\ Fix35932 \in BOOLEAN
ASSUME Fix405 => SubtreeUpstream

C == 1..NC
W == 1..NW
T == 1..NT
WC(w) == ((w - 1) % NC) + 1

TKinds == {"next", "get", "submit", "destroy"}
WKinds == {"create", "waittip", "check"} \cup TKinds
Running == {"run", "signal", "intr"}
WaitPcs == {"n_eval", "t_wait"}

VARIABLES
    tip, ext, fees,
    sd,
    impl, srv, prev, tfee, born, intr, owner, cap, subd, calls, tlock,
    intrM, conn, budget,
    wpc, wk, wt, wfm, wtip, wblk, wtc, wcl, wcan, woc, wres, wnew,
    discC,
    err

envV == <<tip, ext, fees>>
tA == <<impl, srv, prev, tfee, born, owner, cap, subd, calls, tlock>>
tV == <<impl, srv, prev, tfee, born, intr, owner, cap, subd, calls, tlock>>
cV == <<intrM, conn, budget>>
wV == <<wpc, wk, wt, wfm, wtip, wblk, wtc, wcl, wcan, woc, wres, wnew>>
vars == <<envV, sd, tV, cV, wV, discC, err>>

Init ==
    /\ tip = 1 /\ ext = 0 /\ fees = 0
    /\ sd = "run"
    /\ impl = [t \in T |-> IF t <= NC THEN "live" ELSE "none"]
    /\ srv = [t \in T |-> IF t <= NC THEN "live" ELSE "none"]
    /\ prev = [t \in T |-> 1]
    /\ tfee = [t \in T |-> 0]
    /\ born = [t \in T |-> 1]
    /\ intr = [t \in T |-> FALSE]
    /\ owner = [t \in T |-> IF t <= NC THEN t ELSE 0]
    /\ cap = [t \in T |-> t <= NC]
    /\ subd = [t \in T |-> FALSE]
    /\ calls = [t \in T |-> 0]
    /\ tlock = [t \in T |-> 0]
    /\ intrM = [c \in C |-> FALSE]
    /\ conn = [c \in C |-> "up"]
    /\ budget = CallBudget
    /\ wpc = [w \in W |-> "idle"]
    /\ wk = [w \in W |-> "none"]
    /\ wt = [w \in W |-> 0]
    /\ wfm = [w \in W |-> "max"]
    /\ wtip = [w \in W |-> 0]
    /\ wblk = [w \in W |-> FALSE]
    /\ wtc = [w \in W |-> FALSE]
    /\ wcl = [w \in W |-> FALSE]
    /\ wcan = [w \in W |-> "none"]
    /\ woc = [w \in W |-> FALSE]
    /\ wres = [w \in W |-> "none"]
    /\ wnew = [w \in W |-> 0]
    /\ discC = 0
    /\ err = {}

ELFree == discC = 0

Wake == [w \in W |-> IF wpc[w] \in WaitPcs THEN FALSE ELSE wblk[w]]
TipWake == IF Mut = "no_tip_notify" THEN wblk ELSE Wake

ManagerErr == IF sd \in {"freed", "exit"} THEN {"chain_freed"} ELSE {}
ChainErr == (IF sd \in {"flushed", "disc"} THEN {"chain_reset"} ELSE {}) \cup ManagerErr
EntryErr(t) == IF impl[t] = "live" THEN {}
               ELSE IF srv[t] = "null" THEN {"null_impl"} ELSE {"uaf_impl"}
InErr(t) == IF impl[t] = "live" THEN {} ELSE {"uaf_impl"}

RejectedT(t) == SubtreeUpstream /\ Mut # "no_destroy_check" /\ srv[t] # "live"

FreeSlot == IF \E t \in T : impl[t] = "none"
            THEN CHOOSE t \in T : impl[t] = "none" /\ \A u \in T : u < t => impl[u] # "none"
            ELSE 0

NewT(n, p, c) ==
    IF n = 0 THEN UNCHANGED <<impl, prev, tfee, born, owner>>
    ELSE /\ impl' = [impl EXCEPT ![n] = "live"]
         /\ prev' = [prev EXCEPT ![n] = p]
         /\ tfee' = [tfee EXCEPT ![n] = fees]
         /\ born' = [born EXCEPT ![n] = tip]
         /\ owner' = [owner EXCEPT ![n] = c]

Go(w, pc) == wpc' = [wpc EXCEPT ![w] = pc]
Res(w, r) == wres' = [wres EXCEPT ![w] = r]

-----------------------------------------------------------------------------

NewTip ==
    /\ ext < TipBudget /\ sd \in Running
    /\ tip' = tip + 1 /\ ext' = ext + 1
    /\ wblk' = TipWake
    /\ UNCHANGED <<fees, sd, tV, cV, discC, err>>
    /\ UNCHANGED <<wpc, wk, wt, wfm, wtip, wtc, wcl, wcan, woc, wres, wnew>>

FeeRise ==
    /\ fees < FeeBudget
    /\ fees' = fees + 1
    /\ UNCHANGED <<tip, ext, sd, tV, cV, wV, discC, err>>

Issue(w, k, t, f) ==
    /\ wpc[w] = "idle" /\ budget > 0 /\ conn[WC(w)] = "up" /\ ELFree
    /\ k \in Kinds \cap WKinds
    /\ IF k \in TKinds THEN t \in T /\ cap[t] /\ owner[t] = WC(w) ELSE t = 0
    /\ IF k = "next" THEN f \in FeeModes ELSE f = "max"
    /\ budget' = budget - 1
    /\ wk' = [wk EXCEPT ![w] = k]
    /\ wt' = [wt EXCEPT ![w] = t]
    /\ wfm' = [wfm EXCEPT ![w] = f]
    /\ wtip' = [wtip EXCEPT ![w] = IF k = "waittip" THEN tip ELSE 0]
    /\ wnew' = [wnew EXCEPT ![w] = 0]
    /\ wcan' = [wcan EXCEPT ![w] = "none"]
    /\ IF k \in TKinds /\ RejectedT(t)
          THEN /\ Res(w, "err")
               /\ UNCHANGED <<wpc, calls, wblk, wtc, wcl, woc>>
          ELSE /\ Res(w, "none")
               /\ Go(w, "q")
               /\ calls' = IF t # 0 THEN [calls EXCEPT ![t] = @ + 1] ELSE calls
               /\ wblk' = [wblk EXCEPT ![w] = FALSE]
               /\ wtc' = [wtc EXCEPT ![w] = FALSE]
               /\ wcl' = [wcl EXCEPT ![w] = FALSE]
               /\ woc' = [woc EXCEPT ![w] = FALSE]
    /\ UNCHANGED <<envV, sd, impl, srv, prev, tfee, born, intr, owner, cap, subd, tlock,
                   intrM, conn, discC, err>>

EvIntrW(t) ==
    /\ "intrw" \in Kinds /\ ELFree /\ budget > 0
    /\ cap[t] /\ conn[owner[t]] = "up"
    /\ budget' = budget - 1
    /\ IF RejectedT(t)
          THEN UNCHANGED <<intr, wblk, err>>
          ELSE /\ err' = err \cup EntryErr(t)
               /\ IF impl[t] = "live"
                     THEN intr' = [intr EXCEPT ![t] = TRUE] /\ wblk' = Wake
                     ELSE UNCHANGED <<intr, wblk>>
    /\ UNCHANGED <<envV, sd, tA, intrM, conn, discC>>
    /\ UNCHANGED <<wpc, wk, wt, wfm, wtip, wtc, wcl, wcan, woc, wres, wnew>>

EvIntrM(c) ==
    /\ "intrm" \in Kinds /\ ELFree /\ budget > 0 /\ conn[c] = "up"
    /\ budget' = budget - 1
    /\ intrM' = [intrM EXCEPT ![c] = TRUE]
    /\ wblk' = Wake
    /\ UNCHANGED <<envV, sd, tV, conn, discC, err>>
    /\ UNCHANGED <<wpc, wk, wt, wfm, wtip, wtc, wcl, wcan, woc, wres, wnew>>

EvDrop(t) ==
    /\ "drop" \in Kinds /\ ELFree /\ cap[t] /\ conn[owner[t]] = "up"
    /\ cap' = [cap EXCEPT ![t] = FALSE]
    /\ srv' = IF calls[t] = 0 /\ Mut # "drop_deferred" THEN [srv EXCEPT ![t] = "gone"] ELSE srv
    /\ UNCHANGED <<envV, sd, impl, prev, tfee, born, intr, owner, subd, calls, tlock,
                   cV, wV, discC, err>>

AsyncFree(t) ==
    /\ impl[t] = "live" /\ srv[t] = "gone"
    /\ impl' = [impl EXCEPT ![t] = "freed"]
    /\ UNCHANGED <<envV, sd, srv, prev, tfee, born, intr, owner, cap, subd, calls, tlock,
                   cV, wV, discC, err>>

-----------------------------------------------------------------------------

DiscStart(c) ==
    /\ ELFree /\ conn[c] = "up" /\ (DisconnectOn \/ (sd = "flushed" /\ Mut # "no_disc_incoming"))
    /\ discC' = c
    /\ wcan' = [w \in W |-> IF WC(w) = c /\ wpc[w] = "q" THEN "pending" ELSE wcan[w]]
    /\ UNCHANGED <<envV, sd, tV, cV, err>>
    /\ UNCHANGED <<wpc, wk, wt, wfm, wtip, wblk, wtc, wcl, woc, wres, wnew>>

CancelDue(w) == discC # 0 /\ WC(w) = discC /\ woc[w] /\ wcan[w] # "req"

DiscCancel(w) ==
    /\ CancelDue(w) /\ ~wcl[w]
    /\ wcan' = [wcan EXCEPT ![w] = "req"]
    /\ UNCHANGED <<envV, sd, tV, cV, discC, err>>
    /\ UNCHANGED <<wpc, wk, wt, wfm, wtip, wblk, wtc, wcl, woc, wres, wnew>>

DiscEnd ==
    /\ discC # 0 /\ \A w \in W : ~CancelDue(w)
    /\ conn' = [conn EXCEPT ![discC] = "gone"]
    /\ cap' = [t \in T |-> IF owner[t] = discC THEN FALSE ELSE cap[t]]
    /\ srv' = [t \in T |-> IF owner[t] = discC /\ calls[t] = 0 /\ srv[t] \in {"live", "null"}
                           THEN "gone" ELSE srv[t]]
    /\ discC' = 0
    /\ UNCHANGED <<envV, sd, impl, prev, tfee, born, intr, owner, subd, calls, tlock,
                   intrM, budget, wV, err>>

-----------------------------------------------------------------------------

SdSignal ==
    /\ ShutdownOn /\ sd = "run"
    /\ sd' = "signal"
    /\ UNCHANGED <<envV, tV, cV, wV, discC, err>>

SdInterrupt ==
    /\ sd = "signal"
    /\ sd' = "intr"
    /\ wblk' = IF Mut = "no_shutdown_notify" THEN wblk ELSE Wake
    /\ UNCHANGED <<envV, tV, cV, discC, err>>
    /\ UNCHANGED <<wpc, wk, wt, wfm, wtip, wtc, wcl, wcan, woc, wres, wnew>>

SdFlush ==
    /\ sd = "intr"
    /\ sd' = "flushed"
    /\ UNCHANGED <<envV, tV, cV, wV, discC, err>>

SdDisc ==
    /\ sd = "flushed" /\ ELFree /\ \A c \in C : conn[c] = "gone"
    /\ Fix35932 => \A w \in W : wpc[w] = "idle"
    /\ sd' = "disc"
    /\ UNCHANGED <<envV, tV, cV, wV, discC, err>>

SdFree ==
    /\ sd = "disc"
    /\ sd' = "freed"
    /\ UNCHANGED <<envV, tV, cV, wV, discC, err>>

SdExit ==
    /\ sd = "freed" /\ ELFree
    /\ \A w \in W : wpc[w] = "idle"
    /\ \A t \in T : ~(impl[t] = "live" /\ srv[t] = "gone")
    /\ sd' = "exit"
    /\ UNCHANGED <<envV, tV, cV, wV, discC, err>>

ShutDisc == sd = "flushed" /\ \E c \in C : DiscStart(c)

-----------------------------------------------------------------------------

FirstPc(k) ==
    CASE k = "create"  -> "c_wait"
      [] k = "waittip" -> "t_wait"
      [] k = "next"    -> "n_enter"
      [] k = "get"     -> "g1"
      [] k = "submit"  -> "s1"
      [] k = "check"   -> "k1"
      [] k = "destroy" -> "d1"

WFirst(w) ==
    /\ wpc[w] = "q" /\ ELFree
    /\ IF wcan[w] = "pending"
          THEN /\ Go(w, "fin")
               /\ wcan' = [wcan EXCEPT ![w] = "req"]
               /\ UNCHANGED <<woc, wcl>>
          ELSE /\ Go(w, FirstPc(wk[w]))
               /\ woc' = [woc EXCEPT ![w] = TRUE]
               /\ wcl' = [wcl EXCEPT ![w] = (wk[w] = "destroy" /\ ~Fix405)]
               /\ UNCHANGED wcan
    /\ UNCHANGED <<envV, sd, tV, cV, discC, err>>
    /\ UNCHANGED <<wk, wt, wfm, wtip, wblk, wtc, wres, wnew>>

WFin(w) ==
    /\ wpc[w] = "fin" /\ ELFree
    /\ LET t == wt[w]
           n == wnew[w]
           keep == n # 0 /\ wcan[w] # "req" /\ conn[WC(w)] = "up"
       IN /\ calls' = IF t # 0 THEN [calls EXCEPT ![t] = @ - 1] ELSE calls
          /\ srv' = [u \in T |->
                       IF t # 0 /\ u = t /\ calls[t] = 1 /\ ~cap[t] /\ srv[t] \in {"live", "null"}
                          THEN "gone"
                       ELSE IF n # 0 /\ u = n
                          THEN (IF keep THEN "live" ELSE "gone")
                       ELSE srv[u]]
          /\ impl' = IF n # 0 /\ ~keep THEN [impl EXCEPT ![n] = "freed"] ELSE impl
          /\ cap' = IF keep THEN [cap EXCEPT ![n] = TRUE] ELSE cap
    /\ Go(w, "idle")
    /\ woc' = [woc EXCEPT ![w] = FALSE]
    /\ wcl' = [wcl EXCEPT ![w] = FALSE]
    /\ UNCHANGED <<envV, sd, prev, tfee, born, intr, owner, subd, tlock, cV, discC, err>>
    /\ UNCHANGED <<wk, wt, wfm, wtip, wblk, wtc, wcan, wres, wnew>>

bodyUnch == <<wk, wt, wfm, wtip, wcan, woc, wnew>>

G1(w) ==
    /\ wpc[w] = "g1"
    /\ Fix36525 => tlock[wt[w]] = 0
    /\ tlock' = IF Fix36525 THEN [tlock EXCEPT ![wt[w]] = w] ELSE tlock
    /\ err' = err \cup EntryErr(wt[w])
    /\ Go(w, "g2")
    /\ UNCHANGED <<envV, sd, impl, srv, prev, tfee, born, intr, owner, cap, subd, calls, cV, discC>>
    /\ UNCHANGED <<wblk, wtc, wcl, wres>> /\ UNCHANGED bodyUnch

G2(w) ==
    /\ wpc[w] = "g2"
    /\ tlock' = IF Fix36525 THEN [tlock EXCEPT ![wt[w]] = 0] ELSE tlock
    /\ err' = err \cup InErr(wt[w])
    /\ Go(w, "fin") /\ Res(w, "got")
    /\ UNCHANGED <<envV, sd, impl, srv, prev, tfee, born, intr, owner, cap, subd, calls, cV, discC>>
    /\ UNCHANGED <<wblk, wtc, wcl>> /\ UNCHANGED bodyUnch

S1(w) ==
    /\ wpc[w] = "s1"
    /\ Fix36525 => tlock[wt[w]] = 0
    /\ tlock' = IF Fix36525 THEN [tlock EXCEPT ![wt[w]] = w] ELSE tlock
    /\ err' = err \cup EntryErr(wt[w])
    /\ Go(w, "s2")
    /\ UNCHANGED <<envV, sd, impl, srv, prev, tfee, born, intr, owner, cap, subd, calls, cV, discC>>
    /\ UNCHANGED <<wblk, wtc, wcl, wres>> /\ UNCHANGED bodyUnch

S2(w) ==
    /\ wpc[w] = "s2"
    /\ LET t == wt[w]
           ok == prev[t] = tip /\ ~subd[t] /\ sd \in Running /\ impl[t] = "live"
       IN /\ err' = err \cup InErr(t) \cup ChainErr
          /\ IF ok
                THEN /\ tip' = tip + 1
                     /\ subd' = [subd EXCEPT ![t] = TRUE]
                     /\ wblk' = TipWake
                     /\ Res(w, "acc")
                ELSE /\ UNCHANGED <<tip, subd, wblk>>
                     /\ Res(w, IF Mut = "old_submit_ret" /\ impl[t] = "live" /\ sd \in Running THEN "acc" ELSE "rej")
    /\ tlock' = IF Fix36525 THEN [tlock EXCEPT ![wt[w]] = 0] ELSE tlock
    /\ Go(w, "fin")
    /\ UNCHANGED <<ext, fees, sd, impl, srv, prev, tfee, born, intr, owner, cap, calls,
                   cV, discC>>
    /\ UNCHANGED <<wtc, wcl>> /\ UNCHANGED bodyUnch

K1(w) ==
    /\ wpc[w] = "k1"
    /\ err' = err \cup ChainErr
    /\ Go(w, "fin") /\ Res(w, "checked")
    /\ UNCHANGED <<envV, sd, tV, cV, discC>>
    /\ UNCHANGED <<wblk, wtc, wcl>> /\ UNCHANGED bodyUnch

D1(w) ==
    /\ wpc[w] = "d1"
    /\ LET t == wt[w] IN
       IF SubtreeUpstream THEN
          /\ Go(w, "d_sync")
          /\ UNCHANGED <<impl, srv, wcl, err>>
       ELSE IF srv[t] = "live" THEN
          /\ srv' = [srv EXCEPT ![t] = "null"]
          /\ impl' = [impl EXCEPT ![t] = "dying"]
          /\ Go(w, "d2")
          /\ UNCHANGED <<wcl, err>>
       ELSE
          /\ err' = err \cup (IF impl[t] = "dying" THEN {"uaf_impl"} ELSE {})
          /\ Go(w, "fin")
          /\ wcl' = [wcl EXCEPT ![w] = FALSE]
          /\ UNCHANGED <<impl, srv>>
    /\ UNCHANGED <<envV, sd, prev, tfee, born, intr, owner, cap, subd, calls, tlock, cV, discC>>
    /\ UNCHANGED <<wblk, wtc, wres>> /\ UNCHANGED bodyUnch

DSync(w) ==
    /\ wpc[w] = "d_sync" /\ ELFree
    /\ LET t == wt[w] IN
       IF (calls[t] = 1 \/ Mut = "no_active_check") /\ srv[t] = "live"
          THEN /\ srv' = [srv EXCEPT ![t] = "null"]
               /\ Go(w, "d2")
               /\ UNCHANGED <<wcl, wres>>
          ELSE /\ Go(w, "fin") /\ Res(w, "err")
               /\ wcl' = [wcl EXCEPT ![w] = FALSE]
               /\ UNCHANGED srv
    /\ UNCHANGED <<envV, sd, impl, prev, tfee, born, intr, owner, cap, subd, calls, tlock,
                   cV, discC, err>>
    /\ UNCHANGED <<wblk, wtc>> /\ UNCHANGED bodyUnch

D2(w) ==
    /\ wpc[w] = "d2"
    /\ impl' = [impl EXCEPT ![wt[w]] = "freed"]
    /\ wcl' = [wcl EXCEPT ![w] = FALSE]
    /\ Go(w, "fin") /\ Res(w, "destroyed")
    /\ UNCHANGED <<envV, sd, srv, prev, tfee, born, intr, owner, cap, subd, calls, tlock,
                   cV, discC, err>>
    /\ UNCHANGED <<wblk, wtc>> /\ UNCHANGED bodyUnch

CWait(w) ==
    /\ wpc[w] = "c_wait"
    /\ err' = err \cup ManagerErr
    /\ IF sd # "run" \/ intrM[WC(w)]
          THEN /\ intrM' = [intrM EXCEPT ![WC(w)] = FALSE]
               /\ Go(w, "fin") /\ Res(w, "null")
          ELSE /\ Go(w, "c_build")
               /\ UNCHANGED <<intrM, wres>>
    /\ UNCHANGED <<envV, sd, tV, conn, budget, discC>>
    /\ UNCHANGED <<wblk, wtc, wcl>> /\ UNCHANGED bodyUnch

CBuild(w) ==
    /\ wpc[w] = "c_build"
    /\ err' = err \cup ChainErr
    /\ NewT(FreeSlot, tip, WC(w))
    /\ wnew' = [wnew EXCEPT ![w] = FreeSlot]
    /\ Go(w, "fin") /\ Res(w, "tmpl")
    /\ UNCHANGED <<envV, sd, srv, intr, cap, subd, calls, tlock, cV, discC>>
    /\ UNCHANGED <<wk, wt, wfm, wtip, wcan, woc, wblk, wtc, wcl>>

TEval(w, timedOut) ==
    /\ err' = err \cup ManagerErr
    /\ IF sd # "run" \/ intrM[WC(w)]
          THEN /\ intrM' = [intrM EXCEPT ![WC(w)] = FALSE]
               /\ Go(w, "fin") /\ Res(w, "null")
               /\ wblk' = [wblk EXCEPT ![w] = FALSE]
          ELSE IF tip # wtip[w] \/ timedOut
          THEN /\ Go(w, "t_tip")
               /\ wblk' = [wblk EXCEPT ![w] = FALSE]
               /\ UNCHANGED <<intrM, wres>>
          ELSE /\ wblk' = [wblk EXCEPT ![w] = TRUE]
               /\ UNCHANGED <<intrM, wpc, wres>>
    /\ UNCHANGED <<envV, sd, tV, conn, budget, discC>>
    /\ UNCHANGED <<wtc, wcl>> /\ UNCHANGED bodyUnch

TWait(w) == wpc[w] = "t_wait" /\ ~wblk[w] /\ TEval(w, FALSE)

TTimeout(w) == TimeoutOn /\ wpc[w] = "t_wait" /\ wblk[w] /\ TEval(w, TRUE)

TTip(w) ==
    /\ wpc[w] = "t_tip"
    /\ err' = err \cup ManagerErr
    /\ Go(w, "fin") /\ Res(w, "tip")
    /\ UNCHANGED <<envV, sd, tV, cV, discC>>
    /\ UNCHANGED <<wblk, wtc, wcl>> /\ UNCHANGED bodyUnch

NEnter(w) ==
    /\ wpc[w] = "n_enter"
    /\ err' = err \cup EntryErr(wt[w]) \cup ManagerErr
    /\ Go(w, "n_eval")
    /\ wblk' = [wblk EXCEPT ![w] = FALSE]
    /\ UNCHANGED <<envV, sd, tV, cV, discC>>
    /\ UNCHANGED <<wtc, wcl, wres>> /\ UNCHANGED bodyUnch

NEvalStep(w, ticked) ==
    /\ LET t == wt[w]
           i == intr[t] /\ Mut # "intr_ignored" /\ impl[t] = "live"
           tc == tip # prev[t]
           p == tc \/ sd # "run" \/ i
       IN /\ err' = err \cup InErr(t) \cup ManagerErr
          /\ IF i THEN
                /\ intr' = [intr EXCEPT ![t] = FALSE]
                /\ Go(w, "fin") /\ Res(w, "null_intr")
                /\ wblk' = [wblk EXCEPT ![w] = FALSE]
                /\ UNCHANGED wtc
             ELSE IF p \/ ticked THEN
                /\ wtc' = [wtc EXCEPT ![w] = tc]
                /\ Go(w, "n_shut")
                /\ wblk' = [wblk EXCEPT ![w] = FALSE]
                /\ UNCHANGED <<intr, wres>>
             ELSE
                /\ wblk' = [wblk EXCEPT ![w] = TRUE]
                /\ UNCHANGED <<intr, wpc, wres, wtc>>
    /\ UNCHANGED <<envV, sd, tA, cV, discC>>
    /\ UNCHANGED wcl /\ UNCHANGED bodyUnch

NEval(w) == wpc[w] = "n_eval" /\ ~wblk[w] /\ NEvalStep(w, FALSE)

NTick(w) == wpc[w] = "n_eval" /\ wblk[w] /\ NEvalStep(w, TRUE)

NShut(w) ==
    /\ wpc[w] = "n_shut"
    /\ err' = err \cup ManagerErr
    /\ IF sd # "run"
          THEN Go(w, "fin") /\ Res(w, "null_shut")
          ELSE Go(w, "n_build") /\ UNCHANGED wres
    /\ UNCHANGED <<envV, sd, tV, cV, discC>>
    /\ UNCHANGED <<wblk, wtc, wcl>> /\ UNCHANGED bodyUnch

NBuild(w) ==
    /\ wpc[w] = "n_build"
    /\ LET t == wt[w]
           tc == wtc[w]
           n == FreeSlot
           np == IF Mut = "stale_template" THEN prev[t] ELSE tip
           ret == tc \/ fees >= tfee[t] + 1
       IN IF wfm[w] = "max" /\ ~tc THEN
             /\ Go(w, "n_end")
             /\ UNCHANGED <<impl, prev, tfee, born, owner, wnew, wres, err>>
          ELSE
             /\ err' = err \cup InErr(t) \cup ChainErr
             /\ IF ret THEN
                   /\ NewT(n, np, WC(w))
                   /\ wnew' = [wnew EXCEPT ![w] = n]
                   /\ Go(w, "fin")
                   /\ Res(w, IF tc THEN "tip" ELSE "fee")
                ELSE
                   /\ Go(w, "n_end")
                   /\ UNCHANGED <<impl, prev, tfee, born, owner, wnew, wres>>
    /\ UNCHANGED <<envV, sd, srv, intr, cap, subd, calls, tlock, cV, discC>>
    /\ UNCHANGED <<wk, wt, wfm, wtip, wcan, woc, wblk, wtc, wcl>>

NEndLoop(w) ==
    /\ wpc[w] = "n_end"
    /\ Go(w, "n_eval")
    /\ wblk' = [wblk EXCEPT ![w] = FALSE]
    /\ UNCHANGED <<envV, sd, tV, cV, discC, err>>
    /\ UNCHANGED <<wtc, wcl, wres>> /\ UNCHANGED bodyUnch

NEndTimeout(w) ==
    /\ TimeoutOn /\ wpc[w] = "n_end"
    /\ Go(w, "fin") /\ Res(w, "null_timeout")
    /\ UNCHANGED <<envV, sd, tV, cV, discC, err>>
    /\ UNCHANGED <<wblk, wtc, wcl>> /\ UNCHANGED bodyUnch

WStep(w) ==
    \/ WFirst(w) \/ WFin(w)
    \/ G1(w) \/ G2(w) \/ S1(w) \/ S2(w) \/ K1(w)
    \/ D1(w) \/ DSync(w) \/ D2(w)
    \/ CWait(w) \/ CBuild(w)
    \/ TWait(w) \/ TTip(w)
    \/ NEnter(w) \/ NEval(w) \/ NTick(w) \/ NShut(w) \/ NBuild(w)
    \/ NEndLoop(w) \/ NEndTimeout(w)

ElStep == (\E w \in W : DiscCancel(w)) \/ DiscEnd

SdStep == SdInterrupt \/ SdFlush \/ ShutDisc \/ SdDisc \/ SdFree \/ SdExit

-----------------------------------------------------------------------------

Next ==
    \/ NewTip \/ FeeRise
    \/ \E w \in W, k \in WKinds, t \in T \cup {0}, f \in FeeModes \cup {"max"} : Issue(w, k, t, f)
    \/ \E t \in T : EvIntrW(t) \/ EvDrop(t) \/ AsyncFree(t)
    \/ \E c \in C : EvIntrM(c) \/ DiscStart(c)
    \/ \E w \in W : WStep(w) \/ TTimeout(w)
    \/ ElStep
    \/ SdSignal \/ SdStep

Spec == Init /\ [][Next]_vars

Blocked(w) == wpc[w] \in WaitPcs /\ wblk[w]

WakeChanges(w) ==
    LET t == wt[w] IN
    \/ TimeoutOn
    \/ /\ wpc[w] = "n_eval"
       /\ \/ intr[t] /\ Mut # "intr_ignored" /\ impl[t] = "live"
          \/ sd # "run"
          \/ tip # prev[t]
          \/ wfm[w] = "one" /\ fees >= tfee[t] + 1

Quiet ==
    /\ discC = 0
    /\ \A t \in T : ~(impl[t] = "live" /\ srv[t] = "gone")
    /\ \A w \in W : wpc[w] = "idle" \/ Blocked(w)
    /\ \/ sd \in {"run", "exit"}
       \/ sd = "freed" /\ \E w \in W : Blocked(w)

Settled ==
    /\ Quiet
    /\ \A w \in W : Blocked(w) => ~WakeChanges(w)
    /\ DisconnectOn => \A c \in C : conn[c] = "gone"


Fair ==
    /\ \A w \in W : WF_vars(WStep(w))
    /\ WF_vars(ElStep)
    /\ WF_vars(SdStep)
    /\ \A t \in T : WF_vars(AsyncFree(t))

LSpec == Spec /\ Fair

-----------------------------------------------------------------------------

Alive == err \cap {"uaf_impl", "null_impl"} = {}

NoChainReset == "chain_reset" \notin err

NoChainFreed == "chain_freed" \notin err

ShutdownSafe == NoChainReset /\ NoChainFreed

MutatesT(w) == wpc[w] = "s2"

NoBlockRace ==
    \A w1, w2 \in W :
        ~(w1 # w2 /\ wt[w1] # 0 /\ wt[w1] = wt[w2] /\ MutatesT(w1) /\ wpc[w2] \in {"g2", "s2"})

NoCancelSyncCycle ==
    ~(\E w \in W : CancelDue(w) /\ wcl[w] /\ wpc[w] = "d_sync")

Freshness == \A t \in T : impl[t] # "none" => prev[t] = born[t]

FreshOnTipWake ==
    \A w \in W : (wk[w] = "next" /\ wres[w] = "tip" /\ wnew[w] # 0) => prev[wnew[w]] # prev[wt[w]]

FeeJustified ==
    \A w \in W : (wres[w] = "fee" /\ wnew[w] # 0) => tfee[wnew[w]] >= tfee[wt[w]] + 1

NextDue(w) ==
    /\ wk[w] = "next" /\ wpc[w] # "idle" /\ wt[w] # 0
    /\ \/ intr[wt[w]]
       \/ tip # prev[wt[w]]
       \/ sd # "run"
       \/ (wfm[w] = "one" /\ fees > tfee[wt[w]])

TipDue(w) ==
    /\ wk[w] \in {"waittip", "create"} /\ wpc[w] # "idle"
    /\ (wk[w] = "create" \/ tip # wtip[w] \/ sd # "run" \/ intrM[WC(w)])

NextReturns == \A w \in W : [](NextDue(w) => <>(wpc[w] = "idle"))

TipWaitReturns == \A w \in W : [](TipDue(w) => <>(wpc[w] = "idle"))

ShutdownCompletes == [](sd # "run" => <>(sd = "exit"))

DisconnectReleases ==
    \A t \in T : []((impl[t] = "live" /\ owner[t] # 0 /\ conn[owner[t]] = "gone") => <>(impl[t] = "freed"))

SubmitHonest == [][\A w \in W : (wpc[w] = "s2" /\ wres'[w] = "acc") => tip' = tip + 1]_vars
DropReleases == \A t \in T : []((impl[t] = "live" /\ srv[t] # "none" /\ ~cap[t] /\ calls[t] = 0 /\ owner[t] # 0 /\ conn[owner[t]] = "up") => <>(impl[t] # "live"))

W_TipWake == ~(\E w \in W : wk[w] = "next" /\ wres[w] = "tip")
W_FeeWake == ~(\E w \in W : wres[w] = "fee")
W_Timeout == ~(\E w \in W : wres[w] = "null_timeout")
W_Interrupt == ~(\E w \in W : wres[w] = "null_intr")
W_ShutdownWaiter == ~(\E w \in W : wres[w] = "null_shut")
W_SubmitAccepted == ~(\E w \in W : wres[w] = "acc")
W_TimeoutAfterTip == ~(\E w \in W : wres[w] = "null_timeout" /\ tip # prev[wt[w]])
W_DestroyRejected == ~(\E w \in W : wk[w] = "destroy" /\ wres[w] = "err")
W_CallRejected == ~(\E w \in W : wk[w] # "destroy" /\ wres[w] = "err")
W_CleanExit == ~(sd = "exit")
W_CanceledWaiter == ~(\E w \in W : wk[w] = "next" /\ wcan[w] = "req" /\ wpc[w] = "n_eval")
W_TipWaitWake == ~(\E w \in W : wk[w] = "waittip" /\ wres[w] = "tip")
W_CreateNull == ~(\E w \in W : wk[w] = "create" /\ wres[w] = "null")
W_StaleTipFlag == ~(\E w \in W : wpc[w] = "n_build" /\ sd \in Running /\ wt[w] # 0 /\ ~wtc[w] /\ tip # prev[wt[w]])
W_FeeWakeOnNewTip == ~(\E w \in W : wres[w] = "fee" /\ wnew[w] # 0 /\ wt[w] # 0 /\ prev[wnew[w]] # prev[wt[w]])
W_TipDiscardedAtEnd == ~(\E w \in W : wpc[w] = "n_end" /\ wt[w] # 0 /\ tip # prev[wt[w]])

MaxTip == 1 + TipBudget + NT
TypeOK ==
    /\ tip \in 1..MaxTip
    /\ ext \in 0..TipBudget
    /\ fees \in 0..FeeBudget
    /\ sd \in {"run", "signal", "intr", "flushed", "disc", "freed", "exit"}
    /\ impl \in [T -> {"none", "live", "dying", "freed"}]
    /\ srv \in [T -> {"none", "live", "null", "gone"}]
    /\ prev \in [T -> 1..MaxTip]
    /\ tfee \in [T -> 0..FeeBudget]
    /\ born \in [T -> 1..MaxTip]
    /\ intr \in [T -> BOOLEAN]
    /\ owner \in [T -> 0..NC]
    /\ cap \in [T -> BOOLEAN]
    /\ subd \in [T -> BOOLEAN]
    /\ calls \in [T -> 0..NW]
    /\ tlock \in [T -> 0..NW]
    /\ intrM \in [C -> BOOLEAN]
    /\ conn \in [C -> {"up", "gone"}]
    /\ budget \in 0..CallBudget
    /\ wpc \in [W -> {"idle", "q", "fin", "g1", "g2", "s1", "s2", "k1", "d1", "d_sync", "d2", "c_wait", "c_build",
                      "t_wait", "t_tip", "n_enter", "n_eval", "n_shut", "n_build", "n_end"}]
    /\ wk \in [W -> {"none"} \cup WKinds]
    /\ wt \in [W -> 0..NT]
    /\ wfm \in [W -> {"max", "one"}]
    /\ wtip \in [W -> 0..MaxTip]
    /\ wblk \in [W -> BOOLEAN]
    /\ wtc \in [W -> BOOLEAN]
    /\ wcl \in [W -> BOOLEAN]
    /\ wcan \in [W -> {"none", "pending", "req"}]
    /\ woc \in [W -> BOOLEAN]
    /\ wres \in [W -> {"none", "err", "got", "acc", "rej", "checked", "destroyed", "null", "tmpl", "tip", "fee",
                       "null_intr", "null_shut", "null_timeout"}]
    /\ wnew \in [W -> 0..NT]
    /\ discC \in 0..NC
    /\ err \subseteq {"chain_reset", "chain_freed", "null_impl", "uaf_impl"}

=============================================================================
