------------------------------ MODULE MpPeer ------------------------------
EXTENDS Naturals, Sequences, FiniteSets, Util

CONSTANTS N, Polite, EagerAnswer, NoChain

Reqs == 1..N
Servers == {"SW", "SWcb", "ST"}
Thr(s) == IF s = "ST" THEN "T" ELSE "W"
Active == {"queued", "posted", "running", "cb"}

VARIABLES
    alive,
    peerHas,
    localRef,
    st,
    tgt,
    ord,
    nextOrd,
    cbDone,
    repl,
    cbOrd,
    tOrd,
    slot,
    tState,
    tRepl,
    tRun,
    wStack,
    wExited,
    elpc,
    err

vars == <<alive, peerHas, localRef, st, tgt, ord, nextOrd, cbDone, repl, cbOrd, tOrd, slot,
          tState, tRepl, tRun, wStack, wExited, elpc, err>>

ordVars == <<cbOrd, tOrd>>

Init ==
    /\ alive = [s \in Servers |-> s = "SW"]
    /\ peerHas = [s \in Servers |-> s = "SW"]
    /\ localRef = [s \in Servers |-> FALSE]
    /\ st = [r \in Reqs |-> "none"]
    /\ tgt = [r \in Reqs |-> "SW"]
    /\ ord = [r \in Reqs |-> 0]
    /\ nextOrd = 1
    /\ cbDone = [r \in Reqs |-> FALSE]
    /\ repl = [r \in Reqs |-> FALSE]
    /\ cbOrd = [r \in Reqs |-> 0]
    /\ tOrd = 0
    /\ slot = [t \in {"T", "W"} |-> 0]
    /\ tState = "idle" /\ tRepl = FALSE /\ tRun = 0
    /\ wStack = <<>> /\ wExited = FALSE
    /\ elpc = "idle"
    /\ err = {}

Exited(t) == IF t = "T" THEN tState = "exited" ELSE wExited
Outstanding(s) == {r \in Reqs : tgt[r] = s /\ st[r] \in Active}
SentSinceActive(o) == \E q \in Reqs : ord[q] >= o /\ st[q] \in Active
NestedFree == IF wStack = <<>> THEN FALSE
              ELSE st[wStack[Len(wStack)]] = "cb" /\ ~SentSinceActive(cbOrd[wStack[Len(wStack)]])
ELFree == elpc = "idle"

-----------------------------------------------------------------------------

PeerSend(r, s) ==
    /\ ELFree /\ st[r] = "none" /\ alive[s] /\ peerHas[s]
    /\ Polite => CASE s = "SW"   -> Outstanding("SW") = {} \/ NestedFree
                   [] s = "SWcb" -> FALSE
                   [] s = "ST"   -> tState = "calling" /\ ~SentSinceActive(tOrd)
    /\ st' = [st EXCEPT ![r] = "queued"] /\ tgt' = [tgt EXCEPT ![r] = s]
    /\ ord' = [ord EXCEPT ![r] = nextOrd] /\ nextOrd' = nextOrd + 1
    /\ UNCHANGED <<alive, peerHas, localRef, cbDone, repl, slot, tState, tRepl, tRun,
                   wStack, wExited, elpc, err>>
    /\ UNCHANGED ordVars

PeerRelease(s) ==
    /\ peerHas[s]
    /\ Polite => (s = "SW" /\ Outstanding("SW") = {})
    /\ peerHas' = [peerHas EXCEPT ![s] = FALSE]
    /\ UNCHANGED <<alive, localRef, st, tgt, ord, nextOrd, cbDone, repl, slot, tState,
                   tRepl, tRun, wStack, wExited, elpc, err>>
    /\ UNCHANGED ordVars

PeerGetName(s) ==
    /\ ~Polite /\ ELFree /\ alive[s] /\ peerHas[s]
    /\ err' = err \cup Flag(Exited(Thr(s)), "thread_context_after_exit")
    /\ UNCHANGED <<alive, peerHas, localRef, st, tgt, ord, nextOrd, cbDone, repl, slot,
                   tState, tRepl, tRun, wStack, wExited, elpc>>
    /\ UNCHANGED ordVars

PeerAnswerT ==
    /\ tState = "calling" /\ ~tRepl
    /\ (Polite /\ ~EagerAnswer) => ~SentSinceActive(tOrd)
    /\ tRepl' = TRUE
    /\ peerHas' = IF Polite THEN [peerHas EXCEPT !["ST"] = FALSE] ELSE peerHas
    /\ UNCHANGED <<alive, localRef, st, tgt, ord, nextOrd, cbDone, repl, slot, tState,
                   tRun, wStack, wExited, elpc, err>>
    /\ UNCHANGED ordVars

PeerAnswerW(r) ==
    /\ st[r] = "cb" /\ ~repl[r]
    /\ Polite => ~SentSinceActive(cbOrd[r])
    /\ repl' = [repl EXCEPT ![r] = TRUE]
    /\ peerHas' = IF Polite THEN [peerHas EXCEPT !["SWcb"] = FALSE] ELSE peerHas
    /\ UNCHANGED <<alive, localRef, st, tgt, ord, nextOrd, cbDone, slot, tState, tRepl,
                   tRun, wStack, wExited, elpc, err>>
    /\ UNCHANGED ordVars

-----------------------------------------------------------------------------

Before(q, r) == tgt[q] = tgt[r] /\ ord[q] # 0 /\ ord[q] < ord[r]
ChainReady(r) == \A q \in Reqs : Before(q, r) => st[q] \notin {"queued", "posted", "dropped", "rejected"}
ChainBroken(r) == \E q \in Reqs : Before(q, r) /\ st[q] \in {"dropped", "rejected"}

Dispatch(r) ==
    /\ ELFree /\ st[r] = "queued" /\ (NoChain \/ ChainReady(r))
    /\ LET t == Thr(tgt[r]) IN
       /\ err' = err \cup Flag(Exited(t), "thread_context_after_exit")
                     \cup Flag(~Exited(t) /\ slot[t] # 0, "posted_false")
       /\ IF Exited(t) \/ slot[t] # 0
             THEN st' = [st EXCEPT ![r] = "lost"] /\ slot' = slot
             ELSE st' = [st EXCEPT ![r] = "posted"] /\ slot' = [slot EXCEPT ![t] = r]
    /\ UNCHANGED <<alive, peerHas, localRef, tgt, ord, nextOrd, cbDone, repl, tState, tRepl,
                   tRun, wStack, wExited, elpc>>
    /\ UNCHANGED ordVars

Rejected(r) ==
    /\ ELFree /\ st[r] = "queued" /\ ChainBroken(r)
    /\ st' = [st EXCEPT ![r] = "rejected"]
    /\ UNCHANGED <<alive, peerHas, localRef, tgt, ord, nextOrd, cbDone, repl, slot, tState, tRepl,
                   tRun, wStack, wExited, elpc, err>>
    /\ UNCHANGED ordVars

ServerDestroy(s) ==
    /\ ELFree /\ alive[s] /\ ~peerHas[s] /\ ~localRef[s] /\ Outstanding(s) = {}
    /\ alive' = [alive EXCEPT ![s] = FALSE]
    /\ IF s = "SW" /\ ~wExited
          THEN /\ err' = err \cup Flag(slot["W"] # 0, "assert_m_fn")
               /\ localRef' = [localRef EXCEPT !["SWcb"] = FALSE]
               /\ elpc' = "joining"
          ELSE UNCHANGED <<err, localRef, elpc>>
    /\ UNCHANGED <<peerHas, st, tgt, ord, nextOrd, cbDone, repl, slot, tState, tRepl, tRun,
                   wStack, wExited>>
    /\ UNCHANGED ordVars

Joined ==
    /\ elpc = "joining" /\ wStack = <<>>
    /\ wExited' = TRUE /\ elpc' = "idle"
    /\ UNCHANGED <<alive, peerHas, localRef, st, tgt, ord, nextOrd, cbDone, repl, slot,
                   tState, tRepl, tRun, wStack, err>>
    /\ UNCHANGED ordVars

-----------------------------------------------------------------------------

TCall ==
    /\ ELFree /\ tState = "idle"
    /\ tState' = "calling" /\ tRepl' = FALSE /\ tOrd' = nextOrd
    /\ alive' = [alive EXCEPT !["ST"] = TRUE]
    /\ localRef' = [localRef EXCEPT !["ST"] = TRUE]
    /\ peerHas' = [peerHas EXCEPT !["ST"] = TRUE]
    /\ UNCHANGED <<st, tgt, ord, nextOrd, cbDone, repl, slot, tRun, wStack, wExited, elpc, err, cbOrd>>

TReturn ==
    /\ tState = "calling" /\ tRepl /\ tRun = 0
    /\ tState' = "idle"
    /\ UNCHANGED <<alive, peerHas, localRef, st, tgt, ord, nextOrd, cbDone, repl, slot, tRepl,
                   tRun, wStack, wExited, elpc, err>>
    /\ UNCHANGED ordVars

TExit ==
    /\ tState = "idle"
    /\ tState' = "exited"
    /\ localRef' = [localRef EXCEPT !["ST"] = FALSE]
    /\ err' = err \cup Flag(slot["T"] # 0, "request_destroyed_off_loop")
    /\ st' = IF slot["T"] # 0 THEN [st EXCEPT ![slot["T"]] = "dropped"] ELSE st
    /\ slot' = [slot EXCEPT !["T"] = 0]
    /\ UNCHANGED <<alive, peerHas, tgt, ord, nextOrd, cbDone, repl, tRepl, tRun, wStack,
                   wExited, elpc>>
    /\ UNCHANGED ordVars

TTake ==
    /\ ELFree /\ tState = "calling" /\ tRun = 0 /\ slot["T"] # 0
    /\ tRun' = slot["T"] /\ st' = [st EXCEPT ![slot["T"]] = "running"]
    /\ slot' = [slot EXCEPT !["T"] = 0]
    /\ UNCHANGED <<alive, peerHas, localRef, tgt, ord, nextOrd, cbDone, repl, tState, tRepl,
                   wStack, wExited, elpc, err>>
    /\ UNCHANGED ordVars

TFinish ==
    /\ ELFree /\ tRun # 0
    /\ st' = [st EXCEPT ![tRun] = "done"] /\ tRun' = 0
    /\ UNCHANGED <<alive, peerHas, localRef, tgt, ord, nextOrd, cbDone, repl, slot, tState,
                   tRepl, wStack, wExited, elpc, err>>
    /\ UNCHANGED ordVars

WWaiting == ~wExited /\ IF wStack = <<>> THEN TRUE ELSE st[wStack[Len(wStack)]] = "cb"

WTake ==
    /\ ELFree /\ WWaiting /\ slot["W"] # 0
    /\ wStack' = Append(wStack, slot["W"]) /\ st' = [st EXCEPT ![slot["W"]] = "running"]
    /\ slot' = [slot EXCEPT !["W"] = 0]
    /\ UNCHANGED <<alive, peerHas, localRef, tgt, ord, nextOrd, cbDone, repl, tState, tRepl,
                   tRun, wExited, elpc, err>>
    /\ UNCHANGED ordVars

WCallback ==
    /\ ELFree /\ wStack # <<>>
    /\ LET r == wStack[Len(wStack)] IN
       /\ st[r] = "running" /\ ~cbDone[r]
       /\ st' = [st EXCEPT ![r] = "cb"] /\ cbDone' = [cbDone EXCEPT ![r] = TRUE]
       /\ cbOrd' = [cbOrd EXCEPT ![r] = nextOrd]
    /\ alive' = [alive EXCEPT !["SWcb"] = TRUE]
    /\ localRef' = [localRef EXCEPT !["SWcb"] = TRUE]
    /\ peerHas' = [peerHas EXCEPT !["SWcb"] = TRUE]
    /\ UNCHANGED <<tgt, ord, nextOrd, repl, slot, tState, tRepl, tRun, wStack, wExited, elpc, err, tOrd>>

WCallbackReturns ==
    /\ wStack # <<>>
    /\ LET r == wStack[Len(wStack)] IN
       /\ st[r] = "cb" /\ repl[r]
       /\ st' = [st EXCEPT ![r] = "running"]
    /\ UNCHANGED <<alive, peerHas, localRef, tgt, ord, nextOrd, cbDone, repl, slot, tState,
                   tRepl, tRun, wStack, wExited, elpc, err>>
    /\ UNCHANGED ordVars

WFinish ==
    /\ ELFree /\ wStack # <<>>
    /\ LET r == wStack[Len(wStack)] IN
       /\ st[r] = "running"
       /\ st' = [st EXCEPT ![r] = "done"]
    /\ wStack' = SubSeq(wStack, 1, Len(wStack) - 1)
    /\ UNCHANGED <<alive, peerHas, localRef, tgt, ord, nextOrd, cbDone, repl, slot, tState,
                   tRepl, tRun, wExited, elpc, err>>
    /\ UNCHANGED ordVars

-----------------------------------------------------------------------------

Next ==
    \/ \E r \in Reqs, s \in Servers : PeerSend(r, s)
    \/ \E s \in Servers : PeerRelease(s) \/ PeerGetName(s) \/ ServerDestroy(s)
    \/ PeerAnswerT \/ \E r \in Reqs : PeerAnswerW(r) \/ Dispatch(r) \/ Rejected(r)
    \/ Joined \/ TCall \/ TReturn \/ TExit \/ TTake \/ TFinish
    \/ WTake \/ WCallback \/ WCallbackReturns \/ WFinish

Spec == Init /\ [][Next]_vars

NoErrors == err = {}
NoPostedFalse == "posted_false" \notin err
NoThreadContextAfterExit == "thread_context_after_exit" \notin err
NoRequestDestroyedOffLoop == "request_destroyed_off_loop" \notin err
NoAssertMfn == "assert_m_fn" \notin err

NoSameServerLoss ==
    [][\A r \in Reqs : (st[r] = "queued" /\ st'[r] = "lost")
                       => (Exited(Thr(tgt[r])) \/ tgt[slot[Thr(tgt[r])]] # tgt[r])]_vars
NoJoinOfBusyWorker == ~(elpc = "joining" /\ wStack # <<>>)

NoDanglingSlot == \A t \in {"T", "W"} : slot[t] # 0 => st[slot[t]] = "posted"

NoStaleRunning == tRun # 0 => st[tRun] = "running"

NoActiveAfterWorkerExit == wExited => (slot["W"] = 0 /\ wStack = <<>>)

NoDoubleRun == tRun = 0 \/ (\A i \in 1..Len(wStack) : wStack[i] # tRun)

WStackWellFormed ==
    \A i \in 1..Len(wStack) :
        /\ i = Len(wStack) => st[wStack[i]] \in {"running", "cb"}
        /\ i < Len(wStack) => st[wStack[i]] = "cb"

NoActiveOnDeadServer == \A r \in Reqs : st[r] \in Active => alive[tgt[r]]

NoJoinWhileWorkerPosted == elpc = "joining" => slot["W"] = 0

W_Callback == ~(\E r \in Reqs : st[r] = "cb")
W_NestedRequest == ~(Len(wStack) >= 2)
W_ThreadRunsCallback == ~(tRun # 0)
W_WorkerJoined == ~wExited
W_ThreadExitedAfterCall == ~(tState = "exited" /\ tOrd # 0)

TypeOK ==
    /\ alive \in [Servers -> BOOLEAN]
    /\ peerHas \in [Servers -> BOOLEAN]
    /\ localRef \in [Servers -> BOOLEAN]
    /\ st \in [Reqs -> {"none", "queued", "posted", "running", "cb", "done", "lost", "dropped", "rejected"}]
    /\ tgt \in [Reqs -> Servers]
    /\ ord \in [Reqs -> 0..N]
    /\ nextOrd \in 1..N + 1
    /\ cbDone \in [Reqs -> BOOLEAN]
    /\ repl \in [Reqs -> BOOLEAN]
    /\ cbOrd \in [Reqs -> 0..N + 1]
    /\ tOrd \in 0..N + 1
    /\ slot \in [{"T", "W"} -> 0..N]
    /\ tState \in {"idle", "calling", "exited"}
    /\ tRepl \in BOOLEAN
    /\ tRun \in 0..N
    /\ wStack \in Seq(Reqs)
    /\ wExited \in BOOLEAN
    /\ elpc \in {"idle", "joining"}
    /\ err \subseteq {"thread_context_after_exit", "posted_false", "assert_m_fn", "request_destroyed_off_loop"}
    /\ Len(wStack) <= N

=============================================================================
