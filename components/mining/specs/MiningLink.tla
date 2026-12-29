---- MODULE MiningLink ----
EXTENDS Mining

VARIABLE settled

Upd == settled' = Settled'

NewTipL == NewTip /\ Upd
FeeRiseL == FeeRise /\ Upd
IssueL(w, k, t, f) == (NC > 1 \/ \A u \in 1..(w - 1) : wk[u] # "none") /\ Issue(w, k, t, f) /\ Upd
EvIntrWL(t) == EvIntrW(t) /\ Upd
EvDropL(t) == EvDrop(t) /\ Upd
EvIntrML(c) == EvIntrM(c) /\ Upd
SdSignalL == SdSignal /\ Upd

InternalL ==
    /\ \/ \E t \in T : AsyncFree(t)
       \/ \E c \in C : DiscStart(c)
       \/ \E w \in W : WStep(w) \/ TTimeout(w)
       \/ ElStep
       \/ SdStep
    /\ Upd

LinkInit == Init /\ settled = Settled

LinkNext ==
    \/ NewTipL \/ FeeRiseL
    \/ \E w \in W, k \in WKinds, t \in T \cup {0}, f \in FeeModes \cup {"max"} : IssueL(w, k, t, f)
    \/ \E t \in T : EvIntrWL(t) \/ EvDropL(t)
    \/ \E c \in C : EvIntrML(c)
    \/ SdSignalL
    \/ InternalL

LinkSpec == LinkInit /\ [][LinkNext]_<<vars, settled>>

====
