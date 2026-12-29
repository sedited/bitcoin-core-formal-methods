---- MODULE MsgFlow_If ----
EXTENDS Integers, Naturals

CONSTANTS Peers, RecvCap, SendCap, TimeoutCap

VARIABLES absRecvBytes, absSendBytes, absPauseRecv, absPauseSend, absPauseAge, absDisc

absVars == <<absRecvBytes, absSendBytes, absPauseRecv, absPauseSend, absPauseAge, absDisc>>

RecvPaused(bytes, cap) == bytes > cap

SendPaused(bytes, cap) == bytes > cap

PauseTimedOut(elapsed, cap) == elapsed > cap

RecvBoundOk(bytes, cap, slack) == bytes <= cap + slack

SendBoundOk(bytes, cap, slack) == bytes <= cap + slack

AbsInit ==
    /\ absRecvBytes = [p \in Peers |-> 0]
    /\ absSendBytes = [p \in Peers |-> 0]
    /\ absPauseRecv = [p \in Peers |-> FALSE]
    /\ absPauseSend = [p \in Peers |-> FALSE]
    /\ absPauseAge = [p \in Peers |-> 0]
    /\ absDisc = [p \in Peers |-> FALSE]

AbsTypeOK ==
    /\ absRecvBytes \in [Peers -> Nat]
    /\ absSendBytes \in [Peers -> Nat]
    /\ absPauseRecv \in [Peers -> BOOLEAN]
    /\ absPauseSend \in [Peers -> BOOLEAN]
    /\ absPauseAge \in [Peers -> 0..(TimeoutCap + 1)]
    /\ absDisc \in [Peers -> BOOLEAN]

AbsPauseExact ==
    \A p \in Peers :
        /\ absPauseRecv[p] <=> RecvPaused(absRecvBytes[p], RecvCap)
        /\ absPauseSend[p] <=> SendPaused(absSendBytes[p], SendCap)

AbsPeerFlow(p) ==
    /\ p \in Peers /\ ~absDisc[p]
    /\ absPauseRecv'[p] = RecvPaused(absRecvBytes'[p], RecvCap)
    /\ absPauseSend'[p] = SendPaused(absSendBytes'[p], SendCap)
    /\ absPauseAge'[p] \in {0, absPauseAge[p]}
    /\ \A o \in Peers \ {p} :
         /\ absRecvBytes'[o] = absRecvBytes[o]
         /\ absSendBytes'[o] = absSendBytes[o]
         /\ absPauseRecv'[o] = absPauseRecv[o]
         /\ absPauseSend'[o] = absPauseSend[o]
         /\ absPauseAge'[o] = absPauseAge[o]
    /\ UNCHANGED absDisc

AbsDisconnect(p) ==
    /\ p \in Peers /\ ~absDisc[p]
    /\ absDisc' = [absDisc EXCEPT ![p] = TRUE]
    /\ absRecvBytes' = [absRecvBytes EXCEPT ![p] = 0]
    /\ absSendBytes' = [absSendBytes EXCEPT ![p] = 0]
    /\ absPauseRecv' = [absPauseRecv EXCEPT ![p] = FALSE]
    /\ absPauseSend' = [absPauseSend EXCEPT ![p] = FALSE]
    /\ UNCHANGED absPauseAge

AbsReconnect(p) ==
    /\ p \in Peers /\ absDisc[p]
    /\ absDisc' = [absDisc EXCEPT ![p] = FALSE]
    /\ absPauseAge' = [absPauseAge EXCEPT ![p] = 0]
    /\ UNCHANGED <<absRecvBytes, absSendBytes, absPauseRecv, absPauseSend>>

AbsTick ==
    /\ \A p \in Peers :
         /\ absPauseSend'[p] = SendPaused(absSendBytes'[p], SendCap)
         /\ absPauseAge'[p] = IF absDisc[p] THEN absPauseAge[p]
                              ELSE IF absPauseAge[p] < TimeoutCap + 1 THEN absPauseAge[p] + 1 ELSE TimeoutCap + 1
    /\ UNCHANGED <<absRecvBytes, absPauseRecv, absDisc>>

AbsNext ==
    \/ AbsTick
    \/ \E p \in Peers : AbsPeerFlow(p) \/ AbsDisconnect(p) \/ AbsReconnect(p)

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
