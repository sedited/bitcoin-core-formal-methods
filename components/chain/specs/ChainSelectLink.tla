--------------------------- MODULE ChainSelectLink ---------------------------
EXTENDS ChainSelect

Defined == "SeqChangedInSet" \notin flags

ActHdr(b) == Defined /\ RecvHeader(b) /\ abc = "idle" /\ inv = "idle"
ActBlk(b) == Defined /\ RecvBlock(b) /\ abc = "idle" /\ inv = "idle"
ActEarly(b) == Defined /\ RecvEarlyBad(b) /\ abc = "idle" /\ inv = "idle"
ActMut(b) == Defined /\ RecvMutatedBlock(b) /\ abc = "idle" /\ inv = "idle"
ActInv(b) == Defined /\ ActInvQuiesce(b)
ActRecon(b) == Defined /\ Reconsider(b) /\ abc = "idle" /\ inv = "idle"
ActPrec(b) == Defined /\ ActPrecQuiesce(b)
ActABC == Defined /\ ActABCQuiesce
ActFlush == Defined /\ ActFlushQuiesce
ActPrune(b) == Defined /\ ActPruneQuiesce(b)
ActFlushCrash ==
    /\ Defined /\ LockFree /\ abc = "idle" /\ inv = "idle" /\ nRestart < MaxRestart
    /\ disk.tip # tip
    /\ disk' = [disk EXCEPT !.hdr = hdr, !.data = data, !.undo = undo, !.ntx = ntx, !.scr = scr,
                            !.failed = failed, !.marker = <<tip, disk.tip>>, !.unl = {}]
    /\ fl' = "coins"
    /\ UNCHANGED <<idxVars, tip, havePruned, pending, abcVars, invVars, halted, cntVars, flags, sfVars, bcVars>>
ActCorruptRestart ==
    /\ Defined /\ LockFree /\ abc = "idle" /\ inv = "idle" /\ nRestart < MaxRestart
    /\ disk.hdr \ AOS[disk.tip] # {}
    /\ flags' = flags \cup {"VerifyFailed"}
    /\ halted' = TRUE /\ abc' = "idle" /\ mw' = NoBlock /\ startTip' = 0 /\ oldTip' = 0 /\ connected' = FALSE
    /\ inv' = "idle" /\ invT' = 0 /\ invH' = {} /\ invMark' = 0 /\ invWas' = FALSE /\ invD' = 0 /\ fl' = "none"
    /\ nRestart' = MaxRestart
    /\ UNCHANGED <<idxVars, tip, havePruned, pending, disk, nPrune, nInv, nRecon, nPrec, nSysErr, sfVars, bcVars>>
ActConnectFail ==
    /\ Defined /\ LockFree /\ abc = "idle" /\ inv = "idle" /\ nSysErr < MaxSysErr
    /\ pending /\ cand # {}
    /\ LET best == Best(cand)
           path == {a \in AOS[best] : ~InChain(a)}
       IN /\ best # tip /\ (\A a \in path : a \in data /\ a \notin Bad /\ a \notin failed)
          /\ LET b == CHOOSE x \in path : Par[x] = tip
             IN /\ scr' = scr \cup {b} /\ undo' = undo \cup {b}
                /\ halted' = TRUE /\ nSysErr' = nSysErr + 1 /\ pending' = FALSE
    /\ UNCHANGED <<hdr, data, ntx, ctc, failed, cand, unl, seq, nextSeq, nextRev, lastPrecWork, ord, tip,
                   havePruned, bh, bestInv, abcVars, invVars, diskVars, nPrune, nInv, nRecon, nPrec, nRestart, flags, sfVars, bcVars>>
ActDiscFail ==
    /\ Defined /\ LockFree /\ abc = "idle" /\ inv = "idle" /\ nSysErr < MaxSysErr
    /\ tip # 0 /\ tip \in data /\ tip \in undo /\ disk.tip = tip
    /\ halted' = TRUE /\ nSysErr' = nSysErr + 1 /\ pending' = TRUE
    /\ UNCHANGED <<idxVars, tip, havePruned, abcVars, invVars, diskVars,
                   nPrune, nInv, nRecon, nPrec, nRestart, flags, sfVars, bcVars>>
ActRestart == Defined /\ Restart /\ fl \in {"none", "coins"} /\ abc = "idle" /\ inv = "idle"

HavePrunedMonotonic == [][havePruned => havePruned']_vars
DiskTipMatchesAfterCleanRestart ==
    [][fl = "none" /\ nRestart' > nRestart /\ ~("ReplayFailed" \in flags' \/ "VerifyFailed" \in flags') => tip' = disk.tip]_vars
FlushedTipValid ==
    (LockFree /\ abc = "idle" /\ inv = "idle" /\ fl = "none" /\ ~halted /\ disk.tip = tip) =>
        \A a \in AOS[tip] : a \in disk.hdr /\ a \notin disk.failed
=============================================================================
