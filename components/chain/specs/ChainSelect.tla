---------------------------- MODULE ChainSelect ----------------------------
EXTENDS Integers, FiniteSets, BlockTree

CONSTANTS Bad,
          EarlyBad,
          Keep,
          MaxPrune, MaxInv, MaxRecon, MaxPrec, MaxRestart, MaxSysErr,
          FMWCUnlinkOn,
          PruneCandOn,
          InvHighpowOn,
          InvCleanupOn,
          PreciousEraseOn,
          PruneKeepUnlinkedOn,
          ReReceiveEraseOn,
          KeepSeqOn,
          InvArrivalsOn,
          RpcDuringInvOn,
          FreeOrderOn,
          PruneBelowCoinsOn,
          SkipF8On,
          PruneAfterCoinsOn,
          RollbackFailedOn,
          FreeTieOn,
          AllocOrdOn,
          CheckDepth,
          MaxFlushErr, FlushErrSites, Fix36735On,
          SoftForkOn, MutatedOn, VBSignal, VBPeriod, VBThreshold, VBTimeout, SFViolators, MutatedBlocks,
          Mut

Blocks == 0..(N-1)
TC == [b \in Blocks |-> {c \in Blocks : CW[c] = CW[b]}]
MaxTie == CHOOSE k \in 1..N : /\ \A b \in Blocks : Cardinality(TC[b]) <= k
                              /\ \E b \in Blocks : Cardinality(TC[b]) = k
FixedOrd == [b \in Blocks |-> Cardinality({c \in TC[b] : c < b})]
Ords == IF FreeTieOn
        THEN {o \in [Blocks -> 0..(MaxTie - 1)] :
                \A a, b \in Blocks : (a # b /\ CW[a] = CW[b] => o[a] # o[b]) /\ o[a] < Cardinality(TC[a])}
        ELSE {FixedOrd}
InitOrds == IF FreeOrderOn \/ AllocOrdOn THEN {FixedOrd} ELSE Ords
SeqNormOn == FreeOrderOn /\ Mut # "seq"
NormSeq(s) == [x \in Blocks |-> IF s[x] < 2 THEN s[x] ELSE 2 + Cardinality({y \in TC[x] : s[y] >= 2 /\ s[y] < s[x]})]
NormOrdSeq(s, o) == [x \in Blocks |-> Cardinality({y \in TC[x] : s[y] < s[x] \/ (s[y] = s[x] /\ o[y] < o[x])})]

VARIABLES hdr,
          data,
          undo,
          ntx,
          scr,
          ctc,
          failed,
          cand,
          unl,
          seq, nextSeq, nextRev, lastPrecWork,
          tip, havePruned, pending, bh, bestInv,
          abc, mw, startTip, oldTip, connected,
          inv, invT, invH, invMark, invWas, invD,
          disk,
          fl,
          halted,
          nPrune, nInv, nRecon, nPrec, nRestart, nSysErr,
          flags,
          ord,
          vbState, vbSince,
          mutDrop, bcPoison

vars == <<hdr, data, undo, ntx, scr, ctc, failed, cand, unl, seq, nextSeq, nextRev, lastPrecWork, tip, havePruned,
          pending, bh, bestInv, abc, mw, startTip, oldTip, connected, inv, invT, invH, invMark, invWas, invD, disk, fl, halted,
          nPrune, nInv, nRecon, nPrec, nRestart, nSysErr, flags, ord, vbState, vbSince, mutDrop, bcPoison>>
sfVars == <<vbState, vbSince>>
bcVars == <<mutDrop, bcPoison>>
diskVars == <<disk, fl>>
abcVars == <<abc, mw, startTip, oldTip, connected>>
invVars == <<inv, invT, invH, invMark, invWas, invD>>
cntVars == <<nPrune, nInv, nRecon, nPrec, nRestart, nSysErr>>
idxVars == <<hdr, data, undo, ntx, scr, ctc, failed, cand, unl, seq, nextSeq, nextRev, lastPrecWork, bh, bestInv, ord>>

InChain(b) == b \in AOS[tip]
LessSO(s, o, a, b) == CW[a] < CW[b] \/ (CW[a] = CW[b] /\ (s[a] > s[b] \/ (s[a] = s[b] /\ o[a] > o[b])))
LessS(s, a, b) == LessSO(s, ord, a, b)
Less(a, b) == LessS(seq, a, b)
Best(S) == CHOOSE x \in S : \A y \in S : ~Less(x, y)
IsValidTx(b) == b \in ntx /\ b \notin failed
LockFree == ~halted /\ fl = "none" /\ abc \notin {"fmwc", "check", "ready", "disc", "connect"} /\ inv # "mark"
MaxCW(S) == CHOOSE b \in S : \A c \in S : CW[c] <= CW[b]
DetBHOn == FreeOrderOn /\ Mut # "bh" /\ Mut # "faildesc" /\ ~InvArrivalsOn /\ ~RpcDuringInvOn
MinId(S) == CHOOSE x \in S : \A y \in S : x <= y
CanonBHTie(b, S) ==
    IF DetBHOn /\ b \in S /\ \A c \in S : CW[c] <= CW[b]
    THEN MinId({x \in S : CW[x] = CW[b]})
    ELSE b
CanonBHTieSet(B, S) == {CanonBHTie(b, S) : b \in B}
MaxCWSet(S) == IF FreeOrderOn THEN {b \in S : \A c \in S : CW[c] <= CW[b]} ELSE {MaxCW(S)}
UpdBestInv(cur, x) == IF FreeOrderOn THEN NoBlock ELSE IF cur = NoBlock \/ CW[x] > CW[cur] THEN x ELSE cur
RecalcBH(f, t) == IF \A b \in hdr \ f : CW[b] <= CW[t] THEN {t} ELSE MaxCWSet(hdr \ f)
BHAfterInvalid(x, f, t) == IF x \in AOS[bh] THEN RecalcBH(f, t) ELSE {bh}
DiskIndexIsCurrent == /\ disk.hdr = hdr /\ disk.data = data /\ disk.undo = undo /\ disk.ntx = ntx
                      /\ disk.scr = scr /\ disk.failed = failed
Halt == /\ halted' = TRUE /\ pending' = FALSE /\ abc' = "idle" /\ mw' = NoBlock /\ startTip' = 0 /\ oldTip' = 0 /\ connected' = FALSE
FOn == MaxFlushErr > 0
SwOn == FOn /\ "switch" \in FlushErrSites
StOn == FOn /\ "state" \in FlushErrSites
InitDisk == [hdr |-> {0}, data |-> {0}, undo |-> {}, ntx |-> {0}, scr |-> {}, failed |-> {}, tip |-> 0,
             marker |-> <<>>, dur |-> {0}, udur |-> {}, files |-> {0}, cur |-> {0}, unl |-> {}, nerr |-> 0]
TiedAtReload(H, C, F, T) ==
    IF InvArrivalsOn /\ nInv < MaxInv THEN Blocks
    ELSE LET B == (IF Mut = "ctc" THEN H ELSE C) \ (IF nRecon = MaxRecon THEN F ELSE {})
         IN {b \in B : \E c \in B \ {b} : CW[c] = CW[b] /\ (Mut = "loadtie" \/ ((b \in AOS[T]) = (c \in AOS[T])))}
ReloadOrds(H, C, F, T) ==
    IF AllocOrdOn THEN {FixedOrd}
    ELSE IF FreeOrderOn /\ FreeTieOn THEN {o \in Ords : \A b \in Blocks \ TiedAtReload(H, C, F, T) : o[b] = FixedOrd[b]}
    ELSE Ords

VB == INSTANCE VersionBits_If WITH
    Blocks <- Blocks,
    absKnown <- hdr,
    absState <- vbState,
    absSince <- vbSince

BC == INSTANCE BlockCheck_If WITH
    Blocks <- Blocks,
    absHdrOk <- hdr,
    absMutatedDropped <- mutDrop,
    absInvalidPoisoned <- bcPoison

MutPoisonOnMutated == Mut = "MutPoisonOnMutated"
VBWindow(b) == {a \in AOS[b] : Height[a] > Height[b] - VBPeriod}
VBSigCount(b) == Cardinality(VBWindow(b) \cap VBSignal)
VBStepState(prevState, b) ==
    IF (Height[b] + 1) % VBPeriod # 0 THEN prevState
    ELSE CASE prevState = "DEFINED" -> "STARTED"
           [] prevState = "STARTED" -> IF VBSigCount(b) >= VBThreshold THEN "LOCKED_IN"
                                       ELSE IF Height[b] >= VBTimeout THEN "FAILED"
                                       ELSE "STARTED"
           [] prevState = "LOCKED_IN" -> "ACTIVE"
           [] OTHER -> prevState
InitVB0 == IF SoftForkOn THEN VBStepState("DEFINED", 0) ELSE "DEFINED"
SoftForkActiveFor(b) == SoftForkOn /\ VB!AbsActiveAt(vbState, Par, NoBlock, FALSE, b)
IsEarlyBad(b) == b \in EarlyBad \/ (SoftForkActiveFor(b) /\ b \in SFViolators)

Init ==
    /\ hdr = {0} /\ data = {0} /\ undo = {} /\ ntx = {0} /\ scr = {} /\ ctc = {0} /\ failed = {} /\ cand = {0}
    /\ unl = {} /\ seq = [b \in Blocks |-> IF b = 0 THEN 2 ELSE 1] /\ nextSeq = (IF SeqNormOn THEN 2 + MaxTie ELSE 3) /\ nextRev = -1
    /\ lastPrecWork = 0 /\ tip = 0 /\ havePruned = FALSE /\ pending = FALSE /\ bh = 0 /\ bestInv = NoBlock
    /\ abc = "idle" /\ mw = NoBlock /\ startTip = 0 /\ oldTip = 0 /\ connected = FALSE
    /\ inv = "idle" /\ invT = 0 /\ invH = {} /\ invMark = 0 /\ invWas = FALSE /\ invD = 0
    /\ disk = InitDisk
    /\ fl = "none"
    /\ halted = FALSE
    /\ nPrune = 0 /\ nInv = 0 /\ nRecon = 0 /\ nPrec = 0 /\ nRestart = 0 /\ nSysErr = 0 /\ flags = {}
    /\ ord \in InitOrds
    /\ vbState = [b \in Blocks |-> IF b = 0 THEN InitVB0 ELSE "DEFINED"]
    /\ vbSince = [b \in Blocks |-> IF b = 0 /\ InitVB0 # "DEFINED" THEN 1 ELSE 0]
    /\ mutDrop = {}
    /\ bcPoison = {}

-----------------------------------------------------------------------------
NextOrd(b) == LET T == {c \in hdr : CW[c] = CW[b]}
              IN IF T = {} THEN 0 ELSE 1 + (CHOOSE m \in {ord[c] : c \in T} : \A c \in T : ord[c] <= m)
RecvHeader(b) ==
    /\ LockFree /\ (InvArrivalsOn \/ inv = "idle")
    /\ b \notin hdr /\ b # 0 /\ Par[b] \in hdr /\ Par[b] \notin failed
    /\ hdr' = hdr \cup {b}
    /\ bh' = CanonBHTie(IF CW[bh] < CW[b] /\ Mut # "bh" THEN b ELSE bh, hdr' \ failed)
    /\ ord' = IF AllocOrdOn THEN [ord EXCEPT ![b] = NextOrd(b)] ELSE ord
    /\ IF SoftForkOn
       THEN LET s == VBStepState(vbState[Par[b]], b)
                sh == IF s = vbState[Par[b]] THEN vbSince[Par[b]] ELSE Height[b] + 1
            IN /\ vbState' = [vbState EXCEPT ![b] = s]
               /\ vbSince' = [vbSince EXCEPT ![b] = sh]
       ELSE UNCHANGED sfVars
    /\ UNCHANGED <<data, undo, ntx, scr, ctc, failed, cand, unl, seq, nextSeq, nextRev, lastPrecWork, bestInv, tip,
                   havePruned, pending, abcVars, invVars, diskVars, halted, cntVars, flags, bcVars>>

RecvEarlyBad(b) ==
    /\ LockFree /\ (InvArrivalsOn \/ inv = "idle")
    /\ IsEarlyBad(b) /\ b \in hdr /\ b \notin data /\ b \notin failed /\ b # 0
    /\ LET f1 == failed \cup {b} \cup Desc(hdr, b)
       IN /\ failed' = f1
          /\ bh' \in CanonBHTieSet(BHAfterInvalid(b, f1, tip), hdr \ f1)
          /\ bestInv' = UpdBestInv(bestInv, b)
          /\ cand' = cand \ {b}
    /\ bcPoison' = IF SoftForkOn \/ MutatedOn THEN bcPoison \cup {b} ELSE bcPoison
    /\ UNCHANGED <<hdr, data, undo, ntx, scr, ctc, unl, seq, nextSeq, nextRev, lastPrecWork, ord, tip, havePruned,
                   pending, abcVars, invVars, diskVars, halted, cntVars, flags, sfVars, mutDrop>>

RecvMutatedBlock(b) ==
    /\ MutatedOn
    /\ LockFree /\ (InvArrivalsOn \/ inv = "idle")
    /\ b \in MutatedBlocks /\ b \in hdr /\ b \notin data /\ b \notin failed /\ b # 0
    /\ b \notin mutDrop /\ ~IsEarlyBad(b)
    /\ mutDrop' = mutDrop \cup {b}
    /\ IF MutPoisonOnMutated
       THEN LET f1 == failed \cup {b} \cup Desc(hdr, b)
            IN /\ failed' = f1
               /\ bcPoison' = bcPoison \cup {b}
               /\ bh' \in CanonBHTieSet(BHAfterInvalid(b, f1, tip), hdr \ f1)
               /\ bestInv' = UpdBestInv(bestInv, b)
               /\ cand' = cand \ {b}
       ELSE UNCHANGED <<failed, bcPoison, bh, bestInv, cand>>
    /\ UNCHANGED <<hdr, data, undo, ntx, scr, ctc, unl, seq, nextSeq, nextRev, lastPrecWork, ord, tip, havePruned,
                   pending, abcVars, invVars, diskVars, halted, cntVars, flags, sfVars>>

RecvDisk(b) ==
    IF ~FOn THEN UNCHANGED <<disk, halted>>
    ELSE \/ /\ disk' = [disk EXCEPT !.files = @ \cup {b}, !.cur = IF SwOn THEN @ \cup {b} ELSE @]
            /\ UNCHANGED halted
         \/ /\ SwOn /\ disk.cur # {}
            /\ disk' = [disk EXCEPT !.files = @ \cup {b}, !.dur = @ \cup disk.cur, !.cur = {b}]
            /\ UNCHANGED halted
         \/ /\ SwOn /\ disk.cur # {} /\ disk.nerr < MaxFlushErr
            /\ disk' = [disk EXCEPT !.files = @ \cup {b}, !.cur = {b}, !.nerr = @ + 1]
            /\ halted' = TRUE

Casc(b) == {b} \cup {u \in unl : b \in AOS[u] /\ \A a \in AOS[u] : Height[a] > Height[b] => a \in unl}
Rank(C, x) == Cardinality({y \in C : Height[y] < Height[x] \/ (Height[y] = Height[x] /\ y < x)})
SeqOrders(R) ==
    IF FreeOrderOn
    THEN {o \in [R -> nextSeq..(nextSeq + Cardinality(R) - 1)] :
            /\ \A x, y \in R : x # y => o[x] # o[y]
            /\ \A x, y \in R : Height[x] < Height[y] => o[x] < o[y]}
    ELSE {[x \in R |-> nextSeq + Rank(R, x)]}
RecvBlock(b) ==
    /\ LockFree /\ (InvArrivalsOn \/ inv = "idle")
    /\ b \in hdr /\ b \notin data /\ b \notin failed /\ b # 0 /\ ~IsEarlyBad(b)
    /\ data' = data \cup {b}
    /\ ntx' = ntx \cup {b}
    /\ pending' = TRUE
    /\ scr' = IF Mut = "levels" THEN scr \cup {b} ELSE scr
    /\ IF Par[b] \in ctc
       THEN LET C == IF Mut = "ctc" THEN {b} ELSE Casc(b)
                R == IF KeepSeqOn THEN C \ ctc ELSE C
                base == IF ReReceiveEraseOn THEN cand \ C ELSE cand
            IN \E o \in SeqOrders(R) :
               LET s2 == [x \in Blocks |-> IF x \in R THEN o[x] ELSE seq[x]]
                   s3 == IF SeqNormOn THEN NormSeq(s2) ELSE s2
               IN /\ ctc' = ctc \cup C
                  /\ seq' = s3
                  /\ nextSeq' = IF SeqNormOn THEN nextSeq ELSE nextSeq + Cardinality(R)
                  /\ cand' = base \cup {x \in C : (~PruneKeepUnlinkedOn \/ x \in data') /\ ~LessS(s3, x, tip)}
                  /\ ord' = IF FreeOrderOn /\ FreeTieOn /\ ~AllocOrdOn /\ (nRestart > 0 \/ nPrec > 1)
                            THEN NormOrdSeq(s3, ord) ELSE ord
                  /\ unl' = unl \ (C \ {b})
                  /\ flags' = IF ~ReReceiveEraseOn /\ R \cap cand # {} THEN flags \cup {"SeqChangedInSet"} ELSE flags
       ELSE /\ unl' = IF Par[b] \notin failed /\ Mut # "unl" THEN unl \cup {b} ELSE unl
            /\ seq' = IF Mut = "seq" THEN [seq EXCEPT ![b] = nextSeq] ELSE seq
            /\ nextSeq' = IF Mut = "seq" THEN nextSeq + 1 ELSE nextSeq
            /\ UNCHANGED <<ctc, cand, ord, flags>>
    /\ RecvDisk(b)
    /\ UNCHANGED <<hdr, undo, failed, nextRev, lastPrecWork, tip, havePruned, bh, bestInv, abcVars, invVars, fl,
                   cntVars, sfVars, bcVars>>

Prunable == {b \in data : Height[b] + Keep <= Height[tip]
                                /\ (PruneBelowCoinsOn => Height[b] <= Height[Fork(disk.tip, tip)])}
FlushGuard(P) ==
    /\ LockFree \/ (fl = "none" /\ (halted \/ abc \in {"disc", "connect"} \/ inv = "mark"))
    /\ P \subseteq Prunable
    /\ IF P = {} THEN nRestart < MaxRestart /\ ~(DiskIndexIsCurrent /\ disk.tip = tip)
                 ELSE nPrune < MaxPrune
FlushMem(P) ==
    /\ data' = data \ P
    /\ undo' = undo \ P
    /\ unl' = IF PruneKeepUnlinkedOn THEN unl \ {b \in P : b \in ctc} ELSE unl \ P
    /\ havePruned' = (havePruned \/ (P # {} /\ Mut # "notpruned"))
    /\ nPrune' = nPrune + (IF P = {} THEN 0 ELSE 1)
IdxDisk(P) == [disk EXCEPT !.hdr = hdr, !.data = IF PruneAfterCoinsOn THEN data ELSE data \ P,
                           !.undo = IF PruneAfterCoinsOn THEN undo ELSE undo \ P, !.ntx = ntx, !.scr = scr,
                           !.failed = failed,
                           !.unl = IF FOn THEN (IF Fix36735On THEN disk.unl \cup P ELSE P) ELSE @]
DurOnFlush == IF SwOn THEN disk.dur \cup disk.cur ELSE disk.files
FlushOk(P) ==
    /\ FlushGuard(P)
    /\ FlushMem(P)
    /\ IF MaxRestart = 0
       THEN UNCHANGED diskVars
       ELSE IF ~FreeOrderOn \/ FOn \/ nRestart < MaxRestart
            THEN /\ disk' = [IdxDisk(P) EXCEPT !.dur = IF FOn THEN DurOnFlush ELSE @, !.udur = IF FOn THEN undo ELSE @]
                 /\ fl' = IF FreeOrderOn /\ ~FOn /\ disk.tip = tip
                          THEN IF PruneAfterCoinsOn /\ P # {} THEN "prune" ELSE "none"
                          ELSE "idx"
            ELSE /\ disk' = IF PruneBelowCoinsOn THEN [disk EXCEPT !.tip = tip] ELSE disk
                 /\ UNCHANGED fl
    /\ UNCHANGED <<hdr, ntx, scr, ctc, failed, cand, seq, nextSeq, nextRev, lastPrecWork, ord, tip, pending, bh, bestInv,
                   abcVars, invVars, halted, nInv, nRecon, nPrec, nRestart, nSysErr, flags, sfVars, bcVars>>
FlushErr(P) ==
    /\ StOn /\ disk.nerr < MaxFlushErr /\ nRestart < MaxRestart /\ inv # "mark"
    /\ FlushGuard(P)
    /\ FlushMem(P)
    /\ IF Mut = "b11"
       THEN /\ disk' = [IdxDisk(P) EXCEPT !.nerr = @ + 1]
            /\ fl' = "idx"
       ELSE /\ disk' = [disk EXCEPT !.nerr = @ + 1, !.unl = IF Fix36735On THEN @ \cup P ELSE @]
            /\ UNCHANGED fl
    /\ Halt
    /\ UNCHANGED <<hdr, ntx, scr, ctc, failed, cand, seq, nextSeq, nextRev, lastPrecWork, ord, tip, bh, bestInv,
                   invVars, nInv, nRecon, nPrec, nRestart, nSysErr, flags, sfVars, bcVars>>
FlushStart(P) == FlushOk(P) \/ FlushErr(P)

AfterCoins == IF disk.data # data \/ disk.undo # undo \/ disk.unl # {} THEN "prune" ELSE "none"
FlushCoinsBegin ==
    /\ fl = "idx"
    /\ IF disk.tip = tip
       THEN fl' = AfterCoins /\ UNCHANGED disk
       ELSE /\ disk' = [disk EXCEPT !.marker = <<tip, disk.tip>>]
            /\ fl' = "coins"
    /\ UNCHANGED <<idxVars, tip, havePruned, pending, abcVars, invVars, halted, cntVars, flags, sfVars, bcVars>>

FlushCoinsEnd ==
    /\ fl = "coins"
    /\ disk' = [disk EXCEPT !.tip = tip, !.marker = <<>>]
    /\ fl' = AfterCoins
    /\ UNCHANGED <<idxVars, tip, havePruned, pending, abcVars, invVars, halted, cntVars, flags, sfVars, bcVars>>

FlushPrune ==
    /\ fl = "prune"
    /\ disk' = [disk EXCEPT !.data = data, !.undo = undo, !.files = IF FOn THEN @ \ disk.unl ELSE @, !.unl = {}]
    /\ fl' = "none"
    /\ UNCHANGED <<idxVars, tip, havePruned, pending, abcVars, invVars, halted, cntVars, flags, sfVars, bcVars>>

Restart ==
    /\ nRestart < MaxRestart
    /\ SkipF8On => \A a \in AOS[IF disk.marker # <<>> THEN disk.marker[1] ELSE disk.tip] : a \notin disk.failed
    /\ LET H == disk.hdr
           replay == disk.marker # <<>>
           new == IF replay THEN disk.marker[1] ELSE disk.tip
           old == IF replay THEN disk.marker[2] ELSE disk.tip
           fk == Fork(old, new)
           replayOk == /\ \A a \in AOS[old] \ AOS[fk] : a \in disk.data /\ a \in disk.undo
                       /\ \A a \in AOS[new] \ AOS[fk] : a \in disk.data
           f1 == {b \in H : \E a \in AOS[b] : a \in disk.failed}
           T == IF RollbackFailedOn /\ new \in f1
                THEN CHOOSE a \in AOS[new] \ f1 : \A c \in AOS[new] \ f1 : Height[c] <= Height[a]
                ELSE new
           rollbackOk == \A a \in AOS[new] \ AOS[T] : a \in disk.data /\ a \in disk.undo
           reached(a) == Height[T] - Height[a] < CheckDepth /\ \A c \in AOS[T] : Height[c] > Height[a] => c \in disk.data
           verifyOk == \A a \in AOS[T] \ {0} : reached(a) => IF a \in disk.data THEN a \in disk.undo ELSE MaxPrune > 0
           c1 == {b \in H : \A a \in AOS[b] : a \in disk.ntx}
           s1 == [b \in Blocks |-> IF b \in AOS[T] \/ Mut = "loadtie" THEN 0 ELSE 1]
           u1 == {b \in H \ {0} : b \in disk.ntx /\ Par[b] \notin c1 /\ (PruneKeepUnlinkedOn \/ b \in disk.data)}
           ok == H \ f1
       IN IF (replay /\ ~replayOk) \/ ~rollbackOk \/ ~verifyOk
          THEN /\ flags' = flags \cup {IF (replay /\ ~replayOk) \/ ~rollbackOk THEN "ReplayFailed" ELSE "VerifyFailed"}
               /\ halted' = TRUE /\ pending' = FALSE /\ abc' = "idle" /\ mw' = NoBlock /\ startTip' = 0 /\ oldTip' = 0 /\ connected' = FALSE
               /\ inv' = "idle" /\ invT' = 0 /\ invH' = {} /\ invMark' = 0 /\ invWas' = FALSE /\ invD' = 0 /\ fl' = "none"
               /\ nRestart' = MaxRestart
               /\ UNCHANGED <<idxVars, tip, havePruned, disk, nPrune, nInv, nRecon, nPrec, nSysErr, sfVars, bcVars>>
          ELSE /\ hdr' = H /\ data' = disk.data /\ undo' = disk.undo /\ ntx' = disk.ntx /\ scr' = disk.scr
               /\ failed' = f1 /\ ctc' = c1 /\ unl' = u1 /\ seq' = s1
               /\ tip' = T
               /\ bh' \in CanonBHTieSet(MaxCWSet(ok), ok)
               /\ bestInv' \in IF FreeOrderOn \/ disk.failed = {} THEN {NoBlock} ELSE MaxCWSet(disk.failed)
               /\ disk' = [disk EXCEPT !.tip = T, !.marker = <<>>, !.files = IF FOn THEN disk.data ELSE @,
                                       !.dur = IF FOn THEN disk.data ELSE @, !.udur = IF FOn THEN disk.undo ELSE @,
                                       !.cur = IF SwOn THEN {} ELSE @, !.unl = {}]
               /\ fl' = "none"
               /\ nextSeq' = (IF SeqNormOn THEN 2 + MaxTie ELSE 2) /\ nextRev' = -1 /\ lastPrecWork' = 0
               /\ pending' = TRUE /\ halted' = FALSE
               /\ abc' = "idle" /\ mw' = NoBlock /\ startTip' = 0 /\ oldTip' = 0 /\ connected' = FALSE
               /\ inv' = "idle" /\ invT' = 0 /\ invH' = {} /\ invMark' = 0 /\ invWas' = FALSE /\ invD' = 0
               /\ nRestart' = nRestart + 1
               /\ ord' \in ReloadOrds(H, c1, f1, T)
               /\ cand' = {b \in H : b \in disk.ntx /\ b \notin f1 /\ (b \in c1 \/ b = 0) /\ ~LessSO(s1, ord', b, T)}
               /\ vbState' = IF SoftForkOn THEN [b \in Blocks |-> IF b \in H THEN vbState[b] ELSE "DEFINED"] ELSE vbState
               /\ vbSince' = IF SoftForkOn THEN [b \in Blocks |-> IF b \in H THEN vbSince[b] ELSE 0] ELSE vbSince
               /\ mutDrop' = {}
               /\ bcPoison' = IF SoftForkOn \/ MutatedOn THEN disk.failed ELSE {}
               /\ UNCHANGED <<havePruned, nPrune, nInv, nRecon, nPrec, nSysErr, flags>>

-----------------------------------------------------------------------------
Eligible(b) == \A a \in AOS[b] : a \in ntx /\ a \notin failed /\ (a \in AOS[tip] \/ a \in data)
Settled == \A b \in hdr : Eligible(b) => ~Less(tip, b)
Return == /\ abc' = "idle" /\ mw' = NoBlock /\ startTip' = 0 /\ oldTip' = 0 /\ connected' = FALSE
          /\ flags' = IF Settled \/ pending THEN flags ELSE flags \cup {"NotSettled"}

ABCStart ==
    /\ ~halted /\ fl = "none" /\ abc = "idle" /\ inv = "idle" /\ pending
    /\ abc' = (IF Mut = "noabc" THEN "idle" ELSE "check") /\ mw' = NoBlock
    /\ startTip' = (IF Mut = "noabc" THEN 0 ELSE tip) /\ connected' = FALSE /\ pending' = FALSE
    /\ UNCHANGED <<idxVars, tip, havePruned, oldTip, invVars, diskVars, halted, cntVars, flags, sfVars, bcVars>>

ABCCheck ==
    /\ abc \in {"check", "ready"} /\ fl = "none"
    /\ IF mw = NoBlock /\ cand # {}
       THEN /\ abc' = "fmwc"
            /\ UNCHANGED <<tip, mw, startTip, oldTip, connected, flags, halted, nSysErr>>
       ELSE IF mw = NoBlock \/ mw = tip
            THEN IF connected THEN /\ abc' = "outer" /\ startTip' = 0 /\ UNCHANGED <<tip, mw, oldTip, connected, flags, halted, nSysErr>>
                 ELSE /\ Return /\ UNCHANGED <<tip, halted, nSysErr>>
            ELSE /\ oldTip' = tip /\ abc' = "disc" /\ UNCHANGED <<tip, mw, startTip, connected, flags, halted, nSysErr>>
    /\ UNCHANGED <<idxVars, havePruned, pending, invVars, diskVars,
                   nPrune, nInv, nRecon, nPrec, nRestart, sfVars, bcVars>>

ABCFind ==
    /\ abc = "fmwc" /\ fl = "none"
    /\ LET best == Best(cand)
           path == {a \in AOS[best] : ~InChain(a)}
           badp == {a \in path : a \in failed \/ a \notin data}
       IN IF badp = {}
          THEN /\ mw' = best /\ abc' = "ready"
               /\ flags' = IF \E a \in path : a \notin ctc /\ a # 0 THEN flags \cup {"FindNoChainTx"} ELSE flags
               /\ UNCHANGED <<cand, unl, bestInv>>
          ELSE LET test == CHOOSE t \in badp : \A u \in badp : Height[u] <= Height[t]
                   above == {a \in path : Height[a] > Height[test]}
                   noCtc == {a \in path : Height[a] >= Height[test] /\ a \notin ctc /\ a # 0}
                   addUnl == test \notin data /\ test \notin failed /\ FMWCUnlinkOn
               IN /\ unl' = IF addUnl THEN unl \cup above ELSE unl
                  /\ cand' = cand \ (above \cup {test})
                  /\ bestInv' = IF test \in failed THEN UpdBestInv(bestInv, best) ELSE bestInv
                  /\ flags' = flags \cup (IF noCtc # {} THEN {"FindNoChainTx"} ELSE {})
                                    \cup (IF addUnl /\ \E a \in above : a \notin (IF PruneKeepUnlinkedOn THEN ntx ELSE data)
                                          THEN {"UnlinkedNoData"} ELSE {})
                  /\ abc' = IF cand' = {} THEN "check" ELSE "fmwc"
                  /\ mw' = NoBlock
    /\ UNCHANGED <<hdr, data, undo, ntx, scr, ctc, failed, seq, nextSeq, nextRev, lastPrecWork, ord, bh, tip, havePruned,
                   pending, startTip, oldTip, connected, invVars, diskVars, halted, cntVars, sfVars, bcVars>>

ABCDisc ==
    /\ abc = "disc" /\ fl = "none"
    /\ IF tip = Fork(oldTip, mw)
       THEN /\ abc' = "connect" /\ UNCHANGED <<tip, mw, startTip, oldTip, connected, pending, halted, nSysErr>>
       ELSE \/ /\ tip \in data /\ tip \in undo
               /\ tip' = Par[tip] /\ UNCHANGED <<abcVars, pending, halted, nSysErr>>
            \/ /\ (tip \notin data \/ tip \notin undo)
               /\ Halt /\ UNCHANGED <<tip, nSysErr>>
            \/ /\ nSysErr < MaxSysErr
               /\ Halt /\ nSysErr' = nSysErr + 1 /\ UNCHANGED tip
    /\ UNCHANGED <<idxVars, havePruned, invVars, diskVars, flags,
                   nPrune, nInv, nRecon, nPrec, nRestart, sfVars, bcVars>>

StepDone(newTip, nextPhase) ==
    /\ connected' = TRUE
    /\ IF LessS(seq, newTip, startTip)
       THEN /\ abc' = nextPhase
            /\ UNCHANGED startTip
       ELSE /\ abc' = "outer"
            /\ startTip' = 0
    /\ oldTip' = 0
ABCConnect ==
    /\ abc = "connect" /\ fl = "none"
    /\ LET b == CHOOSE x \in AOS[mw] : Height[x] = Height[tip] + 1
       IN \/ /\ b \notin data
             /\ Halt /\ UNCHANGED <<idxVars, tip, flags, nSysErr, bcPoison>>
          \/ /\ b \in data /\ nSysErr < MaxSysErr
             /\ Halt /\ nSysErr' = nSysErr + 1 /\ UNCHANGED <<idxVars, tip, flags, bcPoison>>
          \/ /\ b \in data /\ b \in Bad
             /\ failed' = failed \cup {b} \cup (IF Mut = "faildesc" THEN {} ELSE Desc(hdr, b) \cup Desc(hdr, mw))
             /\ bh' \in CanonBHTieSet(BHAfterInvalid(b, failed', tip), hdr \ failed')
             /\ bestInv' = UpdBestInv(UpdBestInv(bestInv, b), mw)
             /\ cand' = cand \ {b}
             /\ mw' = NoBlock
             /\ tip' = (IF Mut = "connectbad" THEN b ELSE tip)
             /\ bcPoison' = IF SoftForkOn \/ MutatedOn THEN bcPoison \cup {b} ELSE bcPoison
             /\ StepDone(tip, "check")
             /\ UNCHANGED <<hdr, data, undo, ntx, scr, ctc, unl, seq, nextSeq, nextRev, lastPrecWork, ord,
                            pending, flags, halted, nSysErr>>
          \/ /\ b \in data /\ b \notin Bad
             /\ tip' = b
             /\ scr' = scr \cup {b} /\ undo' = undo \cup {b}
             /\ cand' = IF PruneCandOn THEN {c \in cand : ~Less(c, b)} ELSE cand
             /\ flags' = flags \cup (IF PruneCandOn /\ cand' = {} THEN {"CandEmpty"} ELSE {})
             /\ IF CW[b] > CW[oldTip] \/ b = mw
                THEN StepDone(b, "ready")
                ELSE UNCHANGED <<abc, connected, startTip, oldTip>>
             /\ UNCHANGED <<hdr, data, ntx, ctc, failed, unl, seq, nextSeq, nextRev, lastPrecWork, ord, bh, bestInv,
                            mw, pending, halted, nSysErr, bcPoison>>
    /\ UNCHANGED <<havePruned, invVars, diskVars, nPrune, nInv, nRecon, nPrec, nRestart, sfVars, mutDrop>>

ABCOuter ==
    /\ abc = "outer" /\ ~halted /\ fl = "none"
    /\ IF tip # mw \/ Mut = "loop"
       THEN /\ abc' = (IF tip # mw THEN "ready" ELSE "check") /\ startTip' = tip /\ connected' = (Mut = "loop")
            /\ UNCHANGED <<mw, oldTip, flags>>
       ELSE Return
    /\ UNCHANGED <<idxVars, tip, havePruned, pending, invVars, diskVars, halted, cntVars, sfVars, bcVars>>

-----------------------------------------------------------------------------
InvStart(p) ==
    /\ ~halted /\ fl = "none" /\ inv = "idle" /\ abc = "idle" /\ nInv < MaxInv /\ p \in hdr /\ p # 0
    /\ invT' = p
    /\ invH' = IF InChain(p) THEN {c \in hdr : ~InChain(c) /\ ~Less(c, Par[p]) /\ c \notin failed} ELSE {}
    /\ invMark' = p /\ invWas' = FALSE /\ inv' = "loop" /\ nInv' = nInv + 1 /\ UNCHANGED invD
    /\ UNCHANGED <<idxVars, tip, havePruned, pending, abcVars, diskVars, halted, nPrune, nRecon, nPrec, nRestart,
                   nSysErr, flags, sfVars, bcVars>>

InvLoop ==
    /\ inv = "loop" /\ LockFree
    /\ IF ~InChain(invT)
       THEN /\ inv' = "finish" /\ invH' = {} /\ invT' = IF invWas THEN 0 ELSE invT
            /\ UNCHANGED <<tip, nSysErr, pending, invMark, invWas, invD>>
       ELSE LET d == tip
            IN \/ /\ d \in data /\ d \in undo
                  /\ tip' = Par[tip] /\ invD' = d /\ inv' = "mark"
                  /\ UNCHANGED <<nSysErr, pending, invT, invH, invMark, invWas>>
               \/ /\ (d \notin data \/ d \notin undo)
                  /\ inv' = "idle" /\ invT' = 0 /\ invH' = {} /\ invMark' = 0 /\ invWas' = FALSE /\ invD' = 0
                  /\ pending' = TRUE /\ UNCHANGED <<tip, nSysErr>>
               \/ /\ nSysErr < MaxSysErr
                  /\ inv' = "idle" /\ invT' = 0 /\ invH' = {} /\ invMark' = 0 /\ invWas' = FALSE /\ invD' = 0
                  /\ pending' = TRUE /\ nSysErr' = nSysErr + 1 /\ UNCHANGED tip
    /\ UNCHANGED <<idxVars, havePruned, abcVars, diskVars, halted, nPrune, nInv, nRecon,
                   nPrec, nRestart, flags, sfVars, bcVars>>

InvMark ==
    /\ inv = "mark" /\ ~halted /\ fl = "none"
    /\ LET d == invD
           nt == tip
           H == {c \in invH : CW[c] >= CW[nt]}
           dd == {c \in H : d \in AOS[c]}
           f1 == failed \cup {d} \cup dd
           add == {c \in H \ dd : ~Less(c, nt) /\ c \in ntx /\ c \notin f1 /\ c \in ctc}
       IN /\ failed' = f1
          /\ bcPoison' = IF SoftForkOn \/ MutatedOn THEN bcPoison \cup {d} ELSE bcPoison
          /\ cand' = ((cand \ {d}) \cup {nt}) \cup (IF InvHighpowOn THEN add ELSE {})
          /\ invH' = invH \ dd
          /\ bh' \in CanonBHTieSet(IF d \in AOS[bh]
                                   THEN IF \E c \in H \ dd : CW[c] > CW[nt] THEN MaxCWSet(H \ dd) ELSE {nt}
                                   ELSE {bh}, hdr \ f1)
          /\ invMark' = d /\ invWas' = TRUE
    /\ inv' = "loop" /\ invD' = 0
    /\ UNCHANGED <<hdr, data, undo, ntx, scr, ctc, unl, seq, nextSeq, nextRev, lastPrecWork, bestInv, ord, tip, havePruned,
                   pending, abcVars, invT, diskVars, halted, cntVars, flags, sfVars, mutDrop>>

InvFinish ==
    /\ inv = "finish" /\ LockFree
    /\ LET f1 == IF ~invWas /\ invT \notin failed THEN failed \cup {invT} ELSE failed
           c1 == IF ~invWas /\ invT \notin failed THEN cand \ {invT} ELSE cand
           c2 == IF InvCleanupOn
                 THEN c1 \cup {b \in hdr : b \in ntx /\ b \notin f1 /\ b \in ctc /\ ~Less(b, tip)}
                 ELSE c1
       IN /\ failed' = f1 \cup Desc(hdr, invMark)
          /\ bcPoison' = IF (SoftForkOn \/ MutatedOn) /\ ~invWas /\ invT \notin failed THEN bcPoison \cup {invT} ELSE bcPoison
          /\ bh' \in CanonBHTieSet(BHAfterInvalid(invMark, failed', tip), hdr \ failed')
          /\ bestInv' = UpdBestInv(bestInv, invMark)
          /\ cand' = c2
    /\ inv' = "idle" /\ invT' = 0 /\ invH' = {} /\ invMark' = 0 /\ invWas' = FALSE /\ invD' = 0 /\ pending' = TRUE
    /\ UNCHANGED <<hdr, data, undo, ntx, scr, ctc, unl, seq, nextSeq, nextRev, lastPrecWork, ord, tip, havePruned,
                   abcVars, diskVars, halted, cntVars, flags, sfVars, mutDrop>>

Reconsider(p) ==
    /\ LockFree /\ (RpcDuringInvOn \/ inv = "idle") /\ nRecon < MaxRecon /\ p \in hdr
    /\ LET cleared == {b \in failed : p \in AOS[b] \/ b \in AOS[p]}
           f1 == failed \ cleared
           candAdd == IF Mut = "reconanc" THEN {b \in cleared : p \in AOS[b]} ELSE cleared
       IN /\ failed' = f1
          /\ bcPoison' = IF SoftForkOn \/ MutatedOn THEN bcPoison \ cleared ELSE bcPoison
          /\ cand' = cand \cup {b \in candAdd : b \in ntx /\ b \in ctc /\ Less(tip, b)}
          /\ bh' \in CanonBHTieSet(RecalcBH(f1, tip), hdr \ f1)
          /\ bestInv' = IF bestInv \in cleared THEN NoBlock ELSE bestInv
    /\ nRecon' = nRecon + 1 /\ pending' = TRUE
    /\ UNCHANGED <<hdr, data, undo, ntx, scr, ctc, unl, seq, nextSeq, nextRev, lastPrecWork, ord, tip, havePruned,
                   abcVars, invVars, diskVars, halted, nPrune, nInv, nPrec, nRestart, nSysErr, flags, sfVars, mutDrop>>

Precious(p) ==
    /\ LockFree /\ (RpcDuringInvOn \/ inv = "idle") /\ nPrec < MaxPrec /\ p \in hdr /\ CW[p] >= CW[tip]
    /\ LET rev == IF CW[tip] > lastPrecWork THEN -1 ELSE nextRev
           s2 == [seq EXCEPT ![p] = rev]
           s3 == IF SeqNormOn THEN NormSeq(s2) ELSE s2
           tieSet == IF FreeOrderOn /\ FreeTieOn /\ ~AllocOrdOn /\ seq[p] # rev
                     THEN {q \in TC[p] : q # p /\ seq[q] = rev}
                     ELSE {}
           ordSet == IF tieSet = {}
                     THEN {ord}
                     ELSE {o \in Ords : /\ \A b \in Blocks \ (tieSet \cup {p}) : o[b] = ord[b]
                                        /\ \A a, b \in tieSet : o[a] < o[b] <=> ord[a] < ord[b]}
           c1 == IF PreciousEraseOn THEN cand \ {p} ELSE cand
       IN \E o \in ordSet :
          LET c2 == IF IsValidTx(p) /\ p \in ctc
                    THEN {c \in c1 \cup {p} : ~LessSO(s3, o, c, tip)}
                    ELSE c1
          IN /\ seq' = s3
             /\ ord' = IF FreeOrderOn /\ FreeTieOn /\ ~AllocOrdOn /\ (nRestart > 0 \/ nPrec > 0)
                       THEN NormOrdSeq(s3, o) ELSE o
             /\ nextRev' = IF FreeOrderOn /\ nPrec + 1 = MaxPrec THEN -1 ELSE rev - 1
             /\ lastPrecWork' = IF FreeOrderOn /\ nPrec + 1 = MaxPrec THEN 0 ELSE CW[tip]
             /\ cand' = c2
             /\ flags' = flags \cup (IF ~PreciousEraseOn /\ p \in cand THEN {"SeqChangedInSet"} ELSE {})
                               \cup (IF IsValidTx(p) /\ p \in ctc /\ c2 = {} THEN {"CandEmpty"} ELSE {})
    /\ nPrec' = nPrec + 1 /\ pending' = TRUE
    /\ UNCHANGED <<hdr, data, undo, ntx, scr, ctc, failed, unl, nextSeq, tip, havePruned, bh, bestInv, abcVars, invVars,
                   diskVars, halted, nPrune, nInv, nRecon, nRestart, nSysErr, sfVars, bcVars>>

Next ==
    \/ \E b \in Blocks : RecvHeader(b) \/ RecvBlock(b) \/ RecvEarlyBad(b) \/ RecvMutatedBlock(b)
                         \/ FlushStart({b}) \/ InvStart(b) \/ Reconsider(b) \/ Precious(b)
    \/ FlushStart({}) \/ FlushCoinsBegin \/ FlushCoinsEnd \/ FlushPrune \/ Restart
    \/ ABCStart \/ ABCCheck \/ ABCFind \/ ABCDisc \/ ABCConnect \/ ABCOuter
    \/ InvLoop \/ InvMark \/ InvFinish
Spec == Init /\ [][Next]_vars
LiveSpec == Spec /\ WF_vars(ABCStart) /\ WF_vars(ABCCheck) /\ WF_vars(ABCFind) /\ WF_vars(ABCDisc)
                 /\ WF_vars(ABCConnect) /\ WF_vars(ABCOuter) /\ WF_vars(InvLoop) /\ WF_vars(InvMark)
                 /\ WF_vars(InvFinish)
                 /\ WF_vars(FlushCoinsBegin) /\ WF_vars(FlushCoinsEnd) /\ WF_vars(FlushPrune)

-----------------------------------------------------------------------------
Proc(b) == \A a \in AOS[b] : a \in ntx
NoInvalid(b) == \A a \in AOS[b] : a \notin failed
NoMissing(b) == \A a \in AOS[b] : a \in data

CBI_ChainTx == LockFree => \A b \in hdr : (b \in ctc) <=> Proc(b)
CBI_SeqUnprocessed == LockFree => \A b \in hdr : b \notin ctc => seq[b] <= 1
CBI_FailedClosed == LockFree => \A b \in hdr : NoInvalid(b) <=> b \notin failed
CBI_BestHeader == LockFree => bh \in hdr /\ bh \notin failed /\ \A b \in hdr : b \in failed \/ CW[b] <= CW[bh]
CBI_Levels == LockFree => /\ \A b \in scr : b \in ntx /\ \A a \in AOS[b] \ {0} : a \in scr
                          /\ undo \subseteq data
CBI_CandRequired == LockFree =>
    \A b \in hdr : (~Less(b, tip) /\ Proc(b) /\ NoInvalid(b) /\ (NoMissing(b) \/ b = tip)) => b \in cand
CBI_CandForbidden == LockFree => \A b \in hdr : (Less(b, tip) \/ ~Proc(b)) => b \notin cand
CBI_Unlinked == LockFree =>
    IF PruneKeepUnlinkedOn
    THEN /\ \A b \in hdr \ {0} : (b \in ntx /\ ~Proc(b) /\ NoInvalid(b)) => b \in unl
         /\ \A b \in unl : b \in ntx /\ ~NoMissing(b) /\ (b \in data \/ b \notin ctc)
    ELSE /\ \A b \in hdr \ {0} : (b \in data /\ ~Proc(b) /\ NoInvalid(b)) => b \in unl
         /\ \A b \in unl : b \in data /\ ~NoMissing(b)
CBI_UnlinkedPruned == LockFree =>
    \A b \in hdr \ {0} : (b \in data /\ Proc(b) /\ ~NoMissing(b) /\ ~Less(b, tip) /\ b \notin cand /\ NoInvalid(b))
                         => b \in unl
CBI_NotPruned == LockFree /\ ~havePruned => ntx = data
ChainValid == LockFree => \A a \in AOS[tip] : a \in hdr /\ a \notin failed /\ (a = 0 \/ a \in scr)
QuietSettled == (LockFree /\ abc = "idle" /\ inv = "idle" /\ ~pending) => Settled
DurableRefs == FOn => disk.data \subseteq disk.dur /\ disk.undo \subseteq disk.udur
PrunedUnlinked == [][FOn /\ fl # "none" /\ fl' = "none" /\ nRestart' = nRestart => disk'.files \subseteq data']_vars
RestartKeepsTip == [][Restart /\ ~halted' => \A b \in cand' : b = tip' \/ CW[b] > CW[tip']]_vars
NoFlags == flags = {}
CBI_CandRequiredIdle == inv = "idle" => CBI_CandRequired
CandidatesCoverBestValid == LockFree =>
    \A b \in hdr : (~Less(b, tip) /\ NoInvalid(b) /\ NoMissing(b)) =>
        \E d \in ({b} \cup Desc(hdr, b)) : d \in cand /\ NoInvalid(d) /\ NoMissing(d)
Quiet == LockFree /\ abc = "idle" /\ inv = "idle" /\ ~pending
Reach_Reorg == ~(abc = "disc" /\ tip # Fork(oldTip, mw))
Reach_CandTie == ~(\E b \in cand : b # tip /\ CW[b] = CW[tip])
Reach_Unlinked == unl = {}
Reach_BadFound == failed = {}
Reach_PrunedCand == ~(\E b \in cand : ~NoMissing(b))
Reach_FindMissing == ~(abc = "fmwc" /\ cand # {} /\ \E a \in AOS[Best(cand)] : ~InChain(a) /\ a \notin data)
Reach_InvDisc == inv # "mark"
Reach_QuietAfterInv == ~(Quiet /\ nInv > 0 /\ failed # {} /\ tip # 0)
Reach_ReconRestored == ~(Quiet /\ nRecon > 0 /\ nInv > 0 /\ failed = {} /\ tip # 0)
Reach_ReconReorg == ~(nRecon > 0 /\ nInv > 0 /\ failed = {} /\ abc = "disc" /\ tip # Fork(oldTip, mw) /\ mw \in cand)
Reach_PrecSwitch == ~(Quiet /\ seq[tip] < 0 /\ \E b \in hdr : b # tip /\ CW[b] = CW[tip] /\ b \in ntx)
Reach_Marker == disk.marker = <<>>
Reach_QuietAfterRestart == ~(Quiet /\ nRestart > 0 /\ ~halted /\ tip # 0)
Reach_Halted == ~halted
Reach_PrunedAboveCoins == ~(\E b \in AOS[tip] \ AOS[disk.tip] : b \notin disk.data)

RECURSIVE ExpectedVBState(_)
ExpectedVBState(b) ==
    IF ~SoftForkOn THEN "DEFINED"
    ELSE IF b = 0 THEN VBStepState("DEFINED", 0)
    ELSE VBStepState(ExpectedVBState(Par[b]), b)

SoftForkForkConsistency ==
    SoftForkOn =>
        /\ \A b \in hdr : vbState[b] = ExpectedVBState(b)
        /\ \A b \in hdr \ {0} :
            /\ VB!ValidVBTransition(vbState[Par[b]], vbState[b])
            /\ VB!IsTerminalVB(vbState[Par[b]]) => vbState[b] = vbState[Par[b]]
            /\ IF vbState[b] = vbState[Par[b]]
               THEN vbSince[b] = vbSince[Par[b]]
               ELSE vbSince[b] = Height[b] + 1
        /\ \A b \in hdr : (SoftForkActiveFor(b) /\ b \in SFViolators) => (b \notin data /\ b \notin scr /\ ~InChain(b))
        /\ (nInv = 0 => \A b \in hdr : (\A a \in AOS[b] : a \notin Bad /\ ~IsEarlyBad(a)) => b \notin failed)

MutatedNeverPoisons ==
    /\ \A b \in mutDrop : b \in hdr /\ BC!OutcomeAllowsRetry("mutated_drop")
    /\ (nInv = 0 => \A b \in mutDrop : (\A a \in AOS[b] : a \notin Bad /\ ~IsEarlyBad(a)) => b \notin failed /\ b \notin bcPoison)

ComponentSteps == VB!AbsStepSpec /\ [][(nRestart' = nRestart => BC!AbsStep) /\ (nRestart' # nRestart => BC!AbsRestartStep)]_vars

Reach_SoftForkSplit ==
    ~(\E a, b \in hdr :
        /\ a \in SFViolators /\ b \in SFViolators
        /\ SoftForkActiveFor(a) /\ a \in failed
        /\ ~SoftForkActiveFor(b) /\ b \in AOS[tip])

Reach_MutatedThenHonest ==
    ~(\E b \in mutDrop : b \in AOS[tip] /\ b \in data /\ b \notin failed)

StepHoldActive == abc \in {"disc", "connect"} /\ mw # NoBlock /\ oldTip # NoBlock
StepHoldNextValid ==
    /\ abc = "connect" /\ mw # NoBlock /\ oldTip # NoBlock
    /\ \E x \in AOS[mw] : Height[x] = Height[tip] + 1 /\ x \in data /\ x \notin Bad
StepHoldDisc ==
    IF ~StepHoldActive THEN 0
    ELSE IF abc = "disc" THEN Height[oldTip] - Height[tip]
    ELSE Height[oldTip] - Height[Fork(oldTip, mw)]
StepHoldConn ==
    IF abc = "connect" /\ mw # NoBlock /\ oldTip # NoBlock
    THEN (Height[tip] - Height[Fork(oldTip, mw)]) + (IF StepHoldNextValid THEN 1 ELSE 0)
    ELSE 0
StepHoldBadConn ==
    IF abc = "connect" /\ mw # NoBlock /\ oldTip # NoBlock
       /\ \E x \in AOS[mw] : Height[x] = Height[tip] + 1 /\ x \in data /\ x \in Bad
    THEN 1 ELSE 0
StepHoldBlocks == StepHoldDisc + StepHoldConn + StepHoldBadConn
StepHoldHasReorg ==
    IF StepHoldActive /\ oldTip # Fork(oldTip, mw) THEN 1 ELSE 0

AbcCascadeActive == abc = "check" /\ ~connected /\ ~halted /\ fl = "none" /\ mw = NoBlock /\ cand # {}

RECURSIVE AbcFindMW(_, _)
AbcFindMW(st, fuel) ==
    IF fuel = 0 \/ st.cand = {} THEN [st EXCEPT !.mw = NoBlock]
    ELSE LET best == Best(st.cand)
             path == {a \in AOS[best] : a \notin AOS[st.tip]}
             badp == {a \in path : a \in st.failed \/ a \notin data}
         IN IF badp = {}
            THEN [st EXCEPT !.mw = best]
            ELSE LET test == CHOOSE t \in badp : \A u \in badp : Height[u] <= Height[t]
                     above == {a \in path : Height[a] > Height[test]}
                 IN AbcFindMW([st EXCEPT !.cand = @ \ (above \cup {test})], fuel - 1)

RECURSIVE AbcDiscStep(_, _, _)
AbcDiscStep(st, fk, fuel) ==
    IF fuel = 0 \/ st.halted \/ st.tip = fk THEN st
    ELSE IF st.tip \notin data \/ st.tip \notin st.undo
         THEN [st EXCEPT !.halted = TRUE]
         ELSE AbcDiscStep([st EXCEPT !.tip = Par[st.tip], !.disc = @ + 1], fk, fuel - 1)

RECURSIVE AbcConnStep(_, _, _)
AbcConnStep(st, ot, fuel) ==
    IF fuel = 0 \/ st.halted \/ st.tip = st.mw \/ st.mw = NoBlock THEN st
    ELSE LET b == CHOOSE x \in AOS[st.mw] : Height[x] = Height[st.tip] + 1
         IN IF b \notin data THEN [st EXCEPT !.halted = TRUE]
            ELSE IF b \in Bad THEN
                LET f1 == st.failed \cup {b} \cup (IF Mut = "faildesc" THEN {} ELSE Desc(hdr, b) \cup Desc(hdr, st.mw))
                    t1 == IF Mut = "connectbad" THEN b ELSE st.tip
                IN [st EXCEPT !.failed = f1, !.cand = @ \ {b}, !.mw = NoBlock, !.tip = t1,
                              !.conn = @ + 1, !.hitBad = TRUE]
            ELSE LET c1 == IF PruneCandOn THEN {c \in st.cand : ~Less(c, b)} ELSE st.cand
                     st1 == [st EXCEPT !.tip = b, !.undo = @ \cup {b}, !.cand = c1, !.conn = @ + 1]
                 IN IF CW[b] > CW[ot] \/ b = st.mw
                    THEN st1
                    ELSE AbcConnStep(st1, ot, fuel - 1)

RECURSIVE AbcCascadeLoop(_, _)
AbcCascadeLoop(st, fuel) ==
    IF fuel = 0 \/ st.halted THEN st
    ELSE LET st1 == IF st.mw = NoBlock THEN AbcFindMW(st, N + 1) ELSE st
         IN IF st1.mw = NoBlock \/ st1.mw = st1.tip THEN st1
            ELSE LET ot == st1.tip
                     fk == Fork(ot, st1.mw)
                     stS == [st1 EXCEPT !.steps = @ + 1, !.bounced = @ \/ st1.hitBad]
                     stD == AbcDiscStep(stS, fk, N + 1)
                 IN IF stD.halted THEN stD
                    ELSE LET st2 == AbcConnStep(stD, ot, N + 1)
                         IN IF st2.halted \/ st2.tip = st2.mw THEN st2
                            ELSE AbcCascadeLoop(st2, fuel - 1)

AbcCascadeResult ==
    AbcCascadeLoop([tip |-> tip, undo |-> undo, failed |-> failed, cand |-> cand,
                    mw |-> NoBlock, halted |-> FALSE, disc |-> 0, conn |-> 0,
                    steps |-> 0, hitBad |-> FALSE, bounced |-> FALSE],
                   (N + 1) * (N + 1))

AbcCascadeDisc == IF AbcCascadeActive THEN AbcCascadeResult.disc ELSE 0
AbcCascadeConn == IF AbcCascadeActive THEN AbcCascadeResult.conn ELSE 0
AbcCascadeBlocks == AbcCascadeDisc + AbcCascadeConn
AbcCascadeHasInvalidBounce == IF AbcCascadeActive /\ AbcCascadeResult.bounced THEN 1 ELSE 0
AbcCascadeSteps == IF AbcCascadeActive THEN AbcCascadeResult.steps ELSE 0

EventuallyQuiet == <>[](halted \/ (abc = "idle" /\ inv = "idle" /\ ~pending /\ fl = "none"))

MaxWork == CW[MaxCW(Blocks)]
SeqTop == 3 + (N - 1) * (N - 1 + MaxPrune)
TypeOK ==
    /\ hdr \subseteq Blocks
    /\ data \subseteq Blocks
    /\ undo \subseteq Blocks
    /\ ntx \subseteq Blocks
    /\ scr \subseteq Blocks
    /\ ctc \subseteq Blocks
    /\ failed \subseteq Blocks
    /\ cand \subseteq Blocks
    /\ unl \subseteq Blocks
    /\ seq \in [Blocks -> (-MaxPrec)..SeqTop]
    /\ nextSeq \in 2..SeqTop
    /\ nextRev \in (-1 - MaxPrec)..(-1)
    /\ lastPrecWork \in 0..MaxWork
    /\ tip \in Blocks
    /\ havePruned \in BOOLEAN
    /\ pending \in BOOLEAN
    /\ bh \in Blocks
    /\ bestInv \in Blocks \cup {NoBlock}
    /\ abc \in {"idle", "check", "ready", "fmwc", "disc", "connect", "outer"}
    /\ mw \in Blocks \cup {NoBlock}
    /\ startTip \in Blocks
    /\ oldTip \in Blocks
    /\ connected \in BOOLEAN
    /\ inv \in {"idle", "loop", "mark", "finish"}
    /\ invT \in Blocks
    /\ invH \subseteq Blocks
    /\ invMark \in Blocks
    /\ invWas \in BOOLEAN
    /\ invD \in Blocks
    /\ disk \in [hdr : SUBSET Blocks, data : SUBSET Blocks, undo : SUBSET Blocks, ntx : SUBSET Blocks,
                 scr : SUBSET Blocks, failed : SUBSET Blocks, tip : Blocks, marker : {<<>>} \cup (Blocks \X Blocks),
                 dur : SUBSET Blocks, udur : SUBSET Blocks, files : SUBSET Blocks, cur : SUBSET Blocks,
                 unl : SUBSET Blocks, nerr : 0..MaxFlushErr]
    /\ fl \in {"none", "idx", "coins", "prune"}
    /\ halted \in BOOLEAN
    /\ nPrune \in 0..MaxPrune
    /\ nInv \in 0..MaxInv
    /\ nRecon \in 0..MaxRecon
    /\ nPrec \in 0..MaxPrec
    /\ nRestart \in 0..MaxRestart
    /\ nSysErr \in 0..MaxSysErr
    /\ flags \subseteq {"SeqChangedInSet", "FindNoChainTx", "UnlinkedNoData", "NotSettled", "CandEmpty",
                        "ReplayFailed", "VerifyFailed"}
    /\ ord \in [Blocks -> 0..(IF AllocOrdOn THEN 2 * MaxTie ELSE MaxTie - 1)]
    /\ vbState \in [Blocks -> VB!VBStates]
    /\ vbSince \in [Blocks -> 0..N]
    /\ mutDrop \subseteq Blocks
    /\ bcPoison \subseteq Blocks

BestS(s, S) == CHOOSE x \in S : \A y \in S : ~LessS(s, x, y)
DetRecalcBH(f, t) == IF \A b \in hdr \ f : CW[b] <= CW[t] THEN t ELSE MaxCW(hdr \ f)
DetBHAfterInvalid(x, f, t, curBh) == IF x \in AOS[curBh] THEN DetRecalcBH(f, t) ELSE curBh

RECURSIVE QFindMW(_, _, _)
QFindMW(st, s, fuel) ==
    IF fuel = 0 \/ st.cand = {} THEN [st EXCEPT !.mw = NoBlock]
    ELSE LET best == BestS(s, st.cand)
             path == {a \in AOS[best] : a \notin AOS[st.tip]}
             badp == {a \in path : a \in st.failed \/ a \notin st.data}
         IN IF badp = {}
            THEN [st EXCEPT !.mw = best]
            ELSE LET test == CHOOSE t \in badp : \A u \in badp : Height[u] <= Height[t]
                     above == {a \in path : Height[a] > Height[test]}
                     addUnl == test \notin st.data /\ test \notin st.failed /\ FMWCUnlinkOn
                     st1 == [st EXCEPT !.unl = IF addUnl THEN @ \cup above ELSE @,
                                       !.cand = @ \ (above \cup {test}),
                                       !.bestInv = IF test \in st.failed THEN UpdBestInv(@, best) ELSE @]
                 IN QFindMW(st1, s, fuel - 1)

RECURSIVE QConnectPath(_, _, _, _)
QConnectPath(st, s, target, fuel) ==
    IF fuel = 0 \/ st.halted \/ st.tip = target THEN st
    ELSE LET b == CHOOSE x \in AOS[target] : Height[x] = Height[st.tip] + 1
         IN IF b \notin st.data THEN [st EXCEPT !.halted = TRUE]
            ELSE IF b \in Bad THEN
                LET f1 == st.failed \cup {b} \cup (IF Mut = "faildesc" THEN {} ELSE Desc(hdr, b) \cup Desc(hdr, target))
                    t1 == IF Mut = "connectbad" THEN b ELSE st.tip
                    bh1 == DetBHAfterInvalid(b, f1, st.tip, st.bh)
                    bi1 == UpdBestInv(UpdBestInv(st.bestInv, b), target)
                IN [st EXCEPT !.failed = f1, !.bh = bh1, !.bestInv = bi1, !.cand = @ \ {b}, !.tip = t1, !.aborted = TRUE]
            ELSE LET c1 == IF PruneCandOn THEN {c \in st.cand : ~LessS(s, c, b)} ELSE st.cand
                     st1 == [st EXCEPT !.tip = b, !.scr = @ \cup {b}, !.undo = @ \cup {b}, !.cand = c1]
                 IN QConnectPath(st1, s, target, fuel - 1)

RECURSIVE QDiscPath(_, _, _)
QDiscPath(st, fk, fuel) ==
    IF fuel = 0 \/ st.halted \/ st.tip = fk THEN st
    ELSE IF st.tip \notin st.data \/ st.tip \notin st.undo
         THEN [st EXCEPT !.halted = TRUE]
         ELSE QDiscPath([st EXCEPT !.tip = Par[st.tip]], fk, fuel - 1)

RECURSIVE QABCLoop(_, _, _)
QABCLoop(st, s, fuel) ==
    IF fuel = 0 \/ st.halted THEN st
    ELSE LET st1 == QFindMW([st EXCEPT !.mw = NoBlock, !.aborted = FALSE], s, N + 1)
         IN IF st1.mw = NoBlock \/ st1.mw = st1.tip THEN st1
            ELSE LET fk == Fork(st1.tip, st1.mw)
                     stD == QDiscPath(st1, fk, N + 1)
                 IN IF stD.halted THEN stD
                    ELSE LET st2 == QConnectPath(stD, s, st1.mw, N + 1)
                         IN IF st2.halted THEN st2
                            ELSE QABCLoop(st2, s, fuel - 1)

QuiesceABCFrom(s, c0) ==
    QABCLoop([data |-> data, undo |-> undo, scr |-> scr, failed |-> failed, cand |-> c0, unl |-> unl,
              tip |-> tip, bh |-> bh, bestInv |-> bestInv, halted |-> halted, mw |-> NoBlock, aborted |-> FALSE],
             s, N + 2)

ActABCQuiesce ==
    /\ ~halted /\ fl = "none" /\ abc = "idle" /\ inv = "idle" /\ pending
    /\ LET r == IF Mut = "noabc"
                THEN [undo |-> undo, scr |-> scr, failed |-> failed, cand |-> cand, unl |-> unl,
                      tip |-> tip, bh |-> bh, bestInv |-> bestInv, halted |-> halted]
                ELSE QuiesceABCFrom(seq, cand)
       IN /\ undo' = r.undo /\ scr' = r.scr /\ failed' = r.failed /\ cand' = r.cand /\ unl' = r.unl
          /\ tip' = r.tip /\ bh' = r.bh /\ bestInv' = r.bestInv /\ halted' = r.halted
    /\ pending' = FALSE
    /\ UNCHANGED <<hdr, data, ntx, ctc, seq, nextSeq, nextRev, lastPrecWork, ord, havePruned,
                   abcVars, invVars, diskVars, cntVars, flags, sfVars, bcVars>>

ActPrecQuiesce(p) ==
    /\ LockFree /\ abc = "idle" /\ inv = "idle" /\ nPrec < MaxPrec /\ p \in hdr /\ CW[p] >= CW[tip]
    /\ LET rev == IF CW[tip] > lastPrecWork THEN -1 ELSE nextRev
           s2 == [seq EXCEPT ![p] = rev]
           c1 == IF PreciousEraseOn THEN cand \ {p} ELSE cand
           c2 == IF IsValidTx(p) /\ p \in ctc THEN {c \in c1 \cup {p} : ~LessS(s2, c, tip)} ELSE c1
           r == QuiesceABCFrom(s2, c2)
       IN /\ seq' = s2 /\ nextRev' = rev - 1 /\ lastPrecWork' = CW[tip]
          /\ undo' = r.undo /\ scr' = r.scr /\ failed' = r.failed /\ cand' = r.cand /\ unl' = r.unl
          /\ tip' = r.tip /\ bh' = r.bh /\ bestInv' = r.bestInv /\ halted' = r.halted
    /\ nPrec' = nPrec + 1 /\ pending' = FALSE
    /\ UNCHANGED <<hdr, data, ntx, ctc, nextSeq, ord, havePruned, abcVars, invVars, diskVars,
                   nPrune, nInv, nRecon, nRestart, nSysErr, flags, sfVars, bcVars>>

RECURSIVE QInvLoop(_, _, _)
QInvLoop(st, p, fuel) ==
    IF fuel = 0 \/ p \notin AOS[st.tip] THEN st
    ELSE LET d == st.tip
         IN IF d \notin data \/ d \notin undo
            THEN [st EXCEPT !.early = TRUE]
            ELSE LET nt == Par[d]
                     H == {c \in st.invH : CW[c] >= CW[nt]}
                     dd == {c \in H : d \in AOS[c]}
                     f1 == st.failed \cup {d} \cup dd
                     add == {c \in H \ dd : ~Less(c, nt) /\ c \in ntx /\ c \notin f1 /\ c \in ctc}
                     c1 == ((st.cand \ {d}) \cup {nt}) \cup (IF InvHighpowOn THEN add ELSE {})
                     bh1 == IF d \in AOS[st.bh]
                            THEN IF \E c \in H \ dd : CW[c] > CW[nt] THEN MaxCW(H \ dd) ELSE nt
                            ELSE st.bh
                 IN QInvLoop([st EXCEPT !.tip = nt, !.failed = f1, !.cand = c1, !.invH = @ \ dd,
                                        !.bh = bh1, !.invMark = d, !.invWas = TRUE], p, fuel - 1)

ActInvQuiesce(p) ==
    /\ ~halted /\ fl = "none" /\ inv = "idle" /\ abc = "idle" /\ nInv < MaxInv /\ p \in hdr /\ p # 0
    /\ LET h0 == {c \in hdr : ~InChain(c) /\ ~Less(c, Par[p]) /\ c \notin failed}
           st == QInvLoop([tip |-> tip, failed |-> failed, cand |-> cand, invH |-> h0, bh |-> bh,
                           invMark |-> p, invWas |-> FALSE, early |-> FALSE], p, N + 1)
       IN IF st.early
          THEN /\ tip' = st.tip /\ failed' = st.failed /\ cand' = st.cand /\ bh' = st.bh /\ UNCHANGED bestInv
          ELSE LET f1 == IF ~st.invWas /\ p \notin st.failed THEN st.failed \cup {p} ELSE st.failed
                   c1 == IF ~st.invWas /\ p \notin st.failed THEN st.cand \ {p} ELSE st.cand
                   f2 == f1 \cup Desc(hdr, st.invMark)
                   c2 == IF InvCleanupOn THEN c1 \cup {b \in hdr : b \in ntx /\ b \notin f1 /\ b \in ctc /\ ~Less(b, st.tip)} ELSE c1
               IN /\ tip' = st.tip /\ failed' = f2 /\ cand' = c2
                  /\ bh' = DetBHAfterInvalid(st.invMark, f2, st.tip, st.bh)
                  /\ bestInv' = UpdBestInv(bestInv, st.invMark)
    /\ nInv' = nInv + 1 /\ pending' = TRUE
    /\ UNCHANGED <<hdr, data, undo, ntx, scr, ctc, unl, seq, nextSeq, nextRev, lastPrecWork, ord, havePruned,
                   abcVars, invVars, diskVars, halted, nPrune, nRecon, nPrec, nRestart, nSysErr, flags, sfVars, bcVars>>

ActFlushQuiesce ==
    /\ LockFree /\ abc = "idle" /\ inv = "idle" /\ nRestart < MaxRestart
    /\ ~(DiskIndexIsCurrent /\ disk.tip = tip)
    /\ disk' = [disk EXCEPT !.hdr = hdr, !.data = data, !.undo = undo, !.ntx = ntx, !.scr = scr,
                            !.failed = failed, !.tip = tip, !.marker = <<>>, !.unl = {}]
    /\ UNCHANGED <<idxVars, tip, havePruned, pending, abcVars, invVars, fl, halted, cntVars, flags, sfVars, bcVars>>

ActPruneQuiesce(b) ==
    /\ LockFree /\ abc = "idle" /\ inv = "idle" /\ b \in Prunable /\ nPrune < MaxPrune
    /\ FlushMem({b})
    /\ disk' = IF MaxRestart > 0
               THEN [disk EXCEPT !.hdr = hdr, !.data = data \ {b}, !.undo = undo \ {b}, !.ntx = ntx,
                                 !.scr = scr, !.failed = failed, !.tip = tip, !.marker = <<>>, !.unl = {}]
               ELSE disk
    /\ UNCHANGED <<hdr, ntx, scr, ctc, failed, cand, seq, nextSeq, nextRev, lastPrecWork, ord, tip, pending, bh, bestInv,
                   abcVars, invVars, fl, halted, nInv, nRecon, nPrec, nRestart, nSysErr, flags, sfVars, bcVars>>
=============================================================================
