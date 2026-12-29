------------------------------- MODULE ChainSelect_If -------------------------------
EXTENDS Integers, FiniteSets, BlockTree

VARIABLES absHdr, absData, absFailed, absTip

absVars == <<absHdr, absData, absFailed, absTip>>

Blocks == 0..(N - 1)
HeaderAcceptable(h, f, x) == x = 0 \/ IF x \in h THEN x \notin f ELSE Par[x] \in h /\ Par[x] \notin f
MarkFailed(h, f, x) == f \cup {x} \cup Desc(h, x)
UsableBlocks(h, d, f) == {b \in h : \A a \in AOS[b] : a \in d /\ a \notin f}
MostWorkTargets(h, d, f, t) ==
    LET C == UsableBlocks(h, d, f) \cup (IF t = NoBlock THEN {} ELSE {t})
    IN IF C = {} THEN {NoBlock}
       ELSE IF t # NoBlock /\ \A c \in C : CW[c] <= CW[t] THEN {t}
       ELSE {b \in C : \A c \in C : CW[c] <= CW[b]}

AbsInit ==
    /\ absHdr = {0}
    /\ absData = {0}
    /\ absFailed = {}
    /\ absTip = 0

AbsTypeOK ==
    /\ absHdr \subseteq Blocks
    /\ absData \subseteq Blocks
    /\ absFailed \subseteq Blocks
    /\ absTip \in Blocks \cup {NoBlock}

AbsFailedClosed == \A b \in absHdr : (\E a \in AOS[b] : a \in absFailed) => b \in absFailed
AbsTipValid == absTip = NoBlock \/ (absTip \in absHdr /\ \A a \in AOS[absTip] : a \in absHdr /\ a \notin absFailed)

AbsRecvHeader(b) ==
    /\ b \in Blocks /\ b \notin absHdr /\ HeaderAcceptable(absHdr, absFailed, b)
    /\ absHdr' = absHdr \cup {b}
    /\ UNCHANGED <<absData, absFailed, absTip>>

AbsRecvBlock(b) ==
    /\ b \in absHdr /\ b \notin absData /\ b \notin absFailed /\ b # 0
    /\ absData' = absData \cup {b}
    /\ (absTip' = absTip \/ (absTip' \in absHdr /\ \A a \in AOS[absTip'] : a \in absData' /\ a \notin absFailed))
    /\ UNCHANGED <<absHdr, absFailed>>

AbsFailBlock(b) ==
    /\ b \in Blocks /\ b \notin absFailed /\ b # 0
    /\ \/ (/\ b \in absHdr /\ UNCHANGED absHdr)
       \/ (/\ b \notin absHdr /\ HeaderAcceptable(absHdr, absFailed, b) /\ absHdr' = absHdr \cup {b})
    /\ absFailed' = MarkFailed(absHdr', absFailed, b)
    /\ UNCHANGED <<absData, absTip>>

AbsSetTip(t) ==
    /\ t \in absHdr /\ t \notin absFailed
    /\ (\A a \in AOS[t] : a \in absHdr /\ a \notin absFailed)
    /\ absTip' = t
    /\ UNCHANGED <<absHdr, absData, absFailed>>

AbsInvalidateStep(d) ==
    /\ d \in absHdr /\ d # 0
    /\ absFailed' \subseteq absHdr /\ absFailed \subseteq absFailed'
    /\ absData' \subseteq absData /\ absData \ absData' \subseteq {d}
    /\ absTip' \in absHdr /\ (absTip' = absTip \/ (absTip # NoBlock /\ absTip' = Par[absTip]))
    /\ \A a \in AOS[absTip'] : a \in absHdr /\ a \notin absFailed'
    /\ UNCHANGED absHdr

AbsReconsider(p) ==
    /\ p \in absHdr
    /\ absFailed' = absFailed \ {b \in absFailed : p \in AOS[b] \/ b \in AOS[p]}
    /\ (absTip' = absTip \/ (absTip' \in absHdr /\ \A a \in AOS[absTip'] : a \in absData /\ a \notin absFailed'))
    /\ UNCHANGED <<absHdr, absData>>

AbsPrune(P) ==
    /\ P \subseteq absData
    /\ P # {}
    /\ absTip \notin P
    /\ absData' = absData \ P
    /\ UNCHANGED <<absHdr, absFailed, absTip>>

AbsRestart ==
    /\ absHdr' \subseteq absHdr \cup {0}
    /\ absData' \subseteq (absData \cup {0}) \cap absHdr'
    /\ absFailed' \subseteq absHdr'
    /\ \A b \in absHdr' : (\E a \in AOS[b] : a \in absFailed') => b \in absFailed'
    /\ (absTip' = NoBlock \/ (absTip' \in absHdr' /\ \A a \in AOS[absTip'] : a \in absHdr' /\ a \notin absFailed'))

AbsRecvHeaderAndBlock(b) ==
    /\ b \in Blocks /\ HeaderAcceptable(absHdr, absFailed, b)
    /\ absHdr' = absHdr \cup {b}
    /\ absData' = absData \cup {b}
    /\ (absTip' = absTip \/ (absTip' \in absHdr' /\ \A a \in AOS[absTip'] : a \in absData' /\ a \notin absFailed))
    /\ UNCHANGED absFailed

AbsNext ==
    \/ (absHdr' # absHdr /\ \E b \in Blocks \ absHdr : b \in absHdr' /\ (AbsRecvHeader(b) \/ AbsRecvHeaderAndBlock(b) \/ AbsFailBlock(b)))
    \/ (absData' # absData /\ \E b \in absHdr \ absData : b \in absData' /\ AbsRecvBlock(b))
    \/ (absFailed' # absFailed /\ \E b \in absHdr \ absFailed : b \in absFailed' /\ AbsFailBlock(b))
    \/ (absTip' # absTip /\ \E b \in absHdr : b = absTip' /\ AbsSetTip(b))
    \/ ((absFailed' # absFailed \/ absTip' # absTip \/ absData' # absData) /\ \E b \in absHdr : AbsInvalidateStep(b))
    \/ (absFailed' # absFailed /\ \E b \in absHdr : AbsReconsider(b))
    \/ (absData' # absData /\ \E P \in SUBSET absData : AbsPrune(P))

AbsStep == UNCHANGED absVars \/ AbsNext

AbsStepSpec == [][AbsStep]_absVars

AbsBatchStep == AbsStep \/ (\E b \in Blocks : AbsRecvHeaderAndBlock(b))

AbsBatchStepSpec == [][AbsBatchStep]_absVars

AbsRestartStep == AbsStep \/ AbsRestart

AbsSpec == AbsInit /\ [][AbsRestartStep]_absVars

=============================================================================
