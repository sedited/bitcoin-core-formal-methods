---------------------------- MODULE BlockCheck_If ----------------------------
EXTENDS Integers, FiniteSets

CONSTANTS Blocks

VARIABLES absHdrOk, absMutatedDropped, absInvalidPoisoned

absVars == <<absHdrOk, absMutatedDropped, absInvalidPoisoned>>

BlockCheckOutcomes == {"ok", "header_reject", "mutated_drop", "invalid_poison"}

OutcomePoisons(out) == out = "invalid_poison"

OutcomeAllowsRetry(out) == out \in {"ok", "mutated_drop"}

HeaderVersionOk(ver, bip34Active, bip66Active, bip65Active) ==
    /\ (~bip34Active \/ ver >= 2)
    /\ (~bip66Active \/ ver >= 3)
    /\ (~bip65Active \/ ver >= 4)

TimeOk(t, mtp, maxFuture) ==
    /\ t > mtp
    /\ t <= maxFuture

AbsHeaderBeforePoison == absInvalidPoisoned \subseteq absHdrOk

AbsHeaderBeforeMutDrop == absMutatedDropped \subseteq absHdrOk

AbsInit ==
    /\ absHdrOk \subseteq Blocks
    /\ absHdrOk # {}
    /\ absMutatedDropped = {}
    /\ absInvalidPoisoned = {}

AbsTypeOK ==
    /\ absHdrOk \subseteq Blocks
    /\ absMutatedDropped \subseteq Blocks
    /\ absInvalidPoisoned \subseteq Blocks

AbsAcceptHeader(b) ==
    /\ b \in Blocks \ absHdrOk
    /\ b \notin absInvalidPoisoned
    /\ absHdrOk' = absHdrOk \cup {b}
    /\ UNCHANGED <<absMutatedDropped, absInvalidPoisoned>>

AbsHeaderReject(b) ==
    /\ b \in Blocks
    /\ UNCHANGED absVars

AbsMutatedDrop(b) ==
    /\ b \in absHdrOk
    /\ b \notin absInvalidPoisoned
    /\ absMutatedDropped' = absMutatedDropped \cup {b}
    /\ UNCHANGED <<absHdrOk, absInvalidPoisoned>>

AbsInvalidPoison(b) ==
    /\ b \in Blocks
    /\ b \notin absInvalidPoisoned
    /\ \/ (/\ b \in absHdrOk
           /\ UNCHANGED absHdrOk)
       \/ (/\ b \notin absHdrOk
           /\ absHdrOk' = absHdrOk \cup {b})
    /\ absInvalidPoisoned' = absInvalidPoisoned \cup {b}
    /\ UNCHANGED absMutatedDropped

AbsInvalidPoisonSet(b, D) ==
    /\ b \in Blocks
    /\ b \notin absInvalidPoisoned
    /\ \/ (/\ b \in absHdrOk
           /\ UNCHANGED absHdrOk)
       \/ (/\ b \notin absHdrOk
           /\ absHdrOk' = absHdrOk \cup {b})
    /\ b \in D
    /\ D \subseteq absHdrOk'
    /\ absInvalidPoisoned' = absInvalidPoisoned \cup D
    /\ UNCHANGED absMutatedDropped

AbsClearPoison(P) ==
    /\ P \subseteq absInvalidPoisoned
    /\ P # {}
    /\ absInvalidPoisoned' = absInvalidPoisoned \ P
    /\ UNCHANGED <<absHdrOk, absMutatedDropped>>

AbsRestart ==
    /\ absHdrOk' \subseteq absHdrOk
    /\ absHdrOk' # {}
    /\ absMutatedDropped' = {}
    /\ absInvalidPoisoned' \subseteq absHdrOk'

AbsNext ==
    \/ (absHdrOk' # absHdrOk /\ \E b \in Blocks \ absHdrOk : b \in absHdrOk' /\ (AbsAcceptHeader(b) \/ AbsInvalidPoison(b)))
    \/ (absMutatedDropped' # absMutatedDropped /\ \E b \in absHdrOk : b \in absMutatedDropped' /\ AbsMutatedDrop(b))
    \/ (absInvalidPoisoned' # absInvalidPoisoned /\ \E b \in absHdrOk : b \in absInvalidPoisoned' /\ AbsInvalidPoison(b))
    \/ (absInvalidPoisoned' # absInvalidPoisoned /\ \E b \in absInvalidPoisoned' \ absInvalidPoisoned :
          AbsInvalidPoisonSet(b, absInvalidPoisoned' \ absInvalidPoisoned))
    \/ (absInvalidPoisoned' # absInvalidPoisoned /\ \E P \in SUBSET absInvalidPoisoned : AbsClearPoison(P))
    \/ \E b \in Blocks : AbsHeaderReject(b)

AbsStep == UNCHANGED absVars \/ AbsNext

AbsStepSpec == [][AbsStep]_absVars

AbsRestartStep == AbsStep \/ AbsRestart

AbsSpec == AbsInit /\ AbsStepSpec

=============================================================================
