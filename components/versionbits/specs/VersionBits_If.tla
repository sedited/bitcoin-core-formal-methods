--------------------------- MODULE VersionBits_If ---------------------------
EXTENDS Integers, FiniteSets

CONSTANTS Blocks

VARIABLES absKnown, absState, absSince

absVars == <<absKnown, absState, absSince>>

VBStates == {"DEFINED", "STARTED", "LOCKED_IN", "ACTIVE", "FAILED"}

ValidVBTransition(s1, s2) ==
    \/ s1 = s2
    \/ (s1 = "DEFINED" /\ s2 = "STARTED")
    \/ (s1 = "STARTED" /\ s2 \in {"LOCKED_IN", "FAILED"})
    \/ (s1 = "LOCKED_IN" /\ s2 = "ACTIVE")

IsTerminalVB(s) == s \in {"ACTIVE", "FAILED"}

AbsActiveAfter(st, b) == st[b] = "ACTIVE"

AbsActiveAt(st, par, noBlk, genActive, b) ==
    IF par[b] = noBlk THEN genActive ELSE AbsActiveAfter(st, par[b])

AbsInit ==
    /\ absKnown \subseteq Blocks
    /\ absKnown # {}
    /\ absState \in [Blocks -> VBStates]
    /\ absSince \in [Blocks -> Int]
    /\ \A b \in Blocks :
         /\ absSince[b] >= 0
         /\ (absState[b] = "DEFINED" => absSince[b] = 0)

AbsTypeOK ==
    /\ absKnown \subseteq Blocks
    /\ absState \in [Blocks -> VBStates]
    /\ absSince \in [Blocks -> Int]
    /\ \A b \in Blocks : absSince[b] >= 0

AbsRecordBlock(b, s, sh) ==
    /\ b \in Blocks \ absKnown
    /\ s \in VBStates
    /\ sh \in Int
    /\ sh >= 0
    /\ \E p \in absKnown :
         /\ ValidVBTransition(absState[p], s)
         /\ (IsTerminalVB(absState[p]) => s = absState[p])
         /\ sh >= absSince[p]
    /\ (s = "DEFINED" => sh = 0)
    /\ absKnown' = absKnown \cup {b}
    /\ absState' = [absState EXCEPT ![b] = s]
    /\ absSince' = [absSince EXCEPT ![b] = sh]

AbsClearCache ==
    /\ UNCHANGED absVars

AbsRestart ==
    /\ absKnown' \subseteq absKnown
    /\ absKnown' # absKnown
    /\ absKnown' # {}
    /\ \A b \in absKnown' : absState'[b] = absState[b] /\ absSince'[b] = absSince[b]
    /\ \A b \in Blocks \ absKnown' : absState'[b] = "DEFINED" /\ absSince'[b] = 0

AbsNext ==
    \/ (absKnown' # absKnown /\ \E b \in Blocks \ absKnown : b \in absKnown' /\ \E s \in VBStates : s = absState'[b] /\ AbsRecordBlock(b, s, absSince'[b]))
    \/ AbsClearCache
    \/ AbsRestart

AbsStep == UNCHANGED absVars \/ AbsNext

AbsStepSpec == [][AbsStep]_absVars

AbsSpec == AbsInit /\ AbsStepSpec

=============================================================================
