---- MODULE Inbound_If ----
EXTENDS Naturals, FiniteSets

CONSTANTS Peers, MaxIn

VARIABLES absPhase, absEligible, absRemaining, absVictim, absCount

absVars == <<absPhase, absEligible, absRemaining, absVictim, absCount>>

EligibleCandidates(S, isInb, isNoBan) ==
    {p \in S : isInb[p] /\ ~isNoBan[p]}

PreferEvictPool(C, isPref, preferOn) ==
    IF preferOn /\ \E p \in C : isPref[p] THEN {p \in C : isPref[p]} ELSE C

OldestByPos(C, posMap) ==
    CHOOSE p \in C : \A q \in C : posMap[p] <= posMap[q]

YoungestByPos(C, posMap) ==
    CHOOSE p \in C : \A q \in C : posMap[q] <= posMap[p]

AbsInit ==
    /\ absPhase \in {"idle", "start"}
    /\ absEligible \subseteq Peers
    /\ absRemaining = {}
    /\ absVictim = "none"
    /\ absCount \in 0..MaxIn

AbsTypeOK ==
    /\ absPhase \in {"idle", "start", "done"}
    /\ absEligible \subseteq Peers
    /\ absRemaining \subseteq absEligible
    /\ absVictim \in Peers \cup {"none"}
    /\ absCount \in 0..MaxIn

AbsVictimEligible ==
    (absPhase = "done" /\ absVictim # "none") => absVictim \in absRemaining

AbsStart ==
    /\ absPhase = "idle"
    /\ absPhase' = "start"
    /\ absEligible' \subseteq Peers
    /\ absRemaining' = {}
    /\ absVictim' = "none"
    /\ UNCHANGED absCount

AbsEvict ==
    /\ absPhase = "start"
    /\ absPhase' = "done"
    /\ absRemaining' \subseteq absEligible
    /\ absVictim' \in IF absRemaining' = {} THEN {"none"} ELSE absRemaining'
    /\ UNCHANGED <<absEligible, absCount>>

AbsApply ==
    /\ absPhase = "done"
    /\ absPhase' = "idle"
    /\ absEligible' = {}
    /\ absRemaining' = {}
    /\ absVictim' = "none"
    /\ absCount' \in 0..MaxIn

AbsChangePeers ==
    /\ absPhase = "idle"
    /\ absCount' \in 0..MaxIn
    /\ UNCHANGED <<absPhase, absEligible, absRemaining, absVictim>>

AbsNext ==
    \/ AbsStart
    \/ AbsEvict
    \/ AbsApply
    \/ AbsChangePeers

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
