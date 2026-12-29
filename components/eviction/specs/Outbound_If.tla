---- MODULE Outbound_If ----
EXTENDS Naturals, Integers, FiniteSets

CONSTANTS Peers, MaxFull, MaxBlock, MaxProtect

VARIABLES absSt, absProt, absNProt, absTryNew, absCause

absVars == <<absSt, absProt, absNProt, absTryNew, absCause>>

AbsEvicting == {"chainsync", "extra", "extrablock"}

YoungestById(S, cidMap) ==
    CHOOSE q \in S : \A r \in S : cidMap[r] <= cidMap[q]

PickExtraBlockVictim(S, cidMap, btimeMap, blockTimeOn) ==
    IF S = {} THEN "none"
    ELSE LET y == YoungestById(S, cidMap)
         IN IF Cardinality(S) = 1 THEN (IF blockTimeOn /\ btimeMap[y] > 0 THEN "none" ELSE y)
            ELSE LET n == YoungestById(S \ {y}, cidMap)
                 IN IF blockTimeOn /\ btimeMap[y] > btimeMap[n] THEN n ELSE y

PickExtraFullVictim(S, annMap, cidMap) ==
    CHOOSE q \in S : \A r \in S : annMap[q] < annMap[r] \/ (annMap[q] = annMap[r] /\ cidMap[q] >= cidMap[r])

CanProtectPeer(isFull, nprot, maxProt, peerWork, tipWork, alreadyProt) ==
    isFull /\ nprot < maxProt /\ peerWork >= tipWork /\ ~alreadyProt

ChainSyncBehind(peerWork, tipWork) == peerWork < tipWork

NormRank(S, f) ==
    [q \in S |-> IF f[q] = 0 THEN 0
                 ELSE Cardinality({f[r] : r \in {r \in S : f[r] # 0 /\ f[r] <= f[q]}})]

AbsInit ==
    /\ absSt = [p \in Peers |-> "new"]
    /\ absProt = [p \in Peers |-> FALSE]
    /\ absNProt = 0
    /\ absTryNew = FALSE
    /\ absCause = [p \in Peers |-> "none"]

AbsTypeOK ==
    /\ absSt \in [Peers -> {"new", "conn", "marked", "gone"}]
    /\ absProt \in [Peers -> BOOLEAN]
    /\ absNProt \in 0..MaxProtect
    /\ absTryNew \in BOOLEAN
    /\ absCause \in [Peers -> {"none", "chainsync", "extra", "extrablock", "other"}]

ProtLiveSet(stMap, protMap) ==
    {p \in Peers : protMap[p] /\ stMap[p] \in {"conn", "marked"}}

EvictableSet(stMap, protMap) ==
    {p \in Peers : stMap[p] = "conn" /\ ~protMap[p]}

AbsProtCount ==
    absNProt = Cardinality(ProtLiveSet(absSt, absProt)) /\ absNProt <= MaxProtect

AbsProtectedNotEvicted ==
    \A p \in Peers : absSt[p] = "marked" /\ absCause[p] \in AbsEvicting => ~absProt[p]

AbsConnect(p) ==
    /\ absSt[p] = "new"
    /\ absSt' = [absSt EXCEPT ![p] = "conn"]
    /\ UNCHANGED <<absProt, absNProt, absTryNew, absCause>>

AbsProtect(p) ==
    /\ absSt[p] = "conn"
    /\ ~absProt[p]
    /\ absNProt < MaxProtect
    /\ absProt' = [absProt EXCEPT ![p] = TRUE]
    /\ absNProt' = absNProt + 1
    /\ UNCHANGED <<absSt, absTryNew, absCause>>

AbsToggleTryNew ==
    /\ absTryNew' = ~absTryNew
    /\ UNCHANGED <<absSt, absProt, absNProt, absCause>>

AbsMarkChainSync(p) ==
    /\ absSt[p] = "conn"
    /\ ~absProt[p]
    /\ absSt' = [absSt EXCEPT ![p] = "marked"]
    /\ absCause' = [absCause EXCEPT ![p] = "chainsync"]
    /\ UNCHANGED <<absProt, absNProt, absTryNew>>

AbsMarkOther(p) ==
    /\ absSt[p] = "conn"
    /\ absSt' = [absSt EXCEPT ![p] = "marked"]
    /\ absCause' = [absCause EXCEPT ![p] = "other"]
    /\ UNCHANGED <<absProt, absNProt, absTryNew>>

AbsExtraEvict ==
    \E M \in (SUBSET EvictableSet(absSt, absProt)) \ {{}} :
        /\ Cardinality(M) <= 2
        /\ absSt' = [p \in Peers |-> IF p \in M THEN "marked" ELSE absSt[p]]
        /\ \E cMap \in [M -> {"extra", "extrablock"}] :
            /\ absCause' = [p \in Peers |-> IF p \in M THEN cMap[p] ELSE absCause[p]]
            /\ absTryNew' \in IF \E p \in M : cMap[p] = "extra" THEN {FALSE} ELSE {absTryNew}
        /\ UNCHANGED <<absProt, absNProt>>

AbsRemove(p) ==
    /\ absSt[p] = "marked"
    /\ absSt' = [absSt EXCEPT ![p] = "gone"]
    /\ absNProt' = IF absProt[p] THEN absNProt - 1 ELSE absNProt
    /\ absProt' = [absProt EXCEPT ![p] = FALSE]
    /\ UNCHANGED <<absTryNew, absCause>>

AbsNext ==
    \/ AbsToggleTryNew
    \/ AbsExtraEvict
    \/ \E p \in Peers : AbsConnect(p) \/ AbsProtect(p) \/ AbsMarkChainSync(p) \/ AbsMarkOther(p) \/ AbsRemove(p)

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
