------------------------------- MODULE Orphanage_If -------------------------------
EXTENDS Naturals, FiniteSets

CONSTANTS OrphPeers, OrphTxs, MaxLatScore, MaxMemPerPeer

VARIABLES absOrph, absRecon

absVars == <<absOrph, absRecon>>

AbsInit ==
    /\ absOrph = [t \in OrphTxs |-> {}]
    /\ absRecon = [t \in OrphTxs |-> {}]

AbsTypeOK ==
    /\ absOrph \in [OrphTxs -> SUBSET OrphPeers]
    /\ absRecon \in [OrphTxs -> SUBSET OrphPeers]

AbsReconSubset == \A t \in OrphTxs : absRecon[t] \subseteq absOrph[t]
AbsOneReconPerTx == \A t \in OrphTxs : Cardinality(absRecon[t]) <= 1

ValidTrim(o0, r0, o1, r1) ==
    /\ \A t \in OrphTxs : o1[t] \subseteq o0[t]
    /\ \A t \in OrphTxs : r1[t] \subseteq o1[t]
    /\ \A t \in OrphTxs :
        IF r0[t] = {} \/ o1[t] = {} THEN r1[t] = {}
        ELSE IF r0[t] \subseteq o1[t] THEN r1[t] = r0[t]
        ELSE Cardinality(r1[t]) = 1

AbsAdd(p, t) ==
    /\ p \notin absOrph[t]
    /\ LET o0 == [absOrph EXCEPT ![t] = @ \cup {p}]
       IN ValidTrim(o0, absRecon, absOrph', absRecon')

AbsAddAnnouncer(p, t) ==
    /\ absOrph[t] # {} /\ p \notin absOrph[t]
    /\ LET o0 == [absOrph EXCEPT ![t] = @ \cup {p}]
       IN ValidTrim(o0, absRecon, absOrph', absRecon')

AbsEraseTx(t) ==
    /\ absOrph[t] # {}
    /\ LET o0 == [absOrph EXCEPT ![t] = {}]
           r0 == [absRecon EXCEPT ![t] = {}]
       IN ValidTrim(o0, r0, absOrph', absRecon')

AbsEraseForPeer(p) ==
    /\ \E t \in OrphTxs : p \in absOrph[t]
    /\ LET o0 == [t \in OrphTxs |-> absOrph[t] \ {p}]
           r0 == [t \in OrphTxs |->
               IF p \in absRecon[t]
               THEN IF o0[t] = {} THEN {} ELSE {CHOOSE q \in o0[t] : TRUE}
               ELSE absRecon[t]]
       IN /\ \A t \in OrphTxs : absOrph'[t] \subseteq o0[t]
          /\ \A t \in OrphTxs : absRecon'[t] \subseteq absOrph'[t]
          /\ \A t \in OrphTxs :
              IF absRecon[t] = {} \/ absOrph'[t] = {} THEN absRecon'[t] = {}
              ELSE IF (absRecon[t] \ {p}) \subseteq absOrph'[t] /\ (absRecon[t] \ {p}) # {}
                   THEN absRecon'[t] = absRecon[t]
                   ELSE Cardinality(absRecon'[t]) = 1
          /\ \A t \in OrphTxs : r0[t] \subseteq o0[t]

AbsEraseForBlock(S) ==
    /\ \E t \in S : absOrph[t] # {}
    /\ LET o0 == [t \in OrphTxs |-> IF t \in S THEN {} ELSE absOrph[t]]
           r0 == [t \in OrphTxs |-> IF t \in S THEN {} ELSE absRecon[t]]
       IN ValidTrim(o0, r0, absOrph', absRecon')

AbsMarkChildren(S) ==
    /\ S # {}
    /\ \A t \in S : absOrph[t] # {} /\ absRecon[t] = {}
    /\ absRecon' \in [OrphTxs -> SUBSET OrphPeers]
    /\ \A t \in OrphTxs :
        IF t \in S THEN Cardinality(absRecon'[t]) = 1 /\ absRecon'[t] \subseteq absOrph[t]
        ELSE absRecon'[t] = absRecon[t]
    /\ UNCHANGED absOrph

AbsMarkRecon(p, t) ==
    /\ p \in absOrph[t] /\ absRecon[t] = {}
    /\ absRecon' = [absRecon EXCEPT ![t] = {p}]
    /\ UNCHANGED absOrph

AbsTakeRecon(p, t) ==
    /\ p \in absRecon[t]
    /\ absRecon' = [absRecon EXCEPT ![t] = {}]
    /\ UNCHANGED absOrph

AbsNext ==
    \/ \E p \in OrphPeers, t \in OrphTxs : AbsAdd(p, t) \/ AbsAddAnnouncer(p, t) \/ AbsMarkRecon(p, t) \/ AbsTakeRecon(p, t)
    \/ \E t \in OrphTxs : AbsEraseTx(t)
    \/ \E S \in SUBSET OrphTxs : AbsEraseForBlock(S) \/ AbsMarkChildren(S)
    \/ \E p \in OrphPeers : AbsEraseForPeer(p)

AbsSpec == AbsInit /\ [][AbsNext]_absVars

OrphanTxSet(o) == {t \in OrphTxs : o[t] # {}}
AddOrphAnnouncer(o, t, p) == [o EXCEPT ![t] = @ \cup {p}]
EraseOrphTx(o, t) == [o EXCEPT ![t] = {}]
EraseOrphPeer(o, p) == [t \in OrphTxs |-> o[t] \ {p}]
HandoffWorksetPeer(o, ws, p) ==
    {w \in ws : p \notin w[2]}
    \cup {<<w[1], o[w[1]] \ {p}>> : w \in {v \in ws : p \in v[2] /\ o[v[1]] \ {p} # {}}}
HandoffWorksetTx(o, ws, t, p) ==
    LET hit == {w \in ws : w[1] = t /\ p \in w[2]}
        rest == o[t] \ {p}
    IN (ws \ hit) \cup (IF rest # {} THEN {<<w[1], rest>> : w \in hit} ELSE {})
LimitsPositive == MaxLatScore > 0 /\ MaxMemPerPeer > 0

=============================================================================
