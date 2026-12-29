---- MODULE TxGraph_If ----
EXTENDS Integers, FiniteSets, FeeFrac, Util

CONSTANTS
  MaxTx,
  MaxClusterCount,
  MaxClusterSize

VARIABLES
  absMainTxs,
  absMainAnc,
  absHaveStaging,
  absStgTxs,
  absStgAnc,
  absFee,
  absSize

absVars == <<absMainTxs, absMainAnc, absHaveStaging, absStgTxs, absStgAnc, absFee, absSize>>

TX == 1..MaxTx

EmptyAnc == [t \in TX |-> {}]

GraphDesc(S, a, t) == {u \in S : t \in a[u]}

GraphAcyclic(S, a) ==
  \A t \in S : \A u \in S : (u \in a[t] /\ t \in a[u]) => u = t

GraphUndirStep(S, a, U) ==
  U \cup UNION {a[u] \cup GraphDesc(S, a, u) : u \in U}

RECURSIVE GraphCompRec(_, _, _)
GraphCompRec(S, a, U) ==
  LET U2 == GraphUndirStep(S, a, U)
  IN IF U2 = U THEN U ELSE GraphCompRec(S, a, U2)

GraphComp(S, a, t) ==
  IF t \notin S THEN {} ELSE GraphCompRec(S, a, {t})

GraphComponents(S, a) ==
  {GraphComp(S, a, t) : t \in S}

ClusterOversized(C, sz) ==
  Cardinality(C) > MaxClusterCount \/ (MaxClusterSize > 0 /\ SumOf(C, sz) > MaxClusterSize)

GraphOversized(S, a, sz) ==
  \E C \in GraphComponents(S, a) : ClusterOversized(C, sz)

GraphDirectAnc(S, a, p, c, t) ==
  IF t \notin S THEN {}
  ELSE IF t = c /\ p \in S THEN a[t] \cup {p} ELSE a[t]

RECURSIVE GraphTCRec(_, _)
GraphTCRec(S, a) ==
  LET a2 == [t \in TX |-> IF t \notin S THEN {} ELSE a[t] \cup UNION {a[u] : u \in a[t] \cap S}]
  IN IF a2 = a THEN a ELSE GraphTCRec(S, a2)

GraphAddDep(S, a, p, c) ==
  GraphTCRec(S, [t \in TX |-> GraphDirectAnc(S, a, p, c, t)])

GraphValidAnc(S, a) ==
  /\ \A t \in TX : IF t \in S THEN t \in a[t] /\ a[t] \subseteq S ELSE a[t] = {}
  /\ GraphAcyclic(S, a)

AbsInit ==
  /\ absMainTxs = {}
  /\ absMainAnc = EmptyAnc
  /\ absHaveStaging = FALSE
  /\ absStgTxs = {}
  /\ absStgAnc = EmptyAnc
  /\ absFee = [t \in TX |-> 0]
  /\ absSize = [t \in TX |-> 0]

AbsTypeOK ==
  /\ absMainTxs \subseteq TX
  /\ absHaveStaging \in BOOLEAN
  /\ absStgTxs \subseteq TX
  /\ (~absHaveStaging => absStgTxs = {})
  /\ GraphValidAnc(absMainTxs, absMainAnc)
  /\ GraphValidAnc(absStgTxs, absStgAnc)

AbsAddTx(t) ==
  /\ t \in TX /\ t \notin absMainTxs /\ t \notin absStgTxs
  /\ IF absHaveStaging THEN
       /\ absStgTxs' = absStgTxs \cup {t}
       /\ absStgAnc' = [absStgAnc EXCEPT ![t] = {t}]
       /\ UNCHANGED <<absMainTxs, absMainAnc>>
     ELSE
       /\ absMainTxs' = absMainTxs \cup {t}
       /\ absMainAnc' = [absMainAnc EXCEPT ![t] = {t}]
       /\ UNCHANGED <<absStgTxs, absStgAnc>>
  /\ \A u \in TX \ {t} : absFee'[u] = absFee[u] /\ absSize'[u] = absSize[u]
  /\ absSize'[t] >= 0
  /\ UNCHANGED absHaveStaging

AbsAddDep(p, c) ==
  /\ p \in TX /\ c \in TX /\ p # c
  /\ IF absHaveStaging THEN
       /\ p \in absStgTxs /\ c \in absStgTxs /\ c \notin absStgAnc[p]
       /\ absStgTxs' = absStgTxs
       /\ absStgAnc' = GraphAddDep(absStgTxs, absStgAnc, p, c)
       /\ UNCHANGED <<absMainTxs, absMainAnc>>
     ELSE
       /\ p \in absMainTxs /\ c \in absMainTxs /\ c \notin absMainAnc[p]
       /\ absMainTxs' = absMainTxs
       /\ absMainAnc' = GraphAddDep(absMainTxs, absMainAnc, p, c)
       /\ UNCHANGED <<absStgTxs, absStgAnc>>
  /\ UNCHANGED <<absHaveStaging, absFee, absSize>>

AbsRemoveTx(t) ==
  /\ t \in TX
  /\ IF absHaveStaging THEN
       /\ t \in absStgTxs
       /\ absStgTxs' = absStgTxs \ {t}
       /\ GraphValidAnc(absStgTxs', absStgAnc')
       /\ \A u \in absStgTxs' : absStgAnc'[u] \subseteq absStgAnc[u] \ {t}
       /\ UNCHANGED <<absMainTxs, absMainAnc>>
     ELSE
       /\ t \in absMainTxs
       /\ absMainTxs' = absMainTxs \ {t}
       /\ GraphValidAnc(absMainTxs', absMainAnc')
       /\ \A u \in absMainTxs' : absMainAnc'[u] \subseteq absMainAnc[u] \ {t}
       /\ UNCHANGED <<absStgTxs, absStgAnc>>
  /\ UNCHANGED <<absHaveStaging, absFee, absSize>>

AbsDestroyRef(t) ==
  /\ t \in TX /\ (t \in absMainTxs \/ t \in absStgTxs)
  /\ absMainTxs' = absMainTxs \ {t}
  /\ GraphValidAnc(absMainTxs', absMainAnc')
  /\ \A u \in absMainTxs' : absMainAnc'[u] \subseteq absMainAnc[u] \ {t}
  /\ absStgTxs' = absStgTxs \ {t}
  /\ GraphValidAnc(absStgTxs', absStgAnc')
  /\ \A u \in absStgTxs' : absStgAnc'[u] \subseteq absStgAnc[u] \ {t}
  /\ UNCHANGED <<absHaveStaging, absFee, absSize>>

AbsSetFee(t) ==
  /\ t \in TX
  /\ \A u \in TX \ {t} : absFee'[u] = absFee[u]
  /\ UNCHANGED <<absMainTxs, absMainAnc, absHaveStaging, absStgTxs, absStgAnc, absSize>>

AbsStartStaging ==
  /\ ~absHaveStaging
  /\ absHaveStaging' = TRUE
  /\ absStgTxs' = absMainTxs
  /\ absStgAnc' = absMainAnc
  /\ UNCHANGED <<absMainTxs, absMainAnc, absFee, absSize>>

AbsCommitStaging ==
  /\ absHaveStaging
  /\ absHaveStaging' = FALSE
  /\ absMainTxs' = absStgTxs
  /\ absMainAnc' = absStgAnc
  /\ absStgTxs' = {}
  /\ absStgAnc' = EmptyAnc
  /\ UNCHANGED <<absFee, absSize>>

AbsAbortStaging ==
  /\ absHaveStaging
  /\ absHaveStaging' = FALSE
  /\ absStgTxs' = {}
  /\ absStgAnc' = EmptyAnc
  /\ UNCHANGED <<absMainTxs, absMainAnc, absFee, absSize>>

AbsTrim ==
  /\ IF absHaveStaging THEN
       LET rem == absStgTxs \ absStgTxs'
       IN /\ absStgTxs' \subseteq absStgTxs
          /\ \A t \in rem : GraphDesc(absStgTxs, absStgAnc, t) \subseteq rem
          /\ GraphValidAnc(absStgTxs', absStgAnc')
          /\ \A u \in absStgTxs' : absStgAnc'[u] \subseteq absStgAnc[u] \ rem
          /\ ~GraphOversized(absStgTxs', absStgAnc', absSize)
          /\ UNCHANGED <<absMainTxs, absMainAnc>>
     ELSE
       LET rem == absMainTxs \ absMainTxs'
       IN /\ absMainTxs' \subseteq absMainTxs
          /\ \A t \in rem : GraphDesc(absMainTxs, absMainAnc, t) \subseteq rem
          /\ GraphValidAnc(absMainTxs', absMainAnc')
          /\ \A u \in absMainTxs' : absMainAnc'[u] \subseteq absMainAnc[u] \ rem
          /\ ~GraphOversized(absMainTxs', absMainAnc', absSize)
          /\ UNCHANGED <<absStgTxs, absStgAnc>>
  /\ UNCHANGED <<absHaveStaging, absFee, absSize>>

AbsNext ==
  \/ \E t \in TX : AbsAddTx(t) \/ AbsRemoveTx(t) \/ AbsDestroyRef(t) \/ AbsSetFee(t)
  \/ \E p \in TX, c \in TX : AbsAddDep(p, c)
  \/ AbsStartStaging
  \/ AbsCommitStaging
  \/ AbsAbortStaging
  \/ AbsTrim

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
