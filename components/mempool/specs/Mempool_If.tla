---- MODULE Mempool_If ----
EXTENDS Naturals, Integers, FiniteSets, FeeFrac, Util

CONSTANTS
  Txs,
  In,
  Out,
  Truc,
  Size,
  MaxCluster,
  MaxPool,
  MaxBytes,
  TrucMax,
  TrucChildMax

VARIABLES
  absMp,
  absDeps,
  absDelta,
  absMinFee

absVars == <<absMp, absDeps, absDelta, absMinFee>>

RemovalReasons == {"EXPIRY", "SIZELIMIT", "REORG", "BLOCK", "CONFLICT", "REPLACED"}

MpParent(p, c) == Out[p] \cap In[c] # {}
MpSpends(T) == UNION {In[t] : t \in T}
MpDescOf(S, D) == S \cup {c \in Txs : \E a \in S : <<a, c>> \in D}
MpAncOf(S, D) == S \cup {a \in Txs : \E c \in S : <<a, c>> \in D}
MpPoolPar(A, P) == {q \in P : \E a \in A : MpParent(q, a)}
MpConf(A, P) == {m \in P : In[m] \cap MpSpends(A) # {}}
MpOverLimit(P) == Cardinality(P) > MaxPool \/ (MaxBytes > 0 /\ SumOf(P, Size) > MaxBytes)
MpTrucSizeOk(t) == t \notin Truc \/ (TrucMax = 0 \/ Size[t] <= TrucMax)
MpTrucChildSizeOk(t) == t \notin Truc \/ Size[t] <= TrucChildMax

MpTrucValid(P, D) ==
  /\ \A t \in P \cap Truc :
       /\ Cardinality(MpAncOf({t}, D) \cap P) <= 2
       /\ Cardinality(MpDescOf({t}, D) \cap P) <= 2
       /\ MpPoolPar({t}, P) \subseteq Truc
       /\ MpTrucSizeOk(t)
       /\ (MpPoolPar({t}, P) # {} => MpTrucChildSizeOk(t))
  /\ \A t \in P \ Truc : MpPoolPar({t}, P) \cap Truc = {}

AbsInit ==
  /\ absMp = {}
  /\ absDeps = {}
  /\ absDelta = [t \in Txs |-> 0]
  /\ absMinFee = <<0, 1>>

AbsTypeOK ==
  /\ absMp \subseteq Txs
  /\ absDeps \subseteq Txs \X Txs
  /\ absDelta \in [Txs -> Int]
  /\ absMinFee[2] >= 1

AbsNoConflicts == \A t, u \in absMp : t # u => In[t] \cap In[u] = {}
AbsDepsComplete == \A p, c \in absMp : MpParent(p, c) => <<p, c>> \in absDeps
AbsDepsSound == absDeps \subseteq absMp \X absMp
AbsTrucOK == MpTrucValid(absMp, absDeps)

AbsRemoveWithReason(rem, r) ==
  /\ r \in RemovalReasons
  /\ rem \subseteq absMp
  /\ (r \in {"EXPIRY", "SIZELIMIT", "REORG", "CONFLICT", "REPLACED"} => MpDescOf(rem, absDeps) \cap absMp \subseteq rem)

AbsAccept ==
  /\ absMp' \subseteq Txs
  /\ \A t, u \in absMp' : t # u => In[t] \cap In[u] = {}
  /\ LET rem == absMp \ absMp'
         add == absMp' \ absMp
     IN /\ AbsRemoveWithReason(rem, "CONFLICT")
        /\ MpConf(add, absMp) \subseteq rem
        /\ absDeps' \subseteq absMp' \X absMp'
        /\ \A x \in absMp' : <<x, x>> \notin absDeps'
        /\ {e \in absDeps : e[1] \in absMp' /\ e[2] \in absMp'} \subseteq absDeps'
        /\ \A p, c \in absMp' : MpParent(p, c) => <<p, c>> \in absDeps'
  /\ absMinFee'[2] >= 1
  /\ FRGe(absMinFee'[1], absMinFee'[2], absMinFee[1], absMinFee[2])
  /\ UNCHANGED absDelta

AbsConnect ==
  /\ absMp' \subseteq absMp
  /\ LET rem == absMp \ absMp'
     IN /\ \A x \in rem :
             (MpDescOf({x}, absDeps) \cap absMp \subseteq rem)
             \/ (MpAncOf({x}, absDeps) \cap absMp \subseteq rem)
        /\ absDeps' = {e \in absDeps : e[1] \in absMp' /\ e[2] \in absMp'}
  /\ \A t \in Txs : absDelta'[t] = absDelta[t] \/ (t \notin absMp' /\ absDelta'[t] = 0)
  /\ UNCHANGED absMinFee

AbsReorgStep ==
  /\ absMp' \subseteq Txs
  /\ \A t, u \in absMp' : t # u => In[t] \cap In[u] = {}
  /\ LET rem == absMp \ absMp'
         add == absMp' \ absMp
     IN /\ \A x \in rem :
             (MpDescOf({x}, absDeps) \cap absMp \subseteq rem)
             \/ (MpAncOf({x}, absDeps) \cap absMp \subseteq rem)
        /\ MpConf(add, absMp) \subseteq rem
        /\ absDeps' \subseteq absMp' \X absMp'
        /\ \A x \in absMp' : <<x, x>> \notin absDeps'
        /\ {e \in absDeps : e[1] \in absMp' /\ e[2] \in absMp'} \subseteq absDeps'
        /\ \A p, c \in absMp' : (MpParent(p, c) /\ c \in add) => <<p, c>> \in absDeps'
  /\ \A t \in Txs : absDelta'[t] = absDelta[t] \/ (t \notin absMp' /\ absDelta'[t] = 0)
  /\ absMinFee'[2] >= 1
  /\ FRGe(absMinFee'[1], absMinFee'[2], absMinFee[1], absMinFee[2])

AbsExpire ==
  /\ \E S \in (SUBSET absMp) \ {{}} :
       LET rem == MpDescOf(S, absDeps) \cap absMp
       IN /\ AbsRemoveWithReason(rem, "EXPIRY")
          /\ absMp' = absMp \ rem
          /\ absDeps' = {e \in absDeps : e[1] \in absMp' /\ e[2] \in absMp'}
  /\ UNCHANGED <<absDelta, absMinFee>>

AbsPrioritise(t) ==
  /\ t \in Txs
  /\ absDelta' \in [Txs -> Int]
  /\ \A u \in Txs \ {t} : absDelta'[u] = absDelta[u]
  /\ UNCHANGED <<absMp, absDeps, absMinFee>>

AbsDecayFee ==
  /\ absMinFee' = <<0, 1>>
  /\ UNCHANGED <<absMp, absDeps, absDelta>>

AbsNext ==
  \/ AbsAccept
  \/ AbsConnect
  \/ AbsReorgStep
  \/ AbsExpire
  \/ \E t \in Txs : AbsPrioritise(t)
  \/ AbsDecayFee

AbsStep == AbsNext \/ UNCHANGED absVars

AbsStepSpec == [][AbsStep]_absVars

AbsSpec == AbsInit /\ AbsStepSpec

====
