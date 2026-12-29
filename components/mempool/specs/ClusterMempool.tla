--------------------------- MODULE ClusterMempool ---------------------------
EXTENDS Naturals, Integers, FiniteSets, Sequences, Util, FeeFrac

CONSTANTS Txs,
          In, Out,
          Genesis,
          Blocks, Par,
          BTx,
          Packages,
          NonFinal, NonFinalAt,
          MaxCluster,
          MaxPool,
          MaxDQ,
          MaxOps,
          MaxReorg, MaxPrio,
          Cal,
          FeeMode, Fee, Size, Truc, Dust,
          MinRelay, Incr, RateDen,
          MaxConfl, MaxBytes, TrucMax, TrucChildMax, Decay, ExpiryOn,
          Rank

VARIABLES chain,
          mp,
          deps,
          delta,
          gfee,
          dq,
          rp,
          rTarget,
          rInv,
          rAdd,
          vUpd,
          nOps, nReorg, nPrio,
          flags,
          minfee, fblk

vars == <<chain, mp, deps, delta, gfee, dq, rp, rTarget, rInv, rAdd, vUpd, nOps, nReorg, nPrio, flags, minfee, fblk>>
idle == rp = "idle"
quiet == rp \in {"idle", "gap"}

-----------------------------------------------------------------------------
RECURSIVE PathTo(_)
PathTo(b) == IF b = 0 THEN <<0>> ELSE Append(PathTo(Par[b]), b)
Tip == chain[Len(chain)]
ChainTxs(c) == UNION {Range(BTx[c[i]]) : i \in 1..Len(c)}
RECURSIVE Apply(_, _)
Apply(u, s) == IF s = <<>> THEN u
               ELSE IF u = {"bad"} \/ ~(In[Head(s)] \subseteq u) THEN {"bad"}
               ELSE Apply((u \ In[Head(s)]) \cup Out[Head(s)], Tail(s))
RECURSIVE ChainSeq(_)
ChainSeq(c) == IF c = <<>> THEN <<>> ELSE BTx[Head(c)] \o ChainSeq(Tail(c))
UTXO(c) == Apply(Genesis, ChainSeq(c))
ValidPath(b) == UTXO(PathTo(b)) # {"bad"}
OnPath(a, b) == a \in Range(PathTo(b))

Parent(p, c) == Out[p] \cap In[c] # {}
RECURSIVE TC(_)
TC(R) == LET S == R \cup {<<a, c>> \in Txs \X Txs : \E b \in Txs : <<a, b>> \in R /\ <<b, c>> \in R}
         IN IF S = R THEN R ELSE TC(S)
Restrict(D, T) == {e \in D : e[1] \in T /\ e[2] \in T}
DescOf(S, D) == S \cup {c \in Txs : \E a \in S : <<a, c>> \in D}
AncOf(S, D) == S \cup {a \in Txs : \E c \in S : <<a, c>> \in D}
RECURSIVE Comp(_, _, _)
Comp(S, T, D) == LET S2 == S \cup {y \in T : \E x \in S : <<x, y>> \in D \/ <<y, x>> \in D}
                 IN IF S2 = S THEN S ELSE Comp(S2, T, D)
TG == INSTANCE TxGraph_If WITH
    MaxTx <- Cardinality(Txs),
    MaxClusterCount <- MaxCluster,
    MaxClusterSize <- 0,
    absMainTxs <- mp,
    absMainAnc <- [t \in Txs |-> IF t \in mp THEN AncOf({t}, deps) \cap mp ELSE {}],
    absHaveStaging <- FALSE,
    absStgTxs <- {},
    absStgAnc <- [t \in Txs |-> {}],
    absFee <- [t \in Txs |-> Fee[t] + gfee[t]],
    absSize <- Size

RemovalReasons == {"EXPIRY", "SIZELIMIT", "REORG", "BLOCK", "CONFLICT", "REPLACED"}

Oversized(T, D) == \E x \in T : TG!ClusterOversized(Comp({x}, T, D), Size)
Spends(T) == UNION {In[t] : t \in T}
Creates(T) == UNION {Out[t] : t \in T}
NextTx(S) == {c \in mp : \E s \in S : Parent(s, c)}

RemovalFlag(R, D) == IF \E x \in R : ~(DescOf({x}, D) \subseteq R) /\ ~(AncOf({x}, D) \subseteq R)
                     THEN {"PartialRemoval"} ELSE {}
QueryFlag(T, D) == IF Oversized(T, D) THEN {"QueryOversized"} ELSE {}

LimitChoices(T, D) == {R \in SUBSET T : (Cal = "limitany" \/ DescOf(R, D) = R) /\ Cardinality(T \ R) <= MaxPool}

Gt(x, y) == FRGt(x[1], x[2], y[1], y[2])
Ge(x, y) == FRGe(x[1], x[2], y[1], y[2])
Zero == <<0, 1>>
RelayRate == <<MinRelay, RateDen>>
IncrRate == <<Incr, RateDen>>
Plus(x, y) == <<x[1] * y[2] + y[1] * x[2], x[2] * y[2]>>
Minus(x, y) == <<x[1] * y[2] - y[1] * x[2], x[2] * y[2]>>
Pays(f, s, r) == f * r[2] >= r[1] * s
CFee(t) == Fee[t] + delta[t]
SumM(S, g) == SumOf(S, [t \in Txs |-> Fee[t] + g[t]])
SumC(S) == SumOf(S, [t \in Txs |-> Fee[t] + delta[t]])
SumS(S) == SumOf(S, Size)
FR(S, g) == <<SumM(S, g), SumS(S)>>
CR(S) == <<SumC(S), SumS(S)>>

Closed(S, C, D) == \A s \in S : AncOf({s}, D) \cap C \subseteq S
RECURSIVE Chunks(_, _, _)
Chunks(C, D, g) ==
    IF C = {} THEN <<>>
    ELSE LET cand == {S \in SUBSET C : S # {} /\ Closed(S, C, D)}
             r == [S \in cand |-> FR(S, g)]
             top == {S \in cand : \A S2 \in cand : ~Gt(r[S2], r[S])}
             b == CHOOSE S \in top : \A S2 \in top : Cardinality(S) <= Cardinality(S2)
         IN <<b>> \o Chunks(C \ b, D, g)
Clusters(T, D) == {Comp({x}, T, D) : x \in T}
ChunkSet(T, D, g) == UNION {Range(Chunks(K, D, g)) : K \in Clusters(T, D)}
ChunkOf(t, T, D, g) == CHOOSE X \in Range(Chunks(Comp({t}, T, D), D, g)) : t \in X
RECURSIVE SortC(_, _)
SortC(X, g) == IF X = {} THEN <<>>
               ELSE LET m == CHOOSE c \in X : \A d \in X : ~Gt(FR(d, g), FR(c, g)) IN <<FR(m, g)>> \o SortC(X \ {m}, g)
RECURSIVE Pts(_)
Pts(s) == IF s = <<>> THEN <<<<0, 0>>>>
          ELSE LET p == Pts(SubSeq(s, 1, Len(s) - 1)) l == p[Len(p)] IN Append(p, <<l[1] + s[Len(s)][2], l[2] + s[Len(s)][1]>>)
At(p, x) == IF x >= p[Len(p)][1] THEN <<p[Len(p)][2], 1>>
            ELSE LET i == CHOOSE i \in 2..Len(p) : p[i - 1][1] <= x /\ x <= p[i][1]
                     ds == p[i][1] - p[i - 1][1]
                 IN <<p[i - 1][2] * ds + (x - p[i - 1][1]) * (p[i][2] - p[i - 1][2]), ds>>
DiagCmp(a, b) == LET pa == Pts(a) pb == Pts(b) xs == {pa[i][1] : i \in 1..Len(pa)} \cup {pb[i][1] : i \in 1..Len(pb)}
                 IN [ge |-> \A x \in xs : Ge(At(pa, x), At(pb, x)), gt |-> \E x \in xs : Gt(At(pa, x), At(pb, x))]
Diagram(T, D, g) == SortC(ChunkSet(T, D, g), g)

Over(T) == Cardinality(T) > MaxPool \/ (MaxBytes > 0 /\ SumS(T) > MaxBytes)
Worst(T, D, g) == LET cs == ChunkSet(T, D, g)
                      dc == {X \in cs : DescOf(X, D) \cap T \subseteq X}
                  IN IF Cal = "trimtop" THEN {X \in dc : \A Y \in dc : ~Gt(FR(Y, g), FR(X, g))}
                     ELSE {X \in dc : \A Y \in cs : ~Gt(FR(X, g), FR(Y, g))}
Eq(x, y) == ~Gt(x, y) /\ ~Gt(y, x)
EqPrefix(X, T, D, g) ==
    LET cs == Chunks(Comp(X, T, D), D, g)
        i == CHOOSE i \in 1..Len(cs) : cs[i] = X
        js == {j \in 1..i : \A k \in j..i : Eq(FR(cs[k], g), FR(X, g))}
    IN SumS(UNION {cs[j] : j \in js})
MaxRank(X) == CHOOSE r \in {Rank[t] : t \in X} : \A t \in X : Rank[t] <= r
WorstOne(W, T, D, g) ==
    CHOOSE X \in W : \A Y \in W \ {X} :
        \/ EqPrefix(X, T, D, g) > EqPrefix(Y, T, D, g)
        \/ (EqPrefix(X, T, D, g) = EqPrefix(Y, T, D, g) /\ MaxRank(X) > MaxRank(Y))
RECURSIVE TrimOuts(_, _, _, _, _)
TrimOuts(T, D, g, mf, fb) ==
    IF T = {} \/ ~Over(T) THEN {[rem |-> {}, mf |-> mf, fb |-> fb]}
    ELSE IF Cal = "trimany" THEN {[rem |-> R, mf |-> mf, fb |-> fb] : R \in {R \in LimitChoices(T, D) : R # {}}}
    ELSE UNION {LET r == Plus(FR(X, g), IncrRate)
                    up == Cal # "nominbump" /\ Gt(r, mf)
                IN {[o EXCEPT !.rem = o.rem \cup X] : o \in TrimOuts(T \ X, D, g, IF up THEN r ELSE mf, IF up THEN FALSE ELSE fb)}
               : X \in {WorstOne(Worst(T, D, g), T, D, g)}}

RECURSIVE TopoSeq(_, _)
TopoSeq(X, D) ==
    IF X = {} THEN <<>>
    ELSE LET r == {t \in X : AncOf({t}, D) \cap X = {t}}
             m == CHOOSE t \in r : \A u \in r : Rank[t] <= Rank[u]
         IN <<m>> \o TopoSeq(X \ {m}, D)
RECURSIVE LinOf(_, _)
LinOf(cs, D) == IF cs = <<>> THEN <<>> ELSE TopoSeq(Head(cs), D) \o LinOf(Tail(cs), D)
RECURSIVE Reach(_, _, _)
Reach(S, I, E) == LET S2 == S \cup {y \in I : \E x \in S : <<x, y>> \in E \/ <<y, x>> \in E}
                  IN IF S2 = S THEN S ELSE Reach(S2, I, E)
TrimFirst(a, b, cr) == \/ Gt(cr[a], cr[b])
                       \/ (Eq(cr[a], cr[b]) /\ cr[a][2] < cr[b][2])
                       \/ (Eq(cr[a], cr[b]) /\ cr[a][2] = cr[b][2] /\ Rank[a] < Rank[b])
RECURSIVE TrimGreedy(_, _, _, _, _, _)
TrimGreedy(G, par, E, cr, inc, tried) ==
    LET ready == {t \in G \ tried : par[t] \subseteq inc}
    IN IF ready = {} THEN G \ inc
       ELSE LET b == CHOOSE t \in ready : \A u \in ready \ {t} : TrimFirst(t, u, cr)
                fits == Cardinality(Reach(par[b], inc, E) \cup {b}) <= MaxCluster
            IN TrimGreedy(G, par, E, cr, IF fits THEN inc \cup {b} ELSE inc, tried \cup {b})
TrimGroup(G, D, new, g) ==
    LET base == Clusters(G, D)
        cr == [t \in G |-> FR(ChunkOf(t, G, D, g), g)]
        lins == {LinOf(Chunks(K, D, g), D) : K \in base}
        imp == UNION {{<<l[i], l[i + 1]>> : i \in 1..(Len(l) - 1)} : l \in lins}
        E == imp \cup {e \in new : e[1] \in G /\ e[2] \in G}
        par == [t \in G |-> {e[1] : e \in {f \in E : f[2] = t}}]
    IN TrimGreedy(G, par, E, cr, {}, {})
CoreTrim(P, D, new, g) ==
    UNION {TrimGroup(G, Restrict(D, G), new, g) : G \in {K \in Clusters(P, TC(D \cup new)) : Oversized(K, TC(D \cup new))}}

FeeRateOk(f, s) == /\ (Cal = "nominfee" \/ Pays(f, s, minfee))
                   /\ (Cal = "nominrelay" \/ Pays(f, s, RelayRate))
Conf(A, P) == {m \in P : In[m] \cap Spends(A) # {}}
PoolPar(A, P) == {q \in P : \E a \in A : Parent(q, a)}
NewSt(A, X, P, D, g) ==
    LET st == (P \ X) \cup A
    IN [mp |-> st,
        deps |-> TC(Restrict(D, P \ X) \cup {<<q, a>> \in st \X A : Parent(q, a)}),
        g |-> [t \in Txs |-> IF t \in A THEN (IF Cal = "nodelta" THEN 0 ELSE delta[t]) ELSE g[t]]]
DiagOk(A, X, P, D, g, n) ==
    LET ao == UNION {Comp({x}, P, D) : x \in X \cup PoolPar(A, P)}
        an == UNION {Comp({x}, n.mp, n.deps) : x \in A \cup (ao \ X)}
        c == DiagCmp(Diagram(an, n.deps, n.g), Diagram(ao, D, g))
    IN c.ge /\ c.gt
CapOk(A, dc, X, P, D) == IF Cal = "rbfold" THEN Cardinality(X) <= MaxConfl
                         ELSE Cal = "noconfcap" \/ Cardinality({Comp({x}, P, D) : x \in dc}) <= MaxConfl
RbfOk(A, dc, X, P, D, g, n, par) ==
    LET fa == SumC(A) fx == SumM(X, g)
    IN /\ (Cal # "rbfold" \/ ((\A c \in dc : Gt(CR(A), FR({c}, g))) /\ PoolPar(A, P) \subseteq PoolPar(dc, P)))
       /\ (Cal = "norule3" \/ fa >= fx)
       /\ (Cal = "norule4" \/ Pays(fa - fx, SumS(A), IncrRate))
       /\ (par = {} \/ Gt(CR(A), CR(par)))
       /\ (Cal \in {"nodiagram", "rbfold"} \/ DiagOk(A, X, P, D, g, n))

TrucSingle(t, P, D, dc) ==
    LET mpar == PoolPar({t}, P)
    IN IF t \notin Truc THEN [err |-> mpar \cap Truc # {}, sib |-> {}]
       ELSE IF (TrucMax > 0 /\ Size[t] > TrucMax) \/ mpar \ Truc # {} \/ Cardinality(mpar) > 1 THEN [err |-> TRUE, sib |-> {}]
       ELSE IF mpar = {} THEN [err |-> FALSE, sib |-> {}]
       ELSE LET q == CHOOSE q \in mpar : TRUE
                ds == (DescOf({q}, D) \cap P) \ {q}
            IN IF Cardinality(AncOf({q}, D) \cap P) > 1 \/ Size[t] > TrucChildMax THEN [err |-> TRUE, sib |-> {}]
               ELSE IF ds = {} \/ ds \cap dc # {} THEN [err |-> FALSE, sib |-> {}]
               ELSE IF Cardinality(ds) = 1 /\ Cardinality(AncOf(ds, D) \cap P) = 2 THEN [err |-> TRUE, sib |-> ds]
               ELSE [err |-> TRUE, sib |-> {}]
TrucPkgTx(x, A, P, D) ==
    LET mpPar == PoolPar({x}, P)
        pkPar == {q \in A : Parent(q, x)}
        allPar == mpPar \cup pkPar
    IN IF x \in Truc
       THEN \/ (TrucMax > 0 /\ Size[x] > TrucMax)
            \/ Cardinality(mpPar) + Cardinality(pkPar) + 1 > 2
            \/ (mpPar # {} /\ \E q \in mpPar : Cardinality(AncOf({q}, D) \cap P) + Cardinality(pkPar) + 1 > 2)
            \/ (allPar # {} /\
                LET par == CHOOSE q \in allPar : TRUE
                IN \/ Size[x] > TrucChildMax
                   \/ par \notin Truc
                   \/ (\E y \in A \ {x} : Parent(par, y) \/ Parent(x, y))
                   \/ (par \in mpPar /\ Cardinality(DescOf({par}, D) \cap P) > 1))
       ELSE allPar \cap Truc # {}
TrucPkgSeq(p, P, D) == \E x \in Range(p) : TrucPkgTx(x, Range(p), P, D)
DustOf(t) == Out[t] \cap Dust
PreEph(t) == DustOf(t) # {} => (Fee[t] = 0 /\ CFee(t) = 0)
EphSpends(A, P) == \A c \in A : \A q \in P \cup A : (Parent(q, c) /\ DustOf(q) # {}) => DustOf(q) \subseteq In[c]
OldRelay(A) == Cal # "m3old" \/ \A a \in A : a \in Truc \/ Pays(CFee(a), Size[a], RelayRate)
RbfFlags(dc, X, P, D, n) == RemovalFlag(X, D) \cup (IF dc # {} THEN QueryFlag(P, D) \cup QueryFlag(n.mp, n.deps) ELSE {})

-----------------------------------------------------------------------------
Init ==
    /\ chain = <<0>> /\ mp = {} /\ deps = {} /\ delta = [t \in Txs |-> 0] /\ gfee = [t \in Txs |-> 0]
    /\ dq = <<>> /\ rp = "idle" /\ rTarget = 0 /\ rInv = FALSE /\ rAdd = TRUE /\ vUpd = <<>>
    /\ nOps = 0 /\ nReorg = 0 /\ nPrio = 0 /\ flags = {} /\ minfee = Zero /\ fblk = FALSE

AdmitIn(A, rem, P, D, C) ==
    LET conf == {m \in P : In[m] \cap Spends(A) # {}}
        st == (P \ rem) \cup A
        sd == TC(Restrict(D, P \ rem) \cup {<<q, a>> \in st \X A : Parent(q, a)})
    IN /\ A \cap P = {} /\ A \cap ChainTxs(C) = {}
       /\ \A a \in A : In[a] \subseteq UTXO(C) \cup Creates((P \ rem) \cup (A \ {a}))
       /\ \A a, b \in A : a # b => In[a] \cap In[b] = {}
       /\ \A a \in A : \A r \in rem : ~Parent(r, a)
       /\ (Cardinality(A) > 1 /\ conf # {}) => \A a \in A : \A m \in P \ rem : ~Parent(m, a)
       /\ (Cal = "pkgconf" /\ Cardinality(A) > 1) => \A a \in A : In[a] \subseteq UTXO(C) \cup Creates(A \ {a})
       /\ (Cal = "noclusterchk" \/ ~Oversized(st, sd))
       /\ (A \cap NonFinal = {} \/ C[Len(C)] \notin NonFinalAt)
AcceptOkIn(A, P, D, C) == AdmitIn(A, DescOf({m \in P : In[m] \cap Spends(A) # {}}, D), P, D, C)
AcceptOk(A) == AcceptOkIn(A, mp, deps, chain)
Accepted(A) ==
    LET conf == {m \in mp : In[m] \cap Spends(A) # {}}
        rem == IF Cal = "norbfrm" THEN {} ELSE DescOf(conf, deps)
        st == (mp \ rem) \cup A
        sd == TC(Restrict(deps, mp \ rem) \cup {<<q, a>> \in st \X A : Parent(q, a)})
    IN [mp |-> st, deps |-> sd, rem |-> rem,
        fl |-> RemovalFlag(rem, deps) \cup (IF conf # {} THEN QueryFlag(mp, deps) \cup QueryFlag(st, sd) ELSE {})]

SibAccepted(t) ==
    LET r == Accepted({t})
        sib == {s \in mp : s # t /\ \E p \in mp : Parent(p, s) /\ Parent(p, t)}
        rem2 == DescOf(sib, deps)
    IN [r EXCEPT !.mp = r.mp \ rem2, !.deps = Restrict(r.deps, r.mp \ rem2),
                 !.fl = r.fl \cup RemovalFlag(rem2, deps)]

SibOf(t, P, D) == IF Cal = "notruc" THEN {} ELSE TrucSingle(t, P, D, Conf({t}, P)).sib
SingleHard(t, P, D, C) ==
    LET tr == TrucSingle(t, P, D, Conf({t}, P))
        dc == Conf({t}, P) \cup SibOf(t, P, D)
    IN /\ AdmitIn({t}, DescOf(dc, D), P, D, C)
       /\ (Cal = "notruc" \/ ~tr.err \/ tr.sib # {})
       /\ (Cal = "noeph" \/ EphSpends({t}, P))
       /\ (dc = {} \/ CapOk({t}, dc, DescOf(dc, D), P, D))
Single(t, P, D, g, C) ==
    LET dc == Conf({t}, P) \cup SibOf(t, P, D)
        X == IF Cal = "norbfrm" THEN {} ELSE DescOf(dc, D)
        n == NewSt({t}, X, P, D, g)
        hard == SingleHard(t, P, D, C) /\ PreEph(t) /\ OldRelay({t})
        soft == /\ FeeRateOk(CFee(t), Size[t])
                /\ (dc = {} \/ RbfOk({t}, dc, DescOf(dc, D), P, D, g, n, {}))
    IN [ok |-> hard /\ soft, recon |-> hard /\ ~soft,
        mp |-> n.mp, deps |-> n.deps, g |-> n.g, fl |-> RbfFlags(dc, X, P, D, n)]
MultiSeq(p, P, D, g, C) ==
    LET A == Range(p)
        pars == Range(SubSeq(p, 1, Len(p) - 1))
        dc == Conf(A, P)
        X == IF Cal = "norbfrm" THEN {} ELSE DescOf(dc, D)
        n == NewSt(A, X, P, D, g)
        ok == /\ AdmitIn(A, DescOf(dc, D), P, D, C)
              /\ (Cal = "notruc" \/ ~TrucPkgSeq(p, P, D))
              /\ (\A x \in A : PreEph(x)) /\ OldRelay(A)
              /\ FeeRateOk(SumC(A), SumS(A))
              /\ (dc = {} \/ (CapOk(A, dc, DescOf(dc, D), P, D) /\ RbfOk(A, dc, DescOf(dc, D), P, D, g, n, pars)))
              /\ (Cal = "noeph" \/ EphSpends(A, P))
    IN [ok |-> ok, mp |-> n.mp, deps |-> n.deps, g |-> n.g, fl |-> RbfFlags(dc, X, P, D, n)]
Same(P, D, g) == [ok |-> FALSE, recon |-> FALSE, mp |-> P, deps |-> D, g |-> g, fl |-> {}]
RECURSIVE PkgIndiv(_, _, _, _, _, _, _)
PkgIndiv(p, i, P, D, g, fl, rem) ==
    IF i > Len(p) THEN [mp |-> P, deps |-> D, g |-> g, fl |-> fl, rem |-> rem, quit |-> FALSE]
    ELSE LET t == p[i]
             s == Single(t, P, D, g, chain)
         IN IF s.ok THEN PkgIndiv(p, i + 1, s.mp, s.deps, s.g, fl \cup s.fl, rem)
            ELSE IF s.recon \/ (\E q \in Range(rem) : Parent(q, t))
                 THEN PkgIndiv(p, i + 1, P, D, g, fl, Append(rem, t))
            ELSE [mp |-> P, deps |-> D, g |-> g, fl |-> fl, rem |-> rem, quit |-> TRUE]
PkgResSeq(p, P, D, g) ==
    LET ind == PkgIndiv(p, 1, P, D, g, {}, <<>>)
    IN IF ~ind.quit /\ Len(ind.rem) >= 2
       THEN LET m == MultiSeq(ind.rem, ind.mp, ind.deps, ind.g, chain)
            IN IF m.ok THEN [m EXCEPT !.fl = ind.fl \cup m.fl]
               ELSE [ok |-> FALSE, recon |-> FALSE, mp |-> ind.mp, deps |-> ind.deps, g |-> ind.g, fl |-> ind.fl]
       ELSE [ok |-> FALSE, recon |-> FALSE, mp |-> ind.mp, deps |-> ind.deps, g |-> ind.g, fl |-> ind.fl]
ReAddOk(t) ==
    LET dc == Conf({t}, mp)
        tr == TrucSingle(t, mp, deps, dc)
        sib == IF Cal = "trucsib" THEN tr.sib ELSE {}
        dc2 == dc \cup sib
        X == DescOf(dc2, deps)
        n == NewSt({t}, X, mp, deps, gfee)
    IN /\ PreEph(t)
       /\ (Cal # "m2old" \/ EphSpends({t}, mp))
       /\ (Cal # "trucsib" \/ ~tr.err \/ sib # {})
       /\ (dc2 = {} \/ (CapOk({t}, dc2, X, mp, deps) /\ RbfOk({t}, dc2, X, mp, deps, gfee, n, {})))

ATMP(A) ==
    /\ ~FeeMode /\ quiet /\ nOps < MaxOps /\ AcceptOk(A)
    /\ LET r == Accepted(A)
       IN \E R \in LimitChoices(r.mp, r.deps) :
            /\ mp' = r.mp \ R
            /\ deps' = Restrict(r.deps, r.mp \ R)
            /\ gfee' = [t \in Txs |-> IF t \in A THEN (IF Cal = "nodelta" THEN 0 ELSE delta[t]) ELSE gfee[t]]
            /\ flags' = flags \cup r.fl \cup QueryFlag(r.mp, r.deps) \cup RemovalFlag(R, r.deps)
    /\ nOps' = nOps + 1
    /\ UNCHANGED <<chain, delta, dq, rp, rTarget, rInv, rAdd, vUpd, nReorg, nPrio, minfee, fblk>>

FApply(r) ==
    \E o \in TrimOuts(r.mp, r.deps, r.g, minfee, fblk) :
        /\ mp' = r.mp \ o.rem
        /\ deps' = Restrict(r.deps, r.mp \ o.rem)
        /\ gfee' = r.g
        /\ minfee' = o.mf /\ fblk' = o.fb
        /\ flags' = flags \cup r.fl \cup QueryFlag(r.mp, r.deps) \cup RemovalFlag(o.rem, r.deps)

FTx(t) ==
    /\ FeeMode /\ quiet /\ nOps < MaxOps
    /\ LET s == Single(t, mp, deps, gfee, chain)
       IN /\ AcceptOk({t}) \/ s.ok
          /\ FApply(IF s.ok THEN s ELSE Same(mp, deps, gfee))
    /\ nOps' = nOps + 1
    /\ UNCHANGED <<chain, delta, dq, rp, rTarget, rInv, rAdd, vUpd, nReorg, nPrio>>

FPkg(p) ==
    /\ FeeMode /\ quiet /\ nOps < MaxOps /\ AcceptOk(Range(p))
    /\ FApply(PkgResSeq(p, mp, deps, gfee))
    /\ nOps' = nOps + 1
    /\ UNCHANGED <<chain, delta, dq, rp, rTarget, rInv, rAdd, vUpd, nReorg, nPrio>>

SeqOf(S) == CHOOSE q \in [1..Cardinality(S) -> S] : \A i, j \in 1..Cardinality(S) : i # j => q[i] # q[j]

RECURSIVE RemConf(_, _, _)
RemConf(st, ins, i) ==
    IF i > Len(ins) THEN st
    ELSE LET c == {m \in st.mp : ins[i] \in In[m]}
             rem == CASE Cal = "noconfrm" -> {} [] Cal = "noconfdesc" -> c [] OTHER -> DescOf(c, st.deps)
         IN RemConf([mp |-> st.mp \ rem, deps |-> IF Cal = "nodeprestrict" THEN st.deps ELSE Restrict(st.deps, st.mp \ rem),
                     delta |-> [x \in Txs |-> IF x \in c THEN 0 ELSE st.delta[x]],
                     fl |-> st.fl \cup RemovalFlag(rem, st.deps) \cup (IF c # {} THEN QueryFlag(st.mp, st.deps) ELSE {})],
                    ins, i + 1)

RECURSIVE RFB(_, _)
RFB(st, s) ==
    IF s = <<>> THEN st
    ELSE LET t == Head(s)
             own == {t} \cap st.mp
             st1 == [mp |-> st.mp \ own, deps |-> Restrict(st.deps, st.mp \ own), delta |-> st.delta,
                     fl |-> st.fl \cup RemovalFlag(own, st.deps)]
             st2 == RemConf(st1, SeqOf(In[t]), 1)
         IN RFB([st2 EXCEPT !.delta = [@ EXCEPT ![t] = 0]], Tail(s))
DQRemove(q, T) == SelectSeq(q, LAMBDA x : x \notin T)

Connect(b) ==
    /\ idle /\ nOps < MaxOps /\ Par[b] = Tip /\ ValidPath(b)
    /\ LET r == IF Cal = "noblkrm" THEN [mp |-> mp, deps |-> deps, delta |-> delta, fl |-> {}]
                ELSE RFB([mp |-> mp, deps |-> deps, delta |-> delta, fl |-> {}], BTx[b])
       IN /\ mp' = r.mp /\ deps' = r.deps /\ delta' = r.delta /\ flags' = flags \cup r.fl
    /\ chain' = Append(chain, b)
    /\ nOps' = nOps + 1
    /\ fblk' = (FeeMode \/ fblk)
    /\ UNCHANGED <<gfee, dq, rp, rTarget, rInv, rAdd, vUpd, nReorg, nPrio, minfee>>

ReorgStart(b) ==
    /\ idle /\ nReorg < MaxReorg /\ b # Tip /\ ~OnPath(Tip, b) /\ ValidPath(b)
    /\ rTarget' = b /\ rp' = "disc"
    /\ rInv' \in (IF OnPath(b, Tip) THEN {TRUE, FALSE} ELSE {FALSE})
    /\ rAdd' \in BOOLEAN
    /\ nReorg' = nReorg + 1
    /\ UNCHANGED <<chain, mp, deps, delta, gfee, dq, vUpd, nOps, nPrio, flags, minfee, fblk>>

RECURSIVE Evict(_, _)
Evict(q, n) == IF n = 0 THEN <<>> ELSE <<Head(q)>> \o Evict(Tail(q), n - 1)
Disc ==
    /\ rp = "disc"
    /\ IF OnPath(Tip, rTarget)
       THEN /\ rp' = "conn"
            /\ UNCHANGED <<chain, mp, deps, dq, flags>>
       ELSE LET blk == BTx[Tip]
                q1 == dq \o [i \in 1..Len(blk) |-> blk[Len(blk) + 1 - i]]
                n == IF Len(q1) > MaxDQ THEN Len(q1) - MaxDQ ELSE 0
                ev == Range(Evict(q1, n))
                rem == IF Cal = "noevictrm" THEN {} ELSE DescOf(NextTx(ev), deps)
            IN /\ chain' = SubSeq(chain, 1, Len(chain) - 1)
               /\ dq' = SubSeq(q1, n + 1, Len(q1))
               /\ mp' = mp \ rem
               /\ deps' = Restrict(deps, mp \ rem)
               /\ flags' = flags \cup RemovalFlag(rem, deps) \cup (IF ev # {} THEN QueryFlag(mp, deps) ELSE {})
               /\ rp' = IF rInv THEN "readd" ELSE "disc"
    /\ UNCHANGED <<delta, gfee, rTarget, rInv, rAdd, vUpd, nOps, nReorg, nPrio, minfee, fblk>>

Conn ==
    /\ rp = "conn"
    /\ IF Tip = rTarget
       THEN /\ rp' = "readd"
            /\ UNCHANGED <<chain, mp, deps, delta, dq, flags, fblk>>
       ELSE LET b == PathTo(rTarget)[Len(chain) + 1]
                r == RFB([mp |-> mp, deps |-> deps, delta |-> delta, fl |-> {}], BTx[b])
            IN /\ chain' = Append(chain, b)
               /\ mp' = r.mp /\ deps' = r.deps /\ delta' = r.delta /\ flags' = flags \cup r.fl
               /\ dq' = DQRemove(dq, Range(BTx[b]))
               /\ rp' = "conn"
               /\ fblk' = (FeeMode \/ fblk)
    /\ UNCHANGED <<gfee, rTarget, rInv, rAdd, vUpd, nOps, nReorg, nPrio, minfee>>

ReAdd ==
    /\ rp = "readd"
    /\ IF dq = <<>>
       THEN /\ rp' = "update"
            /\ UNCHANGED <<mp, deps, gfee, dq, vUpd, flags>>
       ELSE LET t == dq[Len(dq)]
            IN /\ dq' = SubSeq(dq, 1, Len(dq) - 1)
               /\ \E pol \in (IF FeeMode THEN {TRUE} ELSE BOOLEAN) : IF rAdd /\ pol /\ AcceptOk({t}) /\ (~FeeMode \/ ReAddOk(t))
                  THEN LET r == IF Cal = "trucsib" THEN SibAccepted(t) ELSE Accepted({t})
                       IN /\ mp' = r.mp /\ deps' = r.deps /\ flags' = flags \cup r.fl
                          /\ gfee' = [gfee EXCEPT ![t] = IF Cal = "nodelta" THEN 0 ELSE delta[t]]
                          /\ vUpd' = Append(vUpd, t)
                  ELSE LET rem == IF Cal = "nofailrm" THEN {} ELSE DescOf(NextTx({t}), deps)
                       IN /\ mp' = mp \ rem /\ deps' = Restrict(deps, mp \ rem)
                          /\ flags' = flags \cup RemovalFlag(rem, deps) \cup QueryFlag(mp, deps)
                          /\ UNCHANGED <<gfee, vUpd>>
               /\ rp' = IF Cal = "onereadd" THEN "update" ELSE "readd"
    /\ UNCHANGED <<chain, delta, rTarget, rInv, rAdd, nOps, nReorg, nPrio, minfee, fblk>>

Update ==
    /\ rp = "update"
    /\ LET U == {vUpd[i] : i \in 1..Len(vUpd)} \cap mp
           new == IF Cal = "noupdate" THEN {} ELSE {<<p, c>> \in U \X mp : Parent(p, c)}
           cyc == \E e \in new : <<e[2], e[1]>> \in deps
           d1 == TC(deps \cup new)
       IN \E R \in IF Cal = "notrim" THEN {{}}
                  ELSE IF FeeMode THEN {CoreTrim(mp, deps, new, gfee)}
                  ELSE {X \in SUBSET mp : DescOf(X, d1) = X /\ ~Oversized(mp \ X, Restrict(d1, mp \ X))
                                         /\ (~Oversized(mp, d1) => X = {})} :
            /\ mp' = mp \ R
            /\ deps' = Restrict(d1, mp \ R)
            /\ flags' = flags \cup (IF cyc THEN {"DependencyCycle"} ELSE {}) \cup RemovalFlag(R, d1)
    /\ rp' = "rmreorg" /\ vUpd' = <<>>
    /\ UNCHANGED <<chain, delta, gfee, dq, rTarget, rInv, rAdd, nOps, nReorg, nPrio, minfee, fblk>>

RmReorg ==
    /\ rp = "rmreorg"
    /\ LET rem == DescOf(IF Tip \in NonFinalAt THEN NonFinal \cap mp ELSE {}, deps)
       IN /\ mp' = mp \ rem /\ deps' = Restrict(deps, mp \ rem)
          /\ flags' = flags \cup RemovalFlag(rem, deps) \cup QueryFlag(mp, deps)
    /\ rp' = "limit"
    /\ UNCHANGED <<chain, delta, gfee, dq, rTarget, rInv, rAdd, vUpd, nOps, nReorg, nPrio, minfee, fblk>>

Limit ==
    /\ rp = "limit"
    /\ IF FeeMode
       THEN \E o \in TrimOuts(mp, deps, gfee, minfee, fblk) :
              /\ mp' = mp \ o.rem /\ deps' = Restrict(deps, mp \ o.rem)
              /\ minfee' = o.mf /\ fblk' = o.fb
              /\ flags' = flags \cup QueryFlag(mp, deps) \cup RemovalFlag(o.rem, deps)
       ELSE /\ \E R \in LimitChoices(mp, deps) :
                 /\ mp' = mp \ R /\ deps' = Restrict(deps, mp \ R)
                 /\ flags' = flags \cup QueryFlag(mp, deps) \cup RemovalFlag(R, deps)
            /\ UNCHANGED <<minfee, fblk>>
    /\ IF rInv /\ Tip # rTarget
       THEN /\ rp' = "gap" /\ UNCHANGED <<rTarget, rInv, rAdd>>
       ELSE /\ rp' = "idle" /\ rTarget' = 0 /\ rInv' = FALSE /\ rAdd' = TRUE
    /\ UNCHANGED <<chain, delta, gfee, dq, vUpd, nOps, nReorg, nPrio>>

Resume ==
    /\ rp = "gap"
    /\ rp' = "disc" /\ rAdd' \in BOOLEAN
    /\ UNCHANGED <<chain, mp, deps, delta, gfee, dq, rTarget, rInv, vUpd, nOps, nReorg, nPrio, flags, minfee, fblk>>

Prioritise(t, d) ==
    /\ quiet /\ nPrio < MaxPrio
    /\ delta' = [delta EXCEPT ![t] = @ + d]
    /\ gfee' = IF t \in mp THEN [gfee EXCEPT ![t] = @ + d] ELSE gfee
    /\ nPrio' = nPrio + 1
    /\ UNCHANGED <<chain, mp, deps, dq, rp, rTarget, rInv, rAdd, vUpd, nOps, nReorg, flags, minfee, fblk>>

DecayFee ==
    /\ FeeMode /\ Decay /\ quiet /\ (fblk \/ Cal = "nodecayfblk") /\ minfee[1] # 0
    /\ minfee' = Zero
    /\ UNCHANGED <<chain, mp, deps, delta, gfee, dq, rp, rTarget, rInv, rAdd, vUpd, nOps, nReorg, nPrio, flags, fblk>>

Expire(S) ==
    /\ ExpiryOn /\ quiet /\ nOps < MaxOps /\ S \subseteq mp /\ S # {}
    /\ LET rem == IF Cal = "expiry_nodesc" THEN S ELSE DescOf(S, deps)
       IN /\ mp' = mp \ rem
          /\ deps' = Restrict(deps, mp \ rem)
          /\ flags' = flags \cup RemovalFlag(rem, deps)
    /\ nOps' = nOps + 1
    /\ UNCHANGED <<chain, delta, gfee, dq, rp, rTarget, rInv, rAdd, vUpd, nReorg, nPrio, minfee, fblk>>

PkgBug(p) ==
    /\ Cal = "pkgbug" /\ quiet /\ nOps < MaxOps /\ AcceptOk(Range(p))
    /\ LET r == Accepted(Range(p))
       IN /\ mp' = r.mp \ {p[1]}
          /\ deps' = Restrict(r.deps, r.mp \ {p[1]})
    /\ nOps' = nOps + 1
    /\ UNCHANGED <<chain, delta, gfee, dq, rp, rTarget, rInv, rAdd, vUpd, nReorg, nPrio, flags, minfee, fblk>>

Next ==
    \/ \E t \in Txs : ATMP({t}) \/ FTx(t)
    \/ \E p \in Packages : ATMP(Range(p)) \/ FPkg(p)
    \/ \E p \in Packages : PkgBug(p)
    \/ \E b \in Blocks : Connect(b) \/ ReorgStart(b)
    \/ Disc \/ Conn \/ ReAdd \/ Update \/ RmReorg \/ Limit \/ Resume
    \/ \E t \in Txs, d \in {-1, 1} : Prioritise(t, d)
    \/ DecayFee
    \/ \E S \in (SUBSET mp) \ {{}} : Expire(S)
Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
FeeCap == SumOf(Txs, Fee) + MaxPrio
SizeCap == SumS(Txs)
TypeOK ==
    /\ chain \in Seq(Blocks)
    /\ mp \subseteq Txs
    /\ deps \subseteq Txs \X Txs
    /\ delta \in [Txs -> -MaxPrio..MaxPrio]
    /\ gfee \in [Txs -> -MaxPrio..MaxPrio]
    /\ dq \in Seq(Txs)
    /\ rp \in {"idle", "disc", "conn", "readd", "update", "rmreorg", "limit", "gap"}
    /\ rTarget \in Blocks
    /\ rInv \in BOOLEAN
    /\ rAdd \in BOOLEAN
    /\ vUpd \in Seq(Txs)
    /\ nOps \in 0..MaxOps
    /\ nReorg \in 0..MaxReorg
    /\ nPrio \in 0..MaxPrio
    /\ flags \subseteq {"PartialRemoval", "QueryOversized", "DependencyCycle"}
    /\ minfee \in (-(MaxPrio * RateDen)..(FeeCap * RateDen + Incr * SizeCap)) \X (1..(SizeCap * RateDen))
    /\ fblk \in BOOLEAN
    /\ Len(chain) <= Cardinality(Blocks) /\ Len(dq) <= MaxDQ /\ Len(vUpd) <= MaxDQ
NoOrphans == quiet => \A t \in mp : In[t] \subseteq UTXO(chain) \cup Creates(mp \ {t})
NoConflicts == quiet => \A t, u \in mp : t # u => In[t] \cap In[u] = {}
NotConfirmed == quiet => mp \cap ChainTxs(chain) = {}
DepsComplete == quiet => \A p, c \in mp : Parent(p, c) => <<p, c>> \in deps
DepsSound == quiet => deps \subseteq TC({<<p, c>> \in mp \X mp : Parent(p, c)})
NotOversized == quiet => ~Oversized(mp, deps)
DQEmpty == quiet => dq = <<>>
FeesMatch == quiet => \A t \in mp : gfee[t] = delta[t]
NoFlags == flags = {}
RefPkgOk(A) == /\ A \cap mp = {} /\ A \cap ChainTxs(chain) = {}
               /\ \A a \in A : In[a] \subseteq UTXO(chain) \cup Creates(mp \cup (A \ {a}))
               /\ \A a, b \in A : a # b => In[a] \cap In[b] = {}
               /\ \A m \in mp : In[m] \cap Spends(A) = {}
               /\ ~Oversized(mp \cup A, TC(deps \cup {<<q, a>> \in (mp \cup A) \X A : Parent(q, a)}))
               /\ (A \cap NonFinal = {} \/ Tip \notin NonFinalAt)
PkgAccept == \A p \in Packages : (quiet /\ RefPkgOk(Range(p))) => AcceptOk(Range(p))
RmReorgInputs == rp = "rmreorg" => \A t \in mp : In[t] \subseteq UTXO(chain) \cup Creates(mp \ {t})

WFullCluster == ~(quiet /\ \E x \in mp : Cardinality(Comp({x}, mp, deps)) = MaxCluster)
ATMPStep == quiet /\ chain' = chain /\ nOps' = nOps + 1
Replaces == \E a \in mp' \ mp, m \in mp \ mp' : In[a] \cap In[m] # {}
ReAddT == dq[Len(dq)]
WRbf == [][~(ATMPStep /\ Replaces)]_vars
WPkgRbf == [][~(ATMPStep /\ Replaces /\ Cardinality(mp' \ mp) = 2)]_vars
WLimitATMP == [][~(ATMPStep /\ ~Replaces /\ mp \ mp' # {})]_vars
WConnConflict == [][~(Len(chain') > Len(chain) /\ \E m \in mp \ mp' : m \notin ChainTxs(chain'))]_vars
WEvict == [][~(rp = "disc" /\ Len(chain') < Len(chain) /\ mp' # mp)]_vars
WReAddChild == [][~(rp = "readd" /\ dq # <<>> /\ ReAddT \in mp' \ mp /\ NextTx({ReAddT}) # {})]_vars
WReAddRbf == [][~(rp = "readd" /\ dq # <<>> /\ ReAddT \in mp' \ mp /\ mp \ mp' # {})]_vars
WReAddFail == [][~(rp = "readd" /\ dq # <<>> /\ ReAddT \notin mp' /\ mp' # mp)]_vars
WReAddPrio == [][~(rp = "readd" /\ dq # <<>> /\ ReAddT \in mp' \ mp /\ gfee'[ReAddT] # 0)]_vars
WUpdate == [][~(rp = "update" /\ deps' \ deps # {})]_vars
WTrim == [][~(rp = "update" /\ mp' # mp)]_vars
WRmReorg == [][~(rp = "rmreorg" /\ mp' # mp)]_vars
WRmReorgKeep == [][~(rp = "rmreorg" /\ NonFinal \cap mp' # {})]_vars
WLimitReorg == [][~(rp = "limit" /\ mp' # mp)]_vars
WGap == [][~(rp = "gap" /\ nOps' = nOps + 1 /\ mp' # mp)]_vars
W32838 == [][~(rp = "rmreorg" /\ ~rInv /\ mp' # mp /\ Tip \in NonFinalAt /\ \E b \in Blocks : Par[b] = Tip /\ ValidPath(b) /\ b \notin NonFinalAt)]_vars
WInvReAdd == [][~(rInv /\ rp = "readd" /\ dq # <<>> /\ ReAddT \in mp')]_vars
FeeStep == quiet /\ chain' = chain /\ nOps' = nOps + 1 /\ (mp' \ mp # {} \/ mp' = mp)
TrucOK == quiet => /\ \A t \in mp \cap Truc : /\ Cardinality(AncOf({t}, deps) \cap mp) <= 2
                                               /\ Cardinality(DescOf({t}, deps) \cap mp) <= 2
                                               /\ PoolPar({t}, mp) \subseteq Truc
                                               /\ (TrucMax = 0 \/ Size[t] <= TrucMax)
                                               /\ (PoolPar({t}, mp) # {} => Size[t] <= TrucChildMax)
                   /\ \A t \in mp \ Truc : PoolPar({t}, mp) \cap Truc = {}
DustOK == quiet => \A t \in mp : DustOf(t) # {} => \E c \in mp : Parent(t, c) /\ DustOf(t) \subseteq In[c]
MinRelayMet == quiet => \A X \in ChunkSet(mp, deps, gfee) : Pays(SumM(X, gfee), SumS(X), RelayRate)
MinFeeMet == quiet => \A X \in ChunkSet(mp, deps, gfee) : Ge(FR(X, gfee), Minus(minfee, IncrRate))
TrimOrder == [][Gt(minfee', minfee) => \A X \in ChunkSet(mp', deps', gfee') : Ge(Plus(FR(X, gfee'), IncrRate), minfee')]_vars
MinFeeRises == [][(FeeStep /\ Conf(mp' \ mp, mp) = {}) => \A x \in mp \ mp' : Ge(minfee', Plus(FR(ChunkOf(x, mp, deps, gfee), gfee), IncrRate))]_vars
RbfNoWorse == [][(FeeStep /\ mp \ mp' # {}) => DiagCmp(Diagram(mp', deps', gfee'), Diagram(mp, deps, gfee)).ge]_vars
RelayPaid == [][FeeStep => Pays(SumM(mp', gfee') - SumM(mp, gfee), SumS(mp' \ mp), IncrRate)]_vars
ConflictCap == [][FeeStep => Cardinality({Comp({x}, mp, deps) : x \in mp \ mp'}) <= MaxConfl]_vars
PkgFeeOk(p) == LET A == Range(p)
               IN /\ quiet /\ RefPkgOk(A) /\ ~TrucPkgSeq(p, mp, deps) /\ (\A x \in A : PreEph(x)) /\ EphSpends(A, mp)
                  /\ Ge(CR({p[Len(p)]}), CR(A)) /\ Pays(SumC(A), SumS(A), minfee) /\ Pays(SumC(A), SumS(A), RelayRate)
                  /\ ~Over(mp \cup A)
PkgFeeAccept == \A p \in Packages : PkgFeeOk(p) => Range(p) \subseteq PkgResSeq(p, mp, deps, gfee).mp
ReAddFree == (rp = "readd" /\ dq # <<>> /\ rAdd /\ AcceptOk({ReAddT}) /\ Conf({ReAddT}, mp) = {} /\ PreEph(ReAddT)) => ReAddOk(ReAddT)
HonestBetter(h, big) ==
    LET dc == Conf({h}, mp)
        K == UNION {Comp({x}, mp, deps) : x \in DescOf(dc, deps) \cup PoolPar({h}, mp)}
    IN /\ dc # {} /\ Pays(CFee(h), Size[h], minfee) /\ Pays(CFee(h), Size[h], RelayRate)
       /\ \A X \in ChunkSet(K, deps, gfee) : Gt(CR({h}), Plus(FR(X, gfee), IncrRate))
       /\ (big => Size[h] >= SumS(K))
PinFreeFor(H, big) == \A h \in H : (quiet /\ h \notin mp /\ AcceptOk({h}) /\ HonestBetter(h, big)) => Single(h, mp, deps, gfee, chain).ok
WTrimNew == [][~(FeeStep /\ mp' = mp /\ Gt(minfee', minfee))]_vars
ReorgFinalOK == quiet => (Tip \in NonFinalAt => mp \cap NonFinal = {})
MempoolBoundOK == quiet => ~Over(mp)
NoDepCycle == quiet => ~\E x \in mp : <<x, x>> \in deps
ReorgValidKept ==
    (rp = "readd" /\ dq # <<>> /\ rAdd /\ FeeMode) =>
        LET t == ReAddT
            valid_utxo == In[t] \subseteq UTXO(chain) \cup Creates(mp)
            no_conf == Conf({t}, mp) = {} /\ t \notin ChainTxs(chain)
            is_final == t \notin NonFinal \/ Tip \notin NonFinalAt
            no_eph == DustOf(t) = {} /\ EphSpends({t}, mp)
            no_truc == ~TrucSingle(t, mp, deps, {}).err
            fits_cl == ~Oversized(mp \cup {t}, TC(deps \cup {<<q, t>> : q \in PoolPar({t}, mp)}))
        IN (t \notin mp /\ valid_utxo /\ no_conf /\ is_final /\ no_eph /\ no_truc /\ fits_cl) => ReAddOk(t)

MaxMempoolTx == Cardinality(mp)
MaxMempoolSize == SumS(mp)
MaxClusterTx == MaxOr0({Cardinality(Comp({t}, mp, deps)) : t \in mp})
MaxClusterCount == Cardinality(Clusters(mp, deps))
MaxRbfConflictClusters ==
    MaxOr0({Cardinality({Comp({x}, mp, deps) : x \in Conf({t}, mp) \cup SibOf(t, mp, deps)}) :
            t \in {u \in Txs :
                /\ u \notin mp
                /\ u \notin ChainTxs(chain)
                /\ Conf({u}, mp) \cup SibOf(u, mp, deps) # {}
                /\ In[u] \subseteq UTXO(chain) \cup Creates(mp)
                /\ CapOk({u}, Conf({u}, mp) \cup SibOf(u, mp, deps),
                         DescOf(Conf({u}, mp) \cup SibOf(u, mp, deps), deps), mp, deps)}})
MaxReorgOversizedTxs ==
    IF rp = "update"
    THEN LET U == {vUpd[i] : i \in 1..Len(vUpd)} \cap mp
             d1 == TC(deps \cup {<<p, c>> \in U \X mp : Parent(p, c)})
         IN MaxOr0({IF Cardinality(K) > MaxCluster THEN Cardinality(K) - MaxCluster ELSE 0 : K \in Clusters(mp, d1)})
    ELSE 0
=============================================================================
