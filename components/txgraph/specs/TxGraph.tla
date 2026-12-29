---- MODULE TxGraph ----
EXTENDS Integers, Sequences, FiniteSets, FeeFrac

CONSTANTS
  Mode,
  MaxTx,
  MaxClusterCount,
  MaxClusterSize,
  MaxSteps,
  FixSkipUninit,
  TrackLink,
  Mut

VARIABLES
  nextTx,
  refAlive,
  txFee,
  stgFee,
  txSize,
  main,
  haveStaging,
  stg,
  stgPulled,
  stgSnap,
  stgSnapTouched,
  bbActive,
  bbChunks,
  bbIdx,
  bbExcluded,
  bbSkipped,
  bbIncluded,
  bbKnownEnd,
  bbLastFee,
  bbLastSize,
  bbHasLast,
  bbSkipLeak,
  lastOp,
  lastTrimmed,
  trimViol,
  lastDoWorkRet,
  lastQuery,
  didCommit,
  didAbort,
  didDoWorkFalse,
  abortOk,
  commitOk,
  steps

vars == <<nextTx, refAlive, txFee, stgFee, txSize, main, haveStaging, stg, stgPulled,
          stgSnap, stgSnapTouched, bbActive, bbChunks, bbIdx, bbExcluded, bbSkipped, bbIncluded,
          bbKnownEnd, bbLastFee, bbLastSize, bbHasLast, bbSkipLeak,
          lastOp, lastTrimmed, trimViol, lastDoWorkRet, lastQuery,
          didCommit, didAbort, didDoWorkFalse, abortOk, commitOk, steps>>

TX == 1..MaxTx

EmptyAnc == [t \in TX |-> {}]
EmptyFee == [t \in TX |-> 0]
EmptyCfr == [t \in TX |-> [fee |-> 0, sz |-> 0]]

EmptyLevel == [
  txs |-> {},
  anc |-> EmptyAnc,
  toRemove |-> {},
  depsToAdd |-> {},
  oversized |-> "false",
  nonOpt |-> {}
]

EmptyQuery == [
  valid |-> FALSE,
  mainCount |-> 0,
  topCount |-> 0,
  mainOver |-> FALSE,
  topOver |-> FALSE,
  distinctMain |-> 0,
  distinctTop |-> 0,
  memZero |-> TRUE,
  diagValid |-> FALSE,
  diagCmp |-> "eq",
  mainDiag |-> <<>>,
  stgDiag |-> <<>>,
  worstTxs |-> <<>>,
  worstFee |-> 0,
  worstSize |-> 0,
  mainDesc |-> [t \in 1..MaxTx |-> {}],
  topDesc |-> [t \in 1..MaxTx |-> {}],
  mainAncU |-> [k \in 0..MaxTx |-> {}],
  mainDescU |-> [k \in 0..MaxTx |-> {}],
  topAncU |-> [k \in 0..MaxTx |-> {}],
  topDescU |-> [k \in 0..MaxTx |-> {}],
  mainLin |-> [t \in 1..MaxTx |-> <<>>],
  topLin |-> [t \in 1..MaxTx |-> <<>>],
  mainChunk |-> [t \in 1..MaxTx |-> [fee |-> 0, sz |-> 0]]
]

RECURSIVE SumByIdx(_, _, _)
SumByIdx(U, arr, i) ==
  IF i > MaxTx THEN 0
  ELSE (IF i \in U THEN arr[i] ELSE 0) + SumByIdx(U, arr, i + 1)

SumFee(U, fee) == SumByIdx(U, fee, 1)
SumSize(U, sz) == SumByIdx(U, sz, 1)

RECURSIVE MaxInSetRec(_, _, _)
MaxInSetRec(U, i, cur) ==
  IF i > MaxTx THEN cur
  ELSE MaxInSetRec(U, i + 1, IF i \in U THEN i ELSE cur)

MaxInSet(U) == MaxInSetRec(U, 1, 0)

RECURSIVE MinInSetRec(_, _, _)
MinInSetRec(U, i, cur) ==
  IF i > MaxTx THEN cur
  ELSE MinInSetRec(U, i + 1, IF i \in U /\ cur = 0 THEN i ELSE cur)

MinInSet(U) == MinInSetRec(U, 1, 0)

RECURSIVE RevSeqRec(_, _, _)
RevSeqRec(s, i, acc) ==
  IF i < 1 THEN acc
  ELSE RevSeqRec(s, i - 1, Append(acc, s[i]))

RevSeq(s) == RevSeqRec(s, Len(s), <<>>)

SeqToSet(s) == {s[i] : i \in 1..Len(s)}

DirectAnc(S, a0, deps, t) ==
  IF t \in S THEN a0[t] \cup {e[1] : e \in {d \in deps : d[2] = t /\ d[1] \in S}} ELSE {}

ReachStep(S, a0, deps, U) ==
  U \cup UNION {DirectAnc(S, a0, deps, u) : u \in U}

TransCloseFor(S, a0, deps, t) ==
  LET r0 == DirectAnc(S, a0, deps, t)
      r1 == ReachStep(S, a0, deps, r0)
      r2 == ReachStep(S, a0, deps, r1)
      r3 == ReachStep(S, a0, deps, r2)
      r4 == ReachStep(S, a0, deps, r3)
  IN ReachStep(S, a0, deps, r4)

RECURSIVE TransCloseRec(_, _, _, _, _)
TransCloseRec(S, a0, deps, i, acc) ==
  IF i > MaxTx THEN acc
  ELSE TransCloseRec(S, a0, deps, i + 1,
         IF i \in S THEN [acc EXCEPT ![i] = TransCloseFor(S, a0, deps, i)] ELSE acc)

TransClose(S, a0, deps) == TransCloseRec(S, a0, deps, 1, EmptyAnc)

RECURSIVE RemAncRec(_, _, _, _, _)
RemAncRec(anc, ntxs, rem, i, acc) ==
  IF i > MaxTx THEN acc
  ELSE RemAncRec(anc, ntxs, rem, i + 1,
         IF i \in ntxs THEN [acc EXCEPT ![i] = anc[i] \ rem] ELSE acc)

RemAnc(anc, ntxs, rem) == RemAncRec(anc, ntxs, rem, 1, EmptyAnc)

DescOf(S, a, t) == {u \in S : t \in a[u]}

UndirStep(a, S, U) ==
  U \cup UNION {a[u] \cup DescOf(S, a, u) : u \in U}

CompOf(S, a, t) ==
  IF t \notin S THEN {}
  ELSE LET u1 == UndirStep(a, S, {t})
           u2 == UndirStep(a, S, u1)
           u3 == UndirStep(a, S, u2)
           u4 == UndirStep(a, S, u3)
       IN UndirStep(a, S, u4)

Components(S, a) == {CompOf(S, a, t) : t \in S}

IsAcyclic(S, a) ==
  \A t \in S : \A u \in S : (u \in a[t] /\ t \in a[u]) => u = t

CompOversized(comp, sz) ==
  IF Mut = "oversized_ignore_size" THEN Cardinality(comp) > MaxClusterCount
  ELSE IF Mut = "oversized_ignore_count" THEN SumSize(comp, sz) > MaxClusterSize
  ELSE Cardinality(comp) > MaxClusterCount \/ SumSize(comp, sz) > MaxClusterSize

RawCompOversized(comp, sz) ==
  Cardinality(comp) > MaxClusterCount \/ SumSize(comp, sz) > MaxClusterSize

ApplyRem(L) ==
  LET rem == L.toRemove
      ntxs == L.txs \ rem
      nanc == RemAnc(L.anc, ntxs, rem)
      touched == {t \in ntxs : \E r \in rem : r \in CompOf(L.txs, L.anc, t)}
      multiTouched == {t \in touched : Cardinality(CompOf(ntxs, nanc, t)) >= 2}
      keptNonOpt == (L.nonOpt \cap ntxs) \ {t \in ntxs : Cardinality(CompOf(ntxs, nanc, t)) <= 1}
  IN [L EXCEPT
        !.txs = ntxs,
        !.anc = nanc,
        !.toRemove = {},
        !.nonOpt = keptNonOpt \cup multiTouched]

EffectiveGraph(L) ==
  IF Mut = "reorder_deps_before_rem" THEN
    LET full0 == TransClose(L.txs, L.anc, L.depsToAdd)
        ntxs == L.txs \ L.toRemove
        nanc == RemAnc(full0, ntxs, L.toRemove)
    IN [txs |-> ntxs, anc |-> nanc]
  ELSE
    LET l0 == ApplyRem(L)
        vdeps == {d \in l0.depsToAdd : d[1] \in l0.txs /\ d[2] \in l0.txs}
        fullAnc == TransClose(l0.txs, l0.anc, vdeps)
    IN [txs |-> l0.txs, anc |-> fullAnc]

EffIsOversized(L, sz) ==
  LET eg == EffectiveGraph(L)
  IN \E comp \in Components(eg.txs, eg.anc) : CompOversized(comp, sz)

TrueIsOversized(L, sz) ==
  LET eg == EffectiveGraph(L)
  IN \E comp \in Components(eg.txs, eg.anc) : RawCompOversized(comp, sz)

HasSingleOver(L, sz) ==
  \E t \in L.txs : sz[t] > MaxClusterSize

ApplyDeps(L, sz) ==
  IF L.oversized = "true" THEN L
  ELSE
    LET l0 == ApplyRem(L)
        eg == EffectiveGraph(L)
        over == \E comp \in Components(eg.txs, eg.anc) : CompOversized(comp, sz)
        vdeps == {d \in l0.depsToAdd : d[1] \in l0.txs /\ d[2] \in l0.txs}
        depTxs == {d[1] : d \in vdeps} \cup {d[2] : d \in vdeps}
        mergedTxs == {t \in eg.txs : \E u \in depTxs : u \in CompOf(eg.txs, eg.anc, t)}
    IN IF over THEN
         [l0 EXCEPT !.depsToAdd = vdeps, !.oversized = "true"]
       ELSE
         [l0 EXCEPT
            !.txs = eg.txs,
            !.anc = eg.anc,
            !.depsToAdd = {},
            !.oversized = "false",
            !.nonOpt = l0.nonOpt \cup {t \in mergedTxs : Cardinality(CompOf(eg.txs, eg.anc, t)) >= 2}]

ApplyStgRem(m, s, pulled) ==
  LET m0 == ApplyRem(m)
      remActive == s.toRemove \cap (s.txs \ pulled) \cap m0.txs
      remPulled == {t \in m0.txs : \E r \in remActive : r \in CompOf(m0.txs, m0.anc, t)}
      pulled1 == (pulled \cup remPulled) \ s.toRemove
      m1 == [m0 EXCEPT !.nonOpt = m0.nonOpt \ remPulled]
      sRaw == ApplyRem(s)
      s1 == [sRaw EXCEPT !.nonOpt = sRaw.nonOpt \cap pulled1]
  IN [main |-> m1, stg |-> s1, pulled |-> pulled1]

ApplyStgDeps(m, s, pulled, sz) ==
  IF s.oversized = "true" THEN [main |-> m, stg |-> s, pulled |-> pulled]
  ELSE
    LET r == ApplyStgRem(m, s, pulled)
        s0 == r.stg
        eg == EffectiveGraph(s0)
        over == \E comp \in Components(eg.txs, eg.anc) : CompOversized(comp, sz)
        vdeps == {d \in s0.depsToAdd : d[1] \in s0.txs /\ d[2] \in s0.txs}
        depTxs == {d[1] : d \in vdeps} \cup {d[2] : d \in vdeps}
        depInh == depTxs \ r.pulled
        depPulled == {t \in r.main.txs : \E u \in depInh : u \in CompOf(r.main.txs, r.main.anc, t)}
        mergedTxs == {t \in eg.txs : \E u \in depTxs : u \in CompOf(eg.txs, eg.anc, t)}
    IN IF over THEN
         [main |-> r.main,
          stg |-> [s0 EXCEPT !.depsToAdd = vdeps, !.oversized = "true"],
          pulled |-> r.pulled]
       ELSE
         [main |-> [r.main EXCEPT !.nonOpt = r.main.nonOpt \ depPulled],
          stg |-> [s0 EXCEPT
                     !.txs = eg.txs,
                     !.anc = eg.anc,
                     !.depsToAdd = {},
                     !.oversized = "false",
                     !.nonOpt = s0.nonOpt \cup {t \in mergedTxs : Cardinality(CompOf(eg.txs, eg.anc, t)) >= 2}],
          pulled |-> r.pulled \cup depPulled]

EvalOversized(L, sz) ==
  IF L.oversized = "true" THEN [val |-> TRUE, level |-> L]
  ELSE IF L.oversized = "false" THEN [val |-> FALSE, level |-> L]
  ELSE
    LET l0 == IF Mut = "reorder_deps_before_rem" THEN L ELSE ApplyRem(L)
        over == EffIsOversized(L, sz)
    IN [val |-> over, level |-> [l0 EXCEPT !.oversized = IF over THEN "true" ELSE "false"]]

ChunkBetter(U1, U2, fee, sz) ==
  LET f1 == SumFee(U1, fee)
      s1 == SumSize(U1, sz)
      f2 == SumFee(U2, fee)
      s2 == SumSize(U2, sz)
  IN \/ FRGt(f1, s1, f2, s2)
     \/ (FREq(f1, s1, f2, s2) /\ s1 < s2)
     \/ (FREq(f1, s1, f2, s2) /\ s1 = s2 /\ MaxInSet(U1) < MaxInSet(U2))

TxBetter(a, b, fee, sz) ==
  \/ FRGt(fee[a], sz[a], fee[b], sz[b])
  \/ (FREq(fee[a], sz[a], fee[b], sz[b]) /\ sz[a] < sz[b])
  \/ (FREq(fee[a], sz[a], fee[b], sz[b]) /\ sz[a] = sz[b] /\ a < b)

RECURSIVE OrderChunkTxs(_, _, _, _, _)
OrderChunkTxs(rem, anc, fee, sz, acc) ==
  IF rem = {} THEN acc
  ELSE
    LET ready == {t \in rem : (anc[t] \cap rem) = {t}}
        best == CHOOSE t \in ready : \A u \in ready \ {t} : TxBetter(t, u, fee, sz)
    IN OrderChunkTxs(rem \ {best}, anc, fee, sz, Append(acc, best))

RECURSIVE OptChunksLin(_, _, _, _, _)
OptChunksLin(rem, anc, fee, sz, acc) ==
  IF rem = {} THEN acc
  ELSE
    LET closed == {U \in SUBSET rem : U # {} /\ \A t \in U : (anc[t] \cap rem) \subseteq U}
        best == CHOOSE U \in closed : \A V \in closed \ {U} : ChunkBetter(U, V, fee, sz)
        ordered == OrderChunkTxs(best, anc, fee, sz, <<>>)
    IN OptChunksLin(rem \ best, anc, fee, sz, acc \o ordered)

RECURSIVE InsertPostGroup(_, _)
InsertPostGroup(groups, cur) ==
  IF Len(groups) = 0 THEN <<cur>>
  ELSE
    LET prev == groups[Len(groups)]
        init == SubSeq(groups, 1, Len(groups) - 1)
    IN IF FRGt(cur.fee, cur.sz, prev.fee, prev.sz) THEN
         IF (cur.deps \cap prev.set) # {} THEN
           LET merged == [
                 txs |-> prev.txs \o cur.txs,
                 set |-> prev.set \cup cur.set,
                 deps |-> prev.deps \cup cur.deps,
                 fee |-> prev.fee + cur.fee,
                 sz |-> prev.sz + cur.sz
               ]
           IN InsertPostGroup(init, merged)
         ELSE
           Append(InsertPostGroup(init, cur), prev)
       ELSE
         Append(groups, cur)

RECURSIVE FlattenGroups(_, _, _)
FlattenGroups(groups, i, acc) ==
  IF i > Len(groups) THEN acc
  ELSE FlattenGroups(groups, i + 1, acc \o groups[i].txs)

RECURSIVE PostPassRec(_, _, _, _, _, _)
PostPassRec(lin, i, groups, depMap, feeMap, sz) ==
  IF i > Len(lin) THEN FlattenGroups(groups, 1, <<>>)
  ELSE
    LET x == lin[i]
        cur == [txs |-> <<x>>, set |-> {x}, deps |-> depMap[x], fee |-> feeMap[x], sz |-> sz[x]]
    IN PostPassRec(lin, i + 1, InsertPostGroup(groups, cur), depMap, feeMap, sz)

RECURSIVE DescMapRec(_, _, _, _)
DescMapRec(S, anc, i, acc) ==
  IF i > MaxTx THEN acc
  ELSE DescMapRec(S, anc, i + 1,
         IF i \in S THEN [acc EXCEPT ![i] = DescOf(S, anc, i)] ELSE acc)

RECURSIVE NegFeeRec(_, _, _)
NegFeeRec(fee, i, acc) ==
  IF i > MaxTx THEN acc
  ELSE NegFeeRec(fee, i + 1, [acc EXCEPT ![i] = -fee[i]])

PostLinearize(S, anc, fee, sz, lin) ==
  IF Len(lin) <= 1 THEN lin
  ELSE
    LET desc == DescMapRec(S, anc, 1, EmptyAnc)
        negFee == NegFeeRec(fee, 1, EmptyFee)
        lin0 == RevSeq(PostPassRec(RevSeq(lin), 1, <<>>, desc, negFee, sz))
    IN PostPassRec(lin0, 1, <<>>, anc, fee, sz)

OptClusterLin(C, anc, fee, sz) ==
  IF Cardinality(C) <= 1 THEN
    IF C = {} THEN <<>> ELSE <<MinInSet(C)>>
  ELSE
    LET lin0 == OptChunksLin(C, anc, fee, sz, <<>>)
    IN PostLinearize(C, anc, fee, sz, lin0)

RECURSIVE MergeChunkStack(_, _)
MergeChunkStack(stk, cur) ==
  IF Len(stk) = 0 THEN <<cur>>
  ELSE
    LET top == stk[Len(stk)]
        init == SubSeq(stk, 1, Len(stk) - 1)
    IN IF FRGt(cur.fee, cur.sz, top.fee, top.sz) THEN
         MergeChunkStack(init, [
           txs |-> top.txs \o cur.txs,
           set |-> top.set \cup cur.set,
           fee |-> top.fee + cur.fee,
           sz |-> top.sz + cur.sz
         ])
       ELSE
         Append(stk, cur)

RECURSIVE ChunkLinRec(_, _, _, _, _)
ChunkLinRec(lin, i, fee, sz, stk) ==
  IF i > Len(lin) THEN stk
  ELSE
    LET x == lin[i]
        cur == [txs |-> <<x>>, set |-> {x}, fee |-> fee[x], sz |-> sz[x]]
    IN ChunkLinRec(lin, i + 1, fee, sz, MergeChunkStack(stk, cur))

RECURSIVE AnnotateChunks(_, _, _, _, _, _)
AnnotateChunks(chks, i, cid, eqFee, eqSz, acc) ==
  IF i > Len(chks) THEN acc
  ELSE
    LET c == chks[i]
        reset == eqSz > 0 /\ FRLt(c.fee, c.sz, eqFee, eqSz)
        nf == IF reset THEN c.fee ELSE eqFee + c.fee
        ns == IF reset THEN c.sz ELSE eqSz + c.sz
        item == [
          txs |-> c.txs,
          set |-> c.set,
          fee |-> c.fee,
          sz |-> c.sz,
          eqPref |-> ns,
          maxFb |-> MaxInSet(c.set),
          cid |-> cid
        ]
    IN AnnotateChunks(chks, i + 1, cid, nf, ns, Append(acc, item))

ClusterChunks(C, anc, fee, sz) ==
  LET lin == OptClusterLin(C, anc, fee, sz)
      raw == ChunkLinRec(lin, 1, fee, sz, <<>>)
  IN AnnotateChunks(raw, 1, MinInSet(C), 0, 0, <<>>)

MainChunkBetter(c1, c2) ==
  IF Mut = "reverse_chunk_order" THEN
    \/ FRLt(c1.fee, c1.sz, c2.fee, c2.sz)
    \/ (FREq(c1.fee, c1.sz, c2.fee, c2.sz) /\ c1.eqPref < c2.eqPref)
    \/ (FREq(c1.fee, c1.sz, c2.fee, c2.sz) /\ c1.eqPref = c2.eqPref /\ c1.maxFb < c2.maxFb)
  ELSE IF Mut = "wrong_tiebreak_size" THEN
    \/ FRGt(c1.fee, c1.sz, c2.fee, c2.sz)
    \/ (FREq(c1.fee, c1.sz, c2.fee, c2.sz) /\ c1.eqPref > c2.eqPref)
    \/ (FREq(c1.fee, c1.sz, c2.fee, c2.sz) /\ c1.eqPref = c2.eqPref /\ c1.maxFb < c2.maxFb)
  ELSE IF Mut = "wrong_tiebreak_fallback" THEN
    \/ FRGt(c1.fee, c1.sz, c2.fee, c2.sz)
    \/ (FREq(c1.fee, c1.sz, c2.fee, c2.sz) /\ c1.eqPref < c2.eqPref)
    \/ (FREq(c1.fee, c1.sz, c2.fee, c2.sz) /\ c1.eqPref = c2.eqPref /\ c1.maxFb > c2.maxFb)
  ELSE
    \/ FRGt(c1.fee, c1.sz, c2.fee, c2.sz)
    \/ (FREq(c1.fee, c1.sz, c2.fee, c2.sz) /\ c1.eqPref < c2.eqPref)
    \/ (FREq(c1.fee, c1.sz, c2.fee, c2.sz) /\ c1.eqPref = c2.eqPref /\ c1.maxFb < c2.maxFb)

RECURSIVE InsertSortedChunk(_, _)
InsertSortedChunk(seq, c) ==
  IF Len(seq) = 0 THEN <<c>>
  ELSE IF MainChunkBetter(c, Head(seq)) THEN <<c>> \o seq
  ELSE <<Head(seq)>> \o InsertSortedChunk(Tail(seq), c)

RECURSIVE MergeSortedChunks(_, _, _)
MergeSortedChunks(dst, src, i) ==
  IF i > Len(src) THEN dst
  ELSE MergeSortedChunks(InsertSortedChunk(dst, src[i]), src, i + 1)

RECURSIVE AllChunksByIdx(_, _, _, _, _, _)
AllChunksByIdx(S, anc, fee, sz, i, acc) ==
  IF i > MaxTx THEN acc
  ELSE IF i \in S /\ MinInSet(CompOf(S, anc, i)) = i THEN
    AllChunksByIdx(S, anc, fee, sz, i + 1, MergeSortedChunks(acc, ClusterChunks(CompOf(S, anc, i), anc, fee, sz), 1))
  ELSE
    AllChunksByIdx(S, anc, fee, sz, i + 1, acc)

ComputeAllChunks(L, fee, sz) ==
  LET eg == EffectiveGraph(L)
  IN AllChunksByIdx(eg.txs, eg.anc, fee, sz, 1, <<>>)

RECURSIVE FlattenChunkTxs(_, _, _)
FlattenChunkTxs(chks, i, acc) ==
  IF i > Len(chks) THEN acc
  ELSE FlattenChunkTxs(chks, i + 1, acc \o chks[i].txs)

ComputeMainOrder(L, fee, sz) ==
  FlattenChunkTxs(ComputeAllChunks(L, fee, sz), 1, <<>>)

ComputeWorstChunk(L, fee, sz) ==
  LET chks == ComputeAllChunks(L, fee, sz)
  IN IF Len(chks) = 0 THEN [txs |-> <<>>, fee |-> 0, sz |-> 0]
     ELSE
       LET w == chks[Len(chks)]
       IN [txs |-> IF Mut = "worst_no_reverse" THEN w.txs ELSE RevSeq(w.txs),
           fee |-> w.fee,
           sz |-> w.sz]

DiagBetter(d1, d2) ==
  FRGt(d1.fee, d1.sz, d2.fee, d2.sz) \/ (FREq(d1.fee, d1.sz, d2.fee, d2.sz) /\ d1.sz < d2.sz)

RECURSIVE InsertDiag(_, _)
InsertDiag(seq, d) ==
  IF Len(seq) = 0 THEN <<d>>
  ELSE IF DiagBetter(d, Head(seq)) THEN <<d>> \o seq
  ELSE <<Head(seq)>> \o InsertDiag(Tail(seq), d)

RECURSIVE ChunksToDiag(_, _, _)
ChunksToDiag(chks, i, acc) ==
  IF i > Len(chks) THEN acc
  ELSE ChunksToDiag(chks, i + 1, InsertDiag(acc, [fee |-> chks[i].fee, sz |-> chks[i].sz]))

ComputeDiagram(L, fee, sz) ==
  ChunksToDiag(ComputeAllChunks(L, fee, sz), 1, <<>>)

RECURSIVE SumDiagFee(_, _)
SumDiagFee(d, i) ==
  IF i > Len(d) THEN 0 ELSE d[i].fee + SumDiagFee(d, i + 1)

RECURSIVE SumDiagSize(_, _)
SumDiagSize(d, i) ==
  IF i > Len(d) THEN 0 ELSE d[i].sz + SumDiagSize(d, i + 1)

RECURSIVE DiagSizesRec(_, _, _, _)
DiagSizesRec(d, i, accSz, accSet) ==
  IF i > Len(d) THEN accSet
  ELSE LET ns == accSz + d[i].sz
       IN DiagSizesRec(d, i + 1, ns, accSet \cup {ns})

DiagSizes(d) == DiagSizesRec(d, 1, 0, {})

RECURSIVE EvalDiagRec(_, _, _, _, _)
EvalDiagRec(d, i, f0, s0, x) ==
  IF i > Len(d) THEN <<f0, 1>>
  ELSE LET df == d[i].fee
           ds == d[i].sz
       IN IF x <= s0 + ds THEN <<f0 * ds + df * (x - s0), ds>>
          ELSE EvalDiagRec(d, i + 1, f0 + df, s0 + ds, x)

EvalDiag(d, x) == EvalDiagRec(d, 1, 0, 0, x)

DiagGtAt(d0, d1, x) ==
  LET v0 == EvalDiag(d0, x)
      v1 == EvalDiag(d1, x)
  IN v0[1] * v1[2] > v1[1] * v0[2]

CompareDiag(d0, d1) ==
  LET xs == DiagSizes(d0) \cup DiagSizes(d1)
      b0 == \E x \in xs : DiagGtAt(d0, d1, x)
      b1 == \E x \in xs : DiagGtAt(d1, d0, x)
  IN IF b0 /\ b1 THEN "unord"
     ELSE IF b0 THEN "gt"
     ELSE IF b1 THEN "lt"
     ELSE "eq"

FlipDiagCmp(c) ==
  IF c = "lt" THEN "gt"
  ELSE IF c = "gt" THEN "lt"
  ELSE c

RECURSIVE FindTxChunkRec(_, _, _)
FindTxChunkRec(chks, i, t) ==
  IF i > Len(chks) THEN [fee |-> 0, sz |-> 0]
  ELSE IF t \in chks[i].set THEN [fee |-> chks[i].fee, sz |-> chks[i].sz]
  ELSE FindTxChunkRec(chks, i + 1, t)

QDesc(eg, over) == [t \in TX |-> IF over THEN {} ELSE DescOf(eg.txs, eg.anc, t)]
QAncU(eg, over) == [k \in 0..MaxTx |-> IF over THEN {} ELSE UNION {eg.anc[u] : u \in eg.txs \cap 1..k}]
QDescU(eg, over) == [k \in 0..MaxTx |-> IF over THEN {} ELSE UNION {DescOf(eg.txs, eg.anc, u) : u \in eg.txs \cap 1..k}]
QLin(eg, over, fee, sz) ==
  [t \in TX |-> IF over \/ t \notin eg.txs THEN <<>>
                ELSE OptClusterLin(CompOf(eg.txs, eg.anc, t), eg.anc, fee, sz)]
QChunk(L, over, fee, sz) ==
  LET chks == IF over THEN <<>> ELSE ComputeAllChunks(L, fee, sz)
  IN [t \in TX |-> FindTxChunkRec(chks, 1, t)]

RECURSIVE ClusterCfrRec(_, _, _, _)
ClusterCfrRec(C, chks, i, acc) ==
  IF i > MaxTx THEN acc
  ELSE ClusterCfrRec(C, chks, i + 1,
         IF i \in C THEN [acc EXCEPT ![i] = FindTxChunkRec(chks, 1, i)] ELSE acc)

TrimDataForCluster(C, anc, fee, sz) ==
  IF Cardinality(C) = 1 THEN
    LET t == MinInSet(C)
    IN [cfr |-> [EmptyCfr EXCEPT ![t] = [fee |-> fee[t], sz |-> sz[t]]],
        edges |-> {}]
  ELSE
    LET lin == OptClusterLin(C, anc, fee, sz)
        chks == ChunkLinRec(lin, 1, fee, sz, <<>>)
        impEdges == IF Len(lin) <= 1 THEN {} ELSE {<<lin[i], lin[i + 1]>> : i \in 1..(Len(lin) - 1)}
    IN [cfr |-> ClusterCfrRec(C, chks, 1, EmptyCfr),
        edges |-> impEdges]

TrimBetter(a, b, cfr) ==
  LET fa == cfr[a].fee
      sa == cfr[a].sz
      fb == cfr[b].fee
      sb == cfr[b].sz
  IN \/ FRGt(fa, sa, fb, sb)
     \/ (FREq(fa, sa, fb, sb) /\ sa < sb)
     \/ (FREq(fa, sa, fb, sb) /\ sa = sb /\ a < b)

UFStep(inc, edges, U) ==
  U \cup {e[1] : e \in {d \in edges : d[2] \in U /\ d[1] \in inc}}
    \cup {e[2] : e \in {d \in edges : d[1] \in U /\ d[2] \in inc}}

UFComp(inc, edges, start) ==
  LET u1 == UFStep(inc, edges, {start})
      u2 == UFStep(inc, edges, u1)
      u3 == UFStep(inc, edges, u2)
      u4 == UFStep(inc, edges, u3)
  IN UFStep(inc, edges, u4)

RECURSIVE TrimGreedy(_, _, _, _, _, _, _)
TrimGreedy(G, impPar, allEdges, cfr, sz, inc, tried) ==
  LET ready == {t \in G \ tried : impPar[t] \subseteq inc /\ (impPar[t] # {} \/ sz[t] <= MaxClusterSize)}
  IN IF ready = {} THEN G \ inc
     ELSE
       LET best == CHOOSE t \in ready : \A u \in ready \ {t} : TrimBetter(t, u, cfr)
           depReach == UNION {UFComp(inc, allEdges, p) : p \in impPar[best]}
           newSet == depReach \cup {best}
           fits == Cardinality(newSet) <= MaxClusterCount /\ SumSize(newSet, sz) <= MaxClusterSize
       IN IF fits THEN
            TrimGreedy(G, impPar, allEdges, cfr, sz, inc \cup {best}, tried \cup {best})
          ELSE
            TrimGreedy(G, impPar, allEdges, cfr, sz, inc, tried \cup {best})

RECURSIVE GroupCfrRec(_, _, _, _, _, _)
GroupCfrRec(G, baseAnc, fee, sz, i, acc) ==
  IF i > MaxTx THEN acc
  ELSE GroupCfrRec(G, baseAnc, fee, sz, i + 1,
         IF i \in G THEN [acc EXCEPT ![i] = TrimDataForCluster(CompOf(G, baseAnc, i), baseAnc, fee, sz).cfr[i]] ELSE acc)

RECURSIVE ImpParRec(_, _, _, _)
ImpParRec(G, allEdges, i, acc) ==
  IF i > MaxTx THEN acc
  ELSE ImpParRec(G, allEdges, i + 1,
         IF i \in G THEN [acc EXCEPT ![i] = {e[1] : e \in {d \in allEdges : d[2] = i}}] ELSE acc)

TrimGroup(G, baseAnc, vdeps, fee, sz) ==
  LET subComps == Components(G, baseAnc)
      cfr == GroupCfrRec(G, baseAnc, fee, sz, 1, EmptyCfr)
      impEdges == UNION {TrimDataForCluster(C, baseAnc, fee, sz).edges : C \in subComps}
      expEdges == {d \in vdeps : d[1] \in G /\ d[2] \in G}
      allEdges == impEdges \cup expEdges
      impPar == ImpParRec(G, allEdges, 1, EmptyAnc)
  IN TrimGreedy(G, impPar, allEdges, cfr, sz, {}, {})

EvalTrim(L, fee, sz) ==
  IF Mut = "trim_noop" THEN
    [trimmed |-> {}, level |-> L]
  ELSE IF L.oversized = "false" THEN
    [trimmed |-> {}, level |-> L]
  ELSE
    LET l0 == ApplyRem(L)
        vdeps == {d \in l0.depsToAdd : d[1] \in l0.txs /\ d[2] \in l0.txs}
        fullAnc == TransClose(l0.txs, l0.anc, vdeps)
        groups == Components(l0.txs, fullAnc)
        overGroups == {G \in groups : CompOversized(G, sz)}
    IN IF overGroups = {} THEN
         [trimmed |-> {}, level |-> [l0 EXCEPT !.depsToAdd = vdeps, !.oversized = "false"]]
       ELSE
         LET depTxs == {d[1] : d \in vdeps} \cup {d[2] : d \in vdeps}
             grpTxs == {t \in l0.txs : \E u \in depTxs : u \in CompOf(l0.txs, l0.anc, t)}
             rawTrim == UNION {TrimGroup(G, l0.anc, vdeps, fee, sz) : G \in overGroups}
             trimmed == IF Mut = "trim_skip_desc" /\ Cardinality(rawTrim) >= 1 THEN
                          LET keep == MinInSet(rawTrim)
                          IN rawTrim \ {keep}
                        ELSE rawTrim
         IN [trimmed |-> trimmed,
             level |-> [l0 EXCEPT
                          !.depsToAdd = vdeps,
                          !.toRemove = trimmed,
                          !.oversized = "false",
                          !.nonOpt = l0.nonOpt \ grpTxs]]

RECURSIVE BBAdvance(_, _, _)
BBAdvance(chks, idx, excl) ==
  IF idx > Len(chks) THEN Len(chks) + 1
  ELSE IF chks[idx].cid \in excl THEN BBAdvance(chks, idx + 1, excl)
  ELSE idx

IsLastChunkOfCluster(chks, idx) ==
  ~\E j \in (idx + 1)..Len(chks) : chks[j].cid = chks[idx].cid

IsCoreDagMode == Mode \in {"core_dag", "link_core_dag"}
IsStagingMode == Mode \in {"staging", "link_staging"}
IsStagingWorkMode == Mode = "link_staging_work"
IsTrimMode == Mode \in {"oversized_trim", "link_trim"}
IsTrimCycleMode == Mode \in {"trim_cycle", "link_trim_cycle"}
IsBBMode == Mode \in {"block_builder", "link_bb"}
IsBBSkipBugMode == Mode = "bb_skip_bug"
IsFeerateMode == Mode \in {"feerate_edge", "link_feerate"}
IsLazyMode == Mode \in {"lazy_reorder", "link_lazy"}
IsReorderMode == Mode \in {"reorder", "link_reorder"}

AddFeeDomain ==
  IF Mode = "feerate_edge" THEN {-10, 0, 10, 20}
  ELSE IF Mode = "link_feerate" THEN {-10, 10}
  ELSE IF IsBBSkipBugMode THEN {10, 20}
  ELSE IF Mode = "oversized_trim" THEN {10, 20, 30, 40}
  ELSE IF Mode = "link_trim" THEN {10, 20, 30}
  ELSE IF IsTrimCycleMode THEN {10, 15, 20, 25, 30, 35}
  ELSE IF Mode = "block_builder" THEN {10, 20, 30}
  ELSE IF Mode = "link_bb" THEN {10, 20}
  ELSE IF Mode = "core_dag" THEN {-10, 10, 30}
  ELSE IF Mode = "link_core_dag" THEN {-10, 20}
  ELSE IF IsLazyMode \/ IsStagingWorkMode THEN {10}
  ELSE {10, 20}

AddSizeDomain ==
  IF IsTrimMode \/ IsLazyMode THEN {10, 30}
  ELSE IF Mode = "feerate_edge" \/ Mode = "link_feerate" THEN {10, 20}
  ELSE {10}

AddFeeChoices ==
  IF IsBBSkipBugMode THEN {IF nextTx = 1 THEN 20 ELSE 10}
  ELSE IF IsReorderMode THEN {IF nextTx = 3 THEN 20 ELSE 10}
  ELSE IF IsTrimCycleMode THEN {IF nextTx = 1 THEN 35 ELSE IF nextTx = 2 THEN 25 ELSE IF nextTx = 3 THEN 15 ELSE IF nextTx = 4 THEN 30 ELSE IF nextTx = 5 THEN 20 ELSE 10}
  ELSE AddFeeDomain

AddSizeChoices ==
  IF IsLazyMode THEN IF nextTx = 1 THEN {10, 30} ELSE {10}
  ELSE AddSizeDomain

SetFeeChoices ==
  IF Mode = "feerate_edge" THEN {-10, 0, 30}
  ELSE IF Mode = "link_feerate" THEN {-10, 30}
  ELSE IF IsStagingMode THEN {5, 30}
  ELSE IF IsStagingWorkMode THEN {20}
  ELSE {0, 30}

TopLevel == IF haveStaging THEN stg ELSE main

CanMutateTop == ~bbActive \/ haveStaging

CountDistinct(L) ==
  LET eg == EffectiveGraph(L)
  IN IF Mut = "count_distinct_no_dedup" THEN Cardinality(eg.txs)
     ELSE Cardinality(Components(eg.txs, eg.anc))

TrimViolations(nextTop, trimmed, preOver, egPre, preOverComps) ==
  (IF ~TrueIsOversized(nextTop, txSize) /\ (preOver <=> (trimmed # {})) THEN {} ELSE {"clears"})
  \cup (IF \A t \in trimmed : DescOf(egPre.txs, egPre.anc, t) \subseteq trimmed THEN {} ELSE {"desc"})
  \cup (IF trimmed \subseteq egPre.txs /\
           \A C \in Components(egPre.txs, egPre.anc) :
             ((C \in preOverComps) <=> ((C \cap trimmed) # {}))
        THEN {} ELSE {"only_over"})

LinkOp(op, a, b) == IF TrackLink THEN [op |-> op, a |-> a, b |-> b] ELSE "none"

ResetStepObs ==
  /\ lastTrimmed' = {}
  /\ lastDoWorkRet' = FALSE
  /\ lastQuery' = EmptyQuery
  /\ didCommit' = FALSE
  /\ didAbort' = FALSE

Init ==
  /\ nextTx = 1
  /\ refAlive = {}
  /\ txFee = [t \in TX |-> 0]
  /\ stgFee = [t \in TX |-> 0]
  /\ txSize = [t \in TX |-> 0]
  /\ main = EmptyLevel
  /\ haveStaging = FALSE
  /\ stg = EmptyLevel
  /\ stgPulled = {}
  /\ stgSnap = EmptyLevel
  /\ stgSnapTouched = {}
  /\ bbActive = FALSE
  /\ bbChunks = <<>>
  /\ bbIdx = 1
  /\ bbExcluded = {}
  /\ bbSkipped = FALSE
  /\ bbIncluded = {}
  /\ bbKnownEnd = "false"
  /\ bbLastFee = 0
  /\ bbLastSize = 0
  /\ bbHasLast = FALSE
  /\ bbSkipLeak = FALSE
  /\ lastOp = LinkOp("none", 0, 0)
  /\ lastTrimmed = {}
  /\ trimViol = {}
  /\ lastDoWorkRet = FALSE
  /\ lastQuery = EmptyQuery
  /\ didCommit = FALSE
  /\ didAbort = FALSE
  /\ didDoWorkFalse = FALSE
  /\ abortOk = TRUE
  /\ commitOk = TRUE
  /\ steps = 0

ActAddTx(f, s) ==
  /\ steps < MaxSteps
  /\ CanMutateTop
  /\ nextTx <= MaxTx
  /\ f \in AddFeeChoices
  /\ s \in AddSizeChoices
  /\ IF IsBBSkipBugMode THEN
       /\ nextTx <= 2
       /\ LET id == nextTx
              newL == [main EXCEPT
                         !.txs = main.txs \cup {id},
                         !.anc = [main.anc EXCEPT ![id] = {id}],
                         !.oversized = IF s > MaxClusterSize THEN "true" ELSE main.oversized]
          IN /\ nextTx' = nextTx + 1
             /\ refAlive' = refAlive \cup {id}
             /\ txFee' = [txFee EXCEPT ![id] = f]
             /\ stgFee' = [stgFee EXCEPT ![id] = f]
             /\ txSize' = [txSize EXCEPT ![id] = s]
             /\ main' = newL
             /\ stg' = stg
             /\ stgPulled' = stgPulled
     ELSE IF IsTrimCycleMode THEN
       /\ nextTx <= 6
       /\ LET id == nextTx
              newL == [main EXCEPT
                         !.txs = main.txs \cup {id},
                         !.anc = [main.anc EXCEPT ![id] = {id}]]
          IN /\ nextTx' = nextTx + 1
             /\ refAlive' = refAlive \cup {id}
             /\ txFee' = [txFee EXCEPT ![id] = f]
             /\ stgFee' = [stgFee EXCEPT ![id] = f]
             /\ txSize' = [txSize EXCEPT ![id] = s]
             /\ main' = newL
             /\ stg' = stg
             /\ stgPulled' = stgPulled
     ELSE
       /\ (~IsTrimMode \/ nextTx > 1 \/ f = 10)
       /\ (Mode # "link_trim" \/ \A u \in 1..(nextTx - 1) : f # txFee[u])
       /\ LET id == nextTx
              L == TopLevel
              overSingle == s > MaxClusterSize
              updL == [L EXCEPT
                         !.txs = L.txs \cup {id},
                         !.anc = [L.anc EXCEPT ![id] = {id}],
                         !.oversized = IF overSingle /\ Mut # "oversized_ignore_size" THEN "true" ELSE L.oversized]
          IN /\ nextTx' = nextTx + 1
             /\ refAlive' = refAlive \cup {id}
             /\ txFee' = [txFee EXCEPT ![id] = f]
             /\ stgFee' = [stgFee EXCEPT ![id] = f]
             /\ txSize' = [txSize EXCEPT ![id] = s]
             /\ IF haveStaging THEN
                  /\ stg' = updL
                  /\ stgPulled' = stgPulled \cup {id}
                  /\ main' = IF Mut = "skip_staging_isolation" THEN
                               [main EXCEPT
                                  !.txs = main.txs \cup {id},
                                  !.anc = [main.anc EXCEPT ![id] = {id}]]
                             ELSE main
                ELSE
                  /\ main' = updL
                  /\ stg' = stg
                  /\ stgPulled' = stgPulled
  /\ lastOp' = LinkOp("none", 0, 0)
  /\ ResetStepObs
  /\ steps' = steps + 1
  /\ UNCHANGED <<haveStaging, stgSnap, stgSnapTouched, bbActive, bbChunks, bbIdx,
                 bbExcluded, bbSkipped, bbIncluded, bbKnownEnd, bbLastFee, bbLastSize,
                 bbHasLast, bbSkipLeak, trimViol, didDoWorkFalse, abortOk, commitOk>>

ActAddDep(p, c) ==
  /\ steps < MaxSteps
  /\ CanMutateTop
  /\ p \in refAlive
  /\ c \in refAlive
  /\ IF IsBBSkipBugMode THEN
       /\ nextTx = 3
       /\ p = 1 /\ c = 2
       /\ 1 \in main.txs /\ 2 \in main.txs
       /\ <<1, 2>> \notin main.depsToAdd
       /\ 1 \notin main.anc[2]
       /\ main' = [main EXCEPT
                     !.depsToAdd = main.depsToAdd \cup {<<1, 2>>},
                     !.oversized = IF main.oversized = "false" THEN "unknown" ELSE main.oversized]
       /\ stg' = stg
     ELSE IF IsTrimCycleMode THEN
       /\ nextTx = 7
       /\ LET e == <<p, c>>
          IN /\ e \in {<<1, 2>>, <<1, 3>>, <<4, 5>>, <<4, 6>>, <<3, 5>>, <<6, 2>>}
             /\ IF e \in {<<3, 5>>, <<6, 2>>} THEN
                  /\ {1, 2} \subseteq main.anc[2]
                  /\ {1, 3} \subseteq main.anc[3]
                  /\ {4, 5} \subseteq main.anc[5]
                  /\ {4, 6} \subseteq main.anc[6]
                ELSE
                  e \notin main.depsToAdd /\ e[1] \notin main.anc[e[2]]
             /\ e \notin main.depsToAdd
             /\ main' = [main EXCEPT
                           !.depsToAdd = main.depsToAdd \cup {e},
                           !.oversized = IF main.oversized = "false" THEN "unknown" ELSE main.oversized]
             /\ stg' = stg
     ELSE
       LET L == TopLevel
           eg == EffectiveGraph(L)
           bothIn == p \in L.txs /\ c \in L.txs
           effBothIn == p \in eg.txs /\ c \in eg.txs
           wouldCycle == p # c /\ effBothIn /\ c \in eg.anc[p]
           isNoop == p = c \/ ~bothIn
       IN /\ ~wouldCycle
          /\ (~IsReorderMode \/ (nextTx = MaxTx + 1 /\ p < c))
          /\ (p # c \/ IsCoreDagMode)
          /\ (bothIn \/ IsStagingMode \/ IsCoreDagMode)
          /\ (isNoop \/ <<p, c>> \notin L.depsToAdd)
          /\ LET updL == IF isNoop THEN L
                         ELSE [L EXCEPT
                                 !.depsToAdd = L.depsToAdd \cup {<<p, c>>},
                                 !.oversized = IF L.oversized = "false" THEN "unknown" ELSE L.oversized]
             IN IF haveStaging THEN
                  /\ stg' = updL
                  /\ main' = main
                ELSE
                  /\ main' = updL
                  /\ stg' = stg
  /\ lastOp' = LinkOp("add_dep", p, c)
  /\ ResetStepObs
  /\ steps' = steps + 1
  /\ UNCHANGED <<nextTx, refAlive, txFee, stgFee, txSize, haveStaging, stgPulled, stgSnap,
                 stgSnapTouched, bbActive, bbChunks, bbIdx, bbExcluded, bbSkipped,
                 bbIncluded, bbKnownEnd, bbLastFee, bbLastSize, bbHasLast,
                 bbSkipLeak, trimViol, didDoWorkFalse, abortOk, commitOk>>

ActRemoveTx(t) ==
  /\ steps < MaxSteps
  /\ CanMutateTop
  /\ t \in refAlive
  /\ ~IsBBSkipBugMode
  /\ ~IsTrimCycleMode
  /\ (~IsReorderMode \/ nextTx = MaxTx + 1)
  /\ LET L == TopLevel
         inL == t \in L.txs
         updL == IF ~inL THEN L
                 ELSE [L EXCEPT
                         !.toRemove = L.toRemove \cup {t},
                         !.oversized = IF L.oversized = "true" THEN "unknown" ELSE L.oversized]
     IN /\ (inL \/ IsCoreDagMode)
        /\ (~inL \/ t \notin L.toRemove)
        /\ IF haveStaging THEN
             /\ stg' = updL
             /\ main' = main
           ELSE
             /\ main' = updL
             /\ stg' = stg
  /\ lastOp' = LinkOp("remove_tx", t, 0)
  /\ ResetStepObs
  /\ steps' = steps + 1
  /\ UNCHANGED <<nextTx, refAlive, txFee, stgFee, txSize, haveStaging, stgPulled, stgSnap,
                 stgSnapTouched, bbActive, bbChunks, bbIdx, bbExcluded, bbSkipped,
                 bbIncluded, bbKnownEnd, bbLastFee, bbLastSize, bbHasLast,
                 bbSkipLeak, trimViol, didDoWorkFalse, abortOk, commitOk>>

ActDestroyRef(t) ==
  /\ steps < MaxSteps
  /\ (IsStagingMode \/ IsLazyMode \/ Mode = "oversized_trim")
  /\ t \in refAlive
  /\ (~bbActive \/ t \notin main.txs)
  /\ LET inMain == t \in main.txs
         inStg == haveStaging /\ t \in stg.txs
         newMain == IF ~inMain THEN main
                    ELSE [main EXCEPT
                            !.toRemove = main.toRemove \cup {t},
                            !.oversized =
                              IF (~haveStaging \/ Mut = "unlink_clears_main_oversized_in_staging") /\ main.oversized = "true"
                              THEN "unknown" ELSE main.oversized]
         newStg == IF ~inStg THEN stg
                   ELSE [stg EXCEPT
                           !.toRemove = stg.toRemove \cup {t},
                           !.oversized = IF stg.oversized = "true" THEN "unknown" ELSE stg.oversized]
     IN /\ refAlive' = refAlive \ {t}
        /\ main' = newMain
        /\ stg' = newStg
        /\ stgSnapTouched' = IF haveStaging /\ inMain THEN stgSnapTouched \cup {t} ELSE stgSnapTouched
  /\ lastOp' = LinkOp("none", 0, 0)
  /\ ResetStepObs
  /\ steps' = steps + 1
  /\ UNCHANGED <<nextTx, txFee, stgFee, txSize, haveStaging, stgPulled, stgSnap, bbActive, bbChunks,
                 bbIdx, bbExcluded, bbSkipped, bbIncluded, bbKnownEnd, bbLastFee, bbLastSize,
                 bbHasLast, bbSkipLeak, trimViol, didDoWorkFalse, abortOk, commitOk>>

ActSetFee(t, f) ==
  /\ steps < MaxSteps
  /\ ~bbActive
  /\ (IsCoreDagMode \/ IsStagingMode \/ IsStagingWorkMode \/ IsFeerateMode \/ Mode = "block_builder")
  /\ t \in refAlive
  /\ txFee' = [txFee EXCEPT ![t] = f]
  /\ stgFee' = IF Mut = "setfee_main_only" /\ haveStaging THEN stgFee
               ELSE [stgFee EXCEPT ![t] = f]
  /\ LET changed == f # txFee[t]
         mIn == t \in main.txs
         mComp == IF mIn THEN CompOf(main.txs, main.anc, t) ELSE {}
         mMulti == mIn /\ Cardinality(mComp) >= 2
         sIn == haveStaging /\ t \in stgPulled
         sComp == IF sIn THEN CompOf(stg.txs, stg.anc, t) ELSE {}
         sMulti == sIn /\ Cardinality(sComp) >= 2
     IN /\ main' = IF changed /\ mMulti THEN [main EXCEPT !.nonOpt = main.nonOpt \cup mComp] ELSE main
        /\ stg' = IF changed /\ sMulti /\ Mut # "setfee_main_only"
                  THEN [stg EXCEPT !.nonOpt = stg.nonOpt \cup sComp]
                  ELSE stg
  /\ lastOp' = LinkOp("set_fee", t, f)
  /\ ResetStepObs
  /\ steps' = steps + 1
  /\ UNCHANGED <<nextTx, refAlive, txSize, haveStaging, stgPulled, stgSnap, stgSnapTouched,
                 bbActive, bbChunks, bbIdx, bbExcluded, bbSkipped, bbIncluded, bbKnownEnd,
                 bbLastFee, bbLastSize, bbHasLast, bbSkipLeak, trimViol, didDoWorkFalse, abortOk, commitOk>>

ActStartStaging ==
  /\ steps < MaxSteps
  /\ (IsStagingMode \/ IsStagingWorkMode \/ IsTrimMode \/ Mode = "block_builder" \/ IsLazyMode \/ Mode = "feerate_edge")
  /\ ~haveStaging
  /\ LET m0 == ApplyRem(main)
         m1 == ApplyDeps(m0, txSize)
         m2 == IF m1.oversized = "unknown" THEN EvalOversized(m1, txSize).level ELSE m1
     IN /\ main' = m2
        /\ stg' = [m2 EXCEPT !.nonOpt = {}]
        /\ stgPulled' = {}
        /\ stgSnap' = m2
        /\ stgSnapTouched' = {}
        /\ haveStaging' = TRUE
        /\ stgFee' = txFee
  /\ lastOp' = LinkOp("none", 0, 0)
  /\ ResetStepObs
  /\ steps' = steps + 1
  /\ UNCHANGED <<nextTx, refAlive, txFee, txSize, bbActive, bbChunks, bbIdx,
                 bbExcluded, bbSkipped, bbIncluded, bbKnownEnd, bbLastFee, bbLastSize,
                 bbHasLast, bbSkipLeak, trimViol, didDoWorkFalse, abortOk, commitOk>>

ActCommitStaging ==
  /\ steps < MaxSteps
  /\ haveStaging
  /\ ~bbActive
  /\ LET r == ApplyStgRem(main, stg, stgPulled)
         m0 == r.main
         s0 == r.stg
         p0 == r.pulled
         committed == [s0 EXCEPT !.nonOpt = (m0.nonOpt \cap (s0.txs \ p0)) \cup s0.nonOpt]
         nextMain == IF Mut = "commit_discards_staging" THEN m0 ELSE committed
         sEg == EffectiveGraph(s0)
         nEg == EffectiveGraph(nextMain)
     IN /\ main' = nextMain
        /\ stg' = EmptyLevel
        /\ stgPulled' = {}
        /\ stgSnap' = EmptyLevel
        /\ stgSnapTouched' = {}
        /\ haveStaging' = FALSE
        /\ commitOk' = (nEg.txs = sEg.txs /\ nEg.anc = sEg.anc)
        /\ didCommit' = TRUE
        /\ stgFee' = txFee
  /\ lastOp' = LinkOp("none", 0, 0)
  /\ lastTrimmed' = {}
  /\ lastDoWorkRet' = FALSE
  /\ lastQuery' = EmptyQuery
  /\ didAbort' = FALSE
  /\ steps' = steps + 1
  /\ UNCHANGED <<nextTx, refAlive, txFee, txSize,
                 bbActive, bbChunks, bbIdx, bbExcluded, bbSkipped, bbIncluded, bbKnownEnd,
                 bbLastFee, bbLastSize, bbHasLast, bbSkipLeak, trimViol, didDoWorkFalse, abortOk>>

ActAbortStaging ==
  /\ steps < MaxSteps
  /\ haveStaging
  /\ LET mAfter == IF main.toRemove # {} \/ stgSnapTouched # {} THEN
                     [main EXCEPT !.oversized = IF main.toRemove = {} /\ HasSingleOver(main, txSize) THEN "true" ELSE "unknown"]
                   ELSE main
         nextMain == IF Mut = "abort_keeps_staging" THEN ApplyRem(stg) ELSE mAfter
         expEg == EffectiveGraph([stgSnap EXCEPT !.toRemove = stgSnap.toRemove \cup (stgSnapTouched \cap stgSnap.txs)])
         nEg == EffectiveGraph(nextMain)
     IN /\ main' = nextMain
        /\ stg' = EmptyLevel
        /\ stgPulled' = {}
        /\ stgSnap' = EmptyLevel
        /\ stgSnapTouched' = {}
        /\ haveStaging' = FALSE
        /\ stgFee' = txFee
        /\ abortOk' = (nEg.txs = expEg.txs /\ nEg.anc = expEg.anc)
        /\ didAbort' = TRUE
  /\ lastOp' = LinkOp("none", 0, 0)
  /\ lastTrimmed' = {}
  /\ lastDoWorkRet' = FALSE
  /\ lastQuery' = EmptyQuery
  /\ didCommit' = FALSE
  /\ steps' = steps + 1
  /\ UNCHANGED <<nextTx, refAlive, txFee, txSize,
                 bbActive, bbChunks, bbIdx, bbExcluded, bbSkipped, bbIncluded, bbKnownEnd,
                 bbLastFee, bbLastSize, bbHasLast, bbSkipLeak, trimViol, didDoWorkFalse, commitOk>>

ActTrim ==
  /\ steps < MaxSteps
  /\ CanMutateTop
  /\ (IsTrimMode \/ IsTrimCycleMode)
  /\ LET L == TopLevel
         egPre == EffectiveGraph(L)
         preOver == EffIsOversized(L, txSize)
         preOverComps == {C \in Components(egPre.txs, egPre.anc) : RawCompOversized(C, txSize)}
     IN /\ (~IsTrimCycleMode \/ preOver)
        /\ IF haveStaging THEN
             IF Mut = "trim_noop" \/ stg.oversized = "false" THEN
               /\ stg' = stg
               /\ main' = main
               /\ stgPulled' = stgPulled
               /\ lastTrimmed' = {}
               /\ trimViol' = TrimViolations(stg, {}, preOver, egPre, preOverComps)
             ELSE
               LET r == ApplyStgRem(main, stg, stgPulled)
                   s0 == r.stg
                   vdeps == {d \in s0.depsToAdd : d[1] \in s0.txs /\ d[2] \in s0.txs}
                   fullAnc == TransClose(s0.txs, s0.anc, vdeps)
                   groups == Components(s0.txs, fullAnc)
                   overGroups == {G \in groups : CompOversized(G, txSize)}
               IN IF overGroups = {} THEN
                    LET nextStg == [s0 EXCEPT !.depsToAdd = vdeps, !.oversized = "false"]
                    IN /\ main' = r.main
                       /\ stg' = nextStg
                       /\ stgPulled' = r.pulled
                       /\ lastTrimmed' = {}
                       /\ trimViol' = TrimViolations(nextStg, {}, preOver, egPre, preOverComps)
                  ELSE
                    LET depTxs == {d[1] : d \in vdeps} \cup {d[2] : d \in vdeps}
                        grpMain == {t \in r.main.txs : \E u \in (depTxs \ r.pulled) : u \in CompOf(r.main.txs, r.main.anc, t)}
                        grpStg == {t \in r.pulled : \E u \in (depTxs \cap r.pulled) : u \in CompOf(s0.txs, s0.anc, t)}
                        rawTrim == UNION {TrimGroup(G, s0.anc, vdeps, stgFee, txSize) : G \in overGroups}
                        trimmed == IF Mut = "trim_skip_desc" /\ Cardinality(rawTrim) >= 1 THEN
                                     rawTrim \ {MinInSet(rawTrim)}
                                   ELSE rawTrim
                        nextStg == [s0 EXCEPT
                                      !.depsToAdd = vdeps,
                                      !.toRemove = trimmed,
                                      !.oversized = "false",
                                      !.nonOpt = s0.nonOpt \ grpStg]
                    IN /\ main' = [r.main EXCEPT !.nonOpt = r.main.nonOpt \ grpMain]
                       /\ stg' = nextStg
                       /\ stgPulled' = r.pulled
                       /\ lastTrimmed' = trimmed
                       /\ trimViol' = TrimViolations(nextStg, trimmed, preOver, egPre, preOverComps)
           ELSE
             LET res == EvalTrim(main, txFee, txSize)
             IN /\ main' = res.level
                /\ stg' = stg
                /\ stgPulled' = stgPulled
                /\ lastTrimmed' = res.trimmed
                /\ trimViol' = TrimViolations(res.level, res.trimmed, preOver, egPre, preOverComps)
  /\ lastOp' = LinkOp("none", 0, 0)
  /\ lastDoWorkRet' = FALSE
  /\ lastQuery' = EmptyQuery
  /\ didCommit' = FALSE
  /\ didAbort' = FALSE
  /\ steps' = steps + 1
  /\ UNCHANGED <<nextTx, refAlive, txFee, stgFee, txSize, haveStaging, stgSnap,
                 stgSnapTouched, bbActive, bbChunks, bbIdx, bbExcluded, bbSkipped,
                 bbIncluded, bbKnownEnd, bbLastFee, bbLastSize, bbHasLast,
                 bbSkipLeak, didDoWorkFalse, abortOk, commitOk>>

ActDoWork(highBudget) ==
  /\ steps < MaxSteps
  /\ (IsCoreDagMode \/ IsStagingMode \/ IsStagingWorkMode \/ Mode = "block_builder" \/ Mode = "feerate_edge" \/ Mode = "oversized_trim")
  /\ LET sd == IF haveStaging THEN ApplyStgDeps(main, stg, stgPulled, txSize)
               ELSE [main |-> main, stg |-> stg, pulled |-> stgPulled]
         s1 == sd.stg
         m0 == sd.main
         p1 == sd.pulled
         m1 == IF ~bbActive THEN ApplyDeps(m0, txSize) ELSE m0
         sNeeds == haveStaging /\ s1.oversized # "true" /\ s1.nonOpt # {}
         mNeeds == ~bbActive /\ m1.oversized # "true" /\ m1.nonOpt # {}
         ret == IF highBudget THEN TRUE
                ELSE IF Mut = "dowork_always_true" THEN TRUE
                ELSE ~(sNeeds \/ mNeeds)
         s2 == IF highBudget /\ haveStaging /\ s1.oversized # "true" THEN [s1 EXCEPT !.nonOpt = {}] ELSE s1
         m2 == IF highBudget /\ ~bbActive /\ m1.oversized # "true" THEN [m1 EXCEPT !.nonOpt = {}] ELSE m1
     IN /\ stg' = s2
        /\ main' = m2
        /\ stgPulled' = p1
        /\ lastDoWorkRet' = ret
        /\ didDoWorkFalse' = (didDoWorkFalse \/ ~ret)
  /\ lastOp' = LinkOp("dowork", IF highBudget THEN 1 ELSE 0, 0)
  /\ lastTrimmed' = {}
  /\ lastQuery' = EmptyQuery
  /\ didCommit' = FALSE
  /\ didAbort' = FALSE
  /\ steps' = steps + 1
  /\ UNCHANGED <<nextTx, refAlive, txFee, stgFee, txSize, haveStaging, stgSnap,
                 stgSnapTouched, bbActive, bbChunks, bbIdx, bbExcluded, bbSkipped,
                 bbIncluded, bbKnownEnd, bbLastFee, bbLastSize, bbHasLast,
                 bbSkipLeak, trimViol, abortOk, commitOk>>

ActBBOpen ==
  /\ steps < MaxSteps
  /\ (IsBBMode \/ IsBBSkipBugMode \/ IsStagingWorkMode)
  /\ ~bbActive
  /\ ~EffIsOversized(main, txSize)
  /\ (~IsBBSkipBugMode \/ (1 \in main.txs /\ 2 \in main.txs /\ (<<1, 2>> \in main.depsToAdd \/ 1 \in main.anc[2])))
  /\ LET m1 == ApplyDeps(main, txSize)
         m2 == [m1 EXCEPT !.nonOpt = {}]
         chks == ComputeAllChunks(m2, txFee, txSize)
     IN /\ main' = m2
        /\ bbActive' = TRUE
        /\ bbChunks' = chks
        /\ bbIdx' = 1
        /\ bbExcluded' = {}
        /\ bbSkipped' = FALSE
        /\ bbIncluded' = {}
        /\ bbKnownEnd' = IF FixSkipUninit THEN "false" ELSE "uninit"
        /\ bbLastFee' = 0
        /\ bbLastSize' = 0
        /\ bbHasLast' = FALSE
        /\ bbSkipLeak' = FALSE
  /\ lastOp' = LinkOp("none", 0, 0)
  /\ ResetStepObs
  /\ steps' = steps + 1
  /\ UNCHANGED <<nextTx, refAlive, txFee, stgFee, txSize, haveStaging, stg, stgPulled, stgSnap,
                 stgSnapTouched, trimViol, didDoWorkFalse, abortOk, commitOk>>

ActBBGetChunk ==
  /\ steps < MaxSteps
  /\ bbActive
  /\ ~IsStagingWorkMode
  /\ (~IsBBSkipBugMode \/ bbIdx > 1)
  /\ IF bbIdx <= Len(bbChunks) THEN
       LET c == bbChunks[bbIdx]
           endCl == IsLastChunkOfCluster(bbChunks, bbIdx)
       IN /\ bbKnownEnd' = IF endCl THEN "true" ELSE "false"
          /\ bbLastFee' = c.fee
          /\ bbLastSize' = c.sz
          /\ bbHasLast' = TRUE
     ELSE
       /\ bbKnownEnd' = bbKnownEnd
       /\ bbLastFee' = bbLastFee
       /\ bbLastSize' = bbLastSize
       /\ bbHasLast' = bbHasLast
  /\ lastOp' = LinkOp("none", 0, 0)
  /\ ResetStepObs
  /\ steps' = steps + 1
  /\ UNCHANGED <<nextTx, refAlive, txFee, stgFee, txSize, main, haveStaging, stg, stgPulled,
                 stgSnap, stgSnapTouched, bbActive, bbChunks, bbIdx, bbExcluded, bbSkipped,
                 bbIncluded, bbSkipLeak, trimViol, didDoWorkFalse, abortOk, commitOk>>

ActBBInclude ==
  /\ steps < MaxSteps
  /\ bbActive
  /\ ~IsStagingWorkMode
  /\ bbIdx <= Len(bbChunks)
  /\ (bbHasLast \/ ~IsBBSkipBugMode)
  /\ LET c == bbChunks[bbIdx]
         nIdx == BBAdvance(bbChunks, bbIdx + 1, bbExcluded)
     IN /\ bbIncluded' = bbIncluded \cup c.set
        /\ bbIdx' = nIdx
        /\ bbKnownEnd' = "false"
        /\ bbLastFee' = c.fee
        /\ bbLastSize' = c.sz
        /\ bbHasLast' = TRUE
  /\ lastOp' = LinkOp("none", 0, 0)
  /\ ResetStepObs
  /\ steps' = steps + 1
  /\ UNCHANGED <<nextTx, refAlive, txFee, stgFee, txSize, main, haveStaging, stg, stgPulled,
                 stgSnap, stgSnapTouched, bbActive, bbChunks, bbExcluded, bbSkipped,
                 bbSkipLeak, trimViol, didDoWorkFalse, abortOk, commitOk>>

ActBBSkip ==
  /\ steps < MaxSteps
  /\ bbActive
  /\ ~IsStagingWorkMode
  /\ bbIdx <= Len(bbChunks)
  /\ (bbHasLast \/ IsBBSkipBugMode)
  /\ LET c == bbChunks[bbIdx]
         bugTriggers == bbKnownEnd = "uninit" /\ ~FixSkipUninit
         doExclude == IF Mut = "bb_skip_no_exclude" THEN FALSE
                      ELSE IF bugTriggers THEN FALSE
                      ELSE bbKnownEnd # "true"
         nExcl == IF doExclude THEN bbExcluded \cup {c.cid} ELSE bbExcluded
         nIdx == BBAdvance(bbChunks, bbIdx + 1, nExcl)
         hasLater == \E j \in (bbIdx + 1)..Len(bbChunks) : bbChunks[j].cid = c.cid
         leaked == hasLater /\ ~doExclude
     IN /\ bbExcluded' = nExcl
        /\ bbSkipped' = TRUE
        /\ bbIdx' = nIdx
        /\ bbKnownEnd' = "false"
        /\ bbSkipLeak' = (bbSkipLeak \/ leaked)
  /\ lastOp' = LinkOp("none", 0, 0)
  /\ ResetStepObs
  /\ steps' = steps + 1
  /\ UNCHANGED <<nextTx, refAlive, txFee, stgFee, txSize, main, haveStaging, stg, stgPulled,
                 stgSnap, stgSnapTouched, bbActive, bbChunks, bbIncluded,
                 bbLastFee, bbLastSize, bbHasLast, trimViol, didDoWorkFalse, abortOk, commitOk>>

ActBBClose ==
  /\ steps < MaxSteps
  /\ bbActive
  /\ ~IsBBSkipBugMode
  /\ bbActive' = FALSE
  /\ bbChunks' = <<>>
  /\ bbIdx' = 1
  /\ bbExcluded' = {}
  /\ bbSkipped' = FALSE
  /\ bbIncluded' = {}
  /\ bbKnownEnd' = "false"
  /\ bbLastFee' = 0
  /\ bbLastSize' = 0
  /\ bbHasLast' = FALSE
  /\ bbSkipLeak' = FALSE
  /\ lastOp' = LinkOp("none", 0, 0)
  /\ ResetStepObs
  /\ steps' = steps + 1
  /\ UNCHANGED <<nextTx, refAlive, txFee, stgFee, txSize, main, haveStaging, stg, stgPulled,
                 stgSnap, stgSnapTouched, trimViol, didDoWorkFalse, abortOk, commitOk>>

ActQuery ==
  /\ steps < MaxSteps
  /\ ~IsBBSkipBugMode
  /\ ~IsStagingWorkMode
  /\ (~IsReorderMode \/ nextTx = MaxTx + 1)
  /\ (~IsTrimCycleMode \/ (nextTx = 7 /\ main.depsToAdd = {<<1, 2>>, <<1, 3>>, <<4, 5>>, <<4, 6>>} /\ 1 \notin main.anc[2]))
  /\ LET mOv == EvalOversized(main, txSize)
         sr == IF haveStaging THEN ApplyStgRem(mOv.level, stg, stgPulled)
               ELSE [main |-> mOv.level, stg |-> stg, pulled |-> stgPulled]
         sOv == IF haveStaging THEN EvalOversized(sr.stg, txSize) ELSE [val |-> FALSE, level |-> stg]
         sd == IF haveStaging /\ ~sOv.val THEN ApplyStgDeps(sr.main, sOv.level, sr.pulled, txSize)
               ELSE [main |-> sr.main, stg |-> sOv.level, pulled |-> sr.pulled]
         p1 == sd.pulled
         s1 == IF haveStaging THEN
                 IF ~sOv.val THEN [sd.stg EXCEPT !.nonOpt = {}] ELSE sd.stg
               ELSE stg
         mA == IF haveStaging /\ ~sOv.val THEN
                 [sd.main EXCEPT !.nonOpt = sd.main.nonOpt \ (sd.stg.txs \ p1)]
               ELSE sd.main
         m1 == IF ~mOv.val THEN [ApplyDeps(mA, txSize) EXCEPT !.nonOpt = {}] ELSE ApplyRem(mA)
         t1 == IF haveStaging THEN s1 ELSE m1
         tOver == IF haveStaging THEN sOv.val ELSE mOv.val
         mEg == EffectiveGraph(m1)
         tEg == EffectiveGraph(t1)
         distMain == IF ~mOv.val THEN CountDistinct(m1) ELSE 0
         distTop == IF ~tOver THEN CountDistinct(t1) ELSE 0
         canDiag == haveStaging /\ ~mOv.val /\ ~sOv.val
         mDiag == IF canDiag THEN ComputeDiagram(m1, txFee, txSize) ELSE <<>>
         sDiag == IF canDiag THEN ComputeDiagram(s1, stgFee, txSize) ELSE <<>>
         rawCmp == IF canDiag THEN CompareDiag(mDiag, sDiag) ELSE "eq"
         dCmp == IF Mut = "diag_cmp_flip" THEN FlipDiagCmp(rawCmp) ELSE rawCmp
         worst == IF ~mOv.val THEN ComputeWorstChunk(m1, txFee, txSize) ELSE [txs |-> <<>>, fee |-> 0, sz |-> 0]
         q == [
           valid |-> TRUE,
           mainCount |-> Cardinality(mEg.txs),
           topCount |-> Cardinality(tEg.txs),
           mainOver |-> mOv.val,
           topOver |-> tOver,
           distinctMain |-> distMain,
           distinctTop |-> distTop,
           memZero |-> (Cardinality(mEg.txs) = 0),
           diagValid |-> canDiag,
           diagCmp |-> dCmp,
           mainDiag |-> mDiag,
           stgDiag |-> sDiag,
           worstTxs |-> worst.txs,
           worstFee |-> worst.fee,
           worstSize |-> worst.sz,
           mainDesc |-> QDesc(mEg, mOv.val),
           topDesc |-> QDesc(tEg, tOver),
           mainAncU |-> QAncU(mEg, mOv.val),
           mainDescU |-> QDescU(mEg, mOv.val),
           topAncU |-> QAncU(tEg, tOver),
           topDescU |-> QDescU(tEg, tOver),
           mainLin |-> QLin(mEg, mOv.val, txFee, txSize),
           topLin |-> QLin(tEg, tOver, IF haveStaging THEN stgFee ELSE txFee, txSize),
           mainChunk |-> QChunk(m1, mOv.val, txFee, txSize)
         ]
     IN /\ main' = m1
        /\ stg' = s1
        /\ stgPulled' = p1
        /\ lastQuery' = q
  /\ lastOp' = LinkOp("none", 0, 0)
  /\ lastTrimmed' = {}
  /\ lastDoWorkRet' = FALSE
  /\ didCommit' = FALSE
  /\ didAbort' = FALSE
  /\ steps' = steps + 1
  /\ UNCHANGED <<nextTx, refAlive, txFee, stgFee, txSize, haveStaging, stgSnap,
                 stgSnapTouched, bbActive, bbChunks, bbIdx, bbExcluded, bbSkipped,
                 bbIncluded, bbKnownEnd, bbLastFee, bbLastSize, bbHasLast,
                 bbSkipLeak, trimViol, didDoWorkFalse, abortOk, commitOk>>

Next ==
  \/ \E f \in AddFeeDomain, s \in AddSizeDomain : ActAddTx(f, s)
  \/ \E p \in TX, c \in TX : ActAddDep(p, c)
  \/ \E t \in TX : ActRemoveTx(t)
  \/ \E t \in TX : ActDestroyRef(t)
  \/ \E t \in TX, f \in SetFeeChoices : ActSetFee(t, f)
  \/ ActStartStaging
  \/ ActCommitStaging
  \/ ActAbortStaging
  \/ ActTrim
  \/ \E highBudget \in {FALSE, TRUE} : ActDoWork(highBudget)
  \/ ActBBOpen
  \/ ActBBGetChunk
  \/ ActBBInclude
  \/ ActBBSkip
  \/ ActBBClose
  \/ ActQuery

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ nextTx \in 1..(MaxTx + 1)
  /\ refAlive \subseteq TX
  /\ main.txs \subseteq TX
  /\ stg.txs \subseteq TX
  /\ stgPulled \subseteq TX
  /\ main.oversized \in {"unknown", "true", "false"}
  /\ stg.oversized \in {"unknown", "true", "false"}
  /\ haveStaging \in BOOLEAN
  /\ bbActive \in BOOLEAN
  /\ bbKnownEnd \in {"uninit", "false", "true"}
  /\ (~TrackLink => lastOp = "none")
  /\ steps \in 0..MaxSteps

AcyclicInv ==
  LET mEg == EffectiveGraph(main)
      sEg == EffectiveGraph(stg)
  IN /\ IsAcyclic(mEg.txs, mEg.anc)
     /\ (~haveStaging \/ IsAcyclic(sEg.txs, sEg.anc))

OversizedExactInv ==
  /\ (main.oversized # "unknown" /\ ~(haveStaging /\ main.oversized = "true" /\ (main.toRemove # {} \/ stgSnapTouched # {})) =>
        ((main.oversized = "true") = TrueIsOversized(main, txSize)))
  /\ (haveStaging /\ stg.oversized # "unknown" =>
        ((stg.oversized = "true") = TrueIsOversized(stg, txSize)))

StagingIsolationInv ==
  haveStaging =>
    LET snapEg == EffectiveGraph(stgSnap)
        curEg == EffectiveGraph(main)
    IN /\ curEg.txs \subseteq snapEg.txs
       /\ \A t \in curEg.txs : curEg.anc[t] \subseteq snapEg.anc[t]

AbortRestoresMainInv == abortOk

CommitAppliesStagingInv == commitOk

TrimClearsOversizedInv == "clears" \notin trimViol

TrimClosedUnderDescInv == "desc" \notin trimViol

TrimOnlyOversizedClustersInv == "only_over" \notin trimViol

ChunksTopologicalInv ==
  ~TrueIsOversized(main, txSize) =>
    LET eg == EffectiveGraph(main)
        chks == ComputeAllChunks(main, txFee, txSize)
    IN \A i \in 1..Len(chks) :
         LET c == chks[i]
             prefix == UNION {chks[j].set : j \in 1..i}
         IN /\ c.set # {}
            /\ \A t \in c.set : eg.anc[t] \subseteq prefix
            /\ \A t \in c.set : c.set \subseteq CompOf(c.set, eg.anc, t)

ChunksMonotoneFeerateInv ==
  ~TrueIsOversized(main, txSize) =>
    LET chks == ComputeAllChunks(main, txFee, txSize)
    IN \A i \in 1..(Len(chks) - 1) :
         FRGe(chks[i].fee, chks[i].sz, chks[i + 1].fee, chks[i + 1].sz)

CompareMainTotalOrderInv ==
  ~TrueIsOversized(main, txSize) =>
    LET eg == EffectiveGraph(main)
        ord == ComputeMainOrder(main, txFee, txSize)
        chks == ComputeAllChunks(main, txFee, txSize)
    IN /\ Len(ord) = Cardinality(eg.txs)
       /\ SeqToSet(ord) = eg.txs
       /\ \A i \in 1..Len(ord) :
            \A j \in (i + 1)..Len(ord) :
              ord[j] \notin eg.anc[ord[i]]
       /\ \A i \in 1..(Len(chks) - 1) :
            LET c1 == chks[i]
                c2 == chks[i + 1]
            IN /\ FRGe(c1.fee, c1.sz, c2.fee, c2.sz)
               /\ (FREq(c1.fee, c1.sz, c2.fee, c2.sz) =>
                     (c1.eqPref < c2.eqPref \/ (c1.eqPref = c2.eqPref /\ c1.maxFb < c2.maxFb)))

WorstChunkMatchesLastInv ==
  ~TrueIsOversized(main, txSize) =>
    LET eg == EffectiveGraph(main)
        chks == ComputeAllChunks(main, txFee, txSize)
        w == ComputeWorstChunk(main, txFee, txSize)
    IN IF Len(chks) = 0 THEN w.txs = <<>> /\ w.fee = 0 /\ w.sz = 0
       ELSE
         LET last == chks[Len(chks)]
         IN /\ w.txs = RevSeq(last.txs)
            /\ w.fee = last.fee
            /\ w.sz = last.sz
            /\ \A i \in 1..Len(w.txs) :
                 \A j \in (i + 1)..Len(w.txs) :
                   w.txs[i] \notin eg.anc[w.txs[j]]
            /\ \A t \in SeqToSet(w.txs) :
                 DescOf(eg.txs, eg.anc, t) \subseteq SeqToSet(w.txs)

MainChunkFeerateMatchesSumInv ==
  ~TrueIsOversized(main, txSize) =>
    LET chks == ComputeAllChunks(main, txFee, txSize)
    IN \A i \in 1..Len(chks) :
         /\ chks[i].fee = SumFee(chks[i].set, txFee)
         /\ chks[i].sz = SumSize(chks[i].set, txSize)

BBTopologicalInv ==
  bbActive =>
    LET eg == EffectiveGraph(main)
    IN \A t \in bbIncluded : eg.anc[t] \subseteq bbIncluded

BBMonotoneFeerateInv ==
  bbActive /\ bbHasLast /\ bbIdx <= Len(bbChunks) =>
    FRGe(bbLastFee, bbLastSize, bbChunks[bbIdx].fee, bbChunks[bbIdx].sz)

BBSkipExcludesClusterInv ==
  ~bbSkipLeak

BBCompleteIfNoSkipInv ==
  bbActive /\ bbIdx > Len(bbChunks) /\ ~bbSkipped =>
    bbIncluded = EffectiveGraph(main).txs

DiagramsConsistentInv ==
  haveStaging /\ ~TrueIsOversized(main, txSize) /\ ~TrueIsOversized(stg, txSize) =>
    LET mEg == EffectiveGraph(main)
        sEg == EffectiveGraph(stg)
        md == ComputeDiagram(main, txFee, txSize)
        sd == ComputeDiagram(stg, stgFee, txSize)
    IN /\ (\A i \in 1..(Len(md) - 1) : FRGe(md[i].fee, md[i].sz, md[i + 1].fee, md[i + 1].sz))
       /\ (\A i \in 1..(Len(sd) - 1) : FRGe(sd[i].fee, sd[i].sz, sd[i + 1].fee, sd[i + 1].sz))
       /\ (SumDiagFee(sd, 1) - SumDiagFee(md, 1) = SumFee(sEg.txs, stgFee) - SumFee(mEg.txs, txFee))
       /\ (SumDiagSize(sd, 1) - SumDiagSize(md, 1) = SumSize(sEg.txs, txSize) - SumSize(mEg.txs, txSize))

CountDistinctExactInv ==
  LET mEg == EffectiveGraph(main)
      tEg == EffectiveGraph(TopLevel)
  IN /\ (~TrueIsOversized(main, txSize) => CountDistinct(main) = Cardinality(Components(mEg.txs, mEg.anc)))
     /\ (~TrueIsOversized(TopLevel, txSize) => CountDistinct(TopLevel) = Cardinality(Components(tEg.txs, tEg.anc)))

DoWorkConvergesInv ==
  LET sNeeds == haveStaging /\ stg.oversized # "true" /\ stg.nonOpt # {}
      mNeeds == ~bbActive /\ main.oversized # "true" /\ main.nonOpt # {}
  IN lastDoWorkRet => ~(sNeeds \/ mNeeds)

SetFeeSyncInv ==
  haveStaging => \A t \in stg.txs : stgFee[t] = txFee[t]

DiagCmpToInt(c) ==
  CASE c = "gt" -> 1
    [] c = "eq" -> 0
    [] c = "lt" -> -1
    [] OTHER -> 2

CL(U, tf, ts, cc, opt, cmp) == INSTANCE ClusterLinearize_If WITH
  MaxTx <- MaxTx,
  FeeDomain <- AddFeeDomain,
  SizeDomain <- AddSizeDomain,
  absUsed <- {t - 1 : t \in U},
  absTotalFee <- tf,
  absTotalSize <- ts,
  absChunkCount <- cc,
  absOptimal <- opt,
  absLastCmp <- cmp

ClusterLinOk(C, anc, fee, sz, nonOpt) ==
  LET optChks == ClusterChunks(C, anc, fee, sz)
      optDiag == ChunksToDiag(optChks, 1, <<>>)
      preLin == OptChunksLin(C, anc, fee, sz, <<>>)
      preChks == ChunkLinRec(preLin, 1, fee, sz, <<>>)
      preDiag == ChunksToDiag(preChks, 1, <<>>)
      baseLin == OrderChunkTxs(C, anc, fee, sz, <<>>)
      baseChks == ChunkLinRec(baseLin, 1, fee, sz, <<>>)
      baseDiag == ChunksToDiag(baseChks, 1, <<>>)
      cmpBase == DiagCmpToInt(CompareDiag(optDiag, baseDiag))
      cmpPre == DiagCmpToInt(CompareDiag(optDiag, preDiag))
      tf == SumDiagFee(optChks, 1)
      ts == SumDiagSize(optChks, 1)
      cc == Len(optChks)
      opt == (C \cap nonOpt = {})
  IN /\ CL(C, tf, ts, cc, opt, cmpBase)!AbsTotalsConsistent
     /\ CL(C, tf, ts, cc, opt, cmpBase)!IsDiagNonDegrading(cmpBase)
     /\ CL(C, tf, ts, cc, opt, cmpPre)!IsDiagNonDegrading(cmpPre)
     /\ tf = SumFee(C, fee)
     /\ ts = SumSize(C, sz)
     /\ cc \in 1..Cardinality(C)

LevelClusterLinearizeOk(L, fee) ==
  ~TrueIsOversized(L, txSize) =>
    LET eg == EffectiveGraph(L)
    IN IF eg.txs = {} THEN
         CL({}, 0, 0, 0, TRUE, 0)!AbsTotalsConsistent
       ELSE
         \A C \in Components(eg.txs, eg.anc) :
           ClusterLinOk(C, eg.anc, fee, txSize, L.nonOpt)

ClusterLinearizeInv ==
  /\ LevelClusterLinearizeOk(main, txFee)
  /\ (haveStaging => LevelClusterLinearizeOk(stg, stgFee))

WNoMultiChunkCluster ==
  TrueIsOversized(main, txSize) \/
  ~(\E c \in Components(EffectiveGraph(main).txs, EffectiveGraph(main).anc) :
      Len(ClusterChunks(c, EffectiveGraph(main).anc, txFee, txSize)) >= 2)

WNoCpfpMergedChunk ==
  TrueIsOversized(main, txSize) \/
  ~(\E i \in 1..Len(ComputeAllChunks(main, txFee, txSize)) :
      Cardinality(ComputeAllChunks(main, txFee, txSize)[i].set) >= 2)

WNoNegativeFeeTx ==
  ~(\E t \in EffectiveGraph(main).txs : txFee[t] < 0)

WNoStagingCommit == ~didCommit
WNoStagingAbort == ~didAbort
WNoStagingDiag ==
  ~(haveStaging /\ ~TrueIsOversized(main, txSize) /\ ~TrueIsOversized(stg, txSize) /\
    ComputeDiagram(main, txFee, txSize) # ComputeDiagram(stg, stgFee, txSize))
WNoOverByCount ==
  ~(\E C \in Components(EffectiveGraph(TopLevel).txs, EffectiveGraph(TopLevel).anc) :
      Cardinality(C) > MaxClusterCount)
WNoOverBySize ==
  ~(\E C \in Components(EffectiveGraph(TopLevel).txs, EffectiveGraph(TopLevel).anc) :
      SumSize(C, txSize) > MaxClusterSize)
WNoTrimRemoved == lastTrimmed = {}
WNoTrimInStaging == ~(haveStaging /\ lastTrimmed # {})
WNoBBComplete == ~(bbActive /\ bbIdx > Len(bbChunks) /\ ~bbSkipped /\ Cardinality(bbIncluded) >= 2)
WNoBBSkipCluster ==
  ~(bbActive /\ \E cid \in bbExcluded :
      \E i \in 1..Len(bbChunks) : \E j \in (i + 1)..Len(bbChunks) :
        bbChunks[i].cid = cid /\ bbChunks[j].cid = cid /\
        (bbChunks[i].set \cap bbIncluded) = {} /\ (bbChunks[j].set \cap bbIncluded) = {})
WNoDoWorkBoth == ~(didDoWorkFalse /\ lastDoWorkRet)
WNoRefDestroyInStg == stgSnapTouched = {}
WNoLazyReorderDrop ==
  ~(\E t \in TopLevel.toRemove : \E d \in TopLevel.depsToAdd : d[1] = t \/ d[2] = t)

====
