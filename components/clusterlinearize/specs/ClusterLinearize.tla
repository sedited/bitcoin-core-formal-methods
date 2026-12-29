---- MODULE ClusterLinearize ----
EXTENDS Integers, Sequences, FiniteSets, Util, FeeFrac

CONSTANTS
    MaxTx,
    FeeDomain,
    SizeDomain,
    Mut,
    TrackLink

VARIABLES
    used,
    fee,
    sz,
    anc,
    desc,
    lin,
    chunks,
    isOpt,
    isPostLin,
    lastCmp,
    lastOp

vars == <<used, fee, sz, anc, desc, lin, chunks, isOpt, isPostLin, lastCmp, lastOp>>

TX == 0..(MaxTx - 1)

EmptyOp == [kind |-> "none", b |-> 0, ps |-> {}]

SetFee(S, f) == SumOf(S, f)

SetSize(S, s) == SumOf(S, s)

FirstUnused(U) ==
    CHOOSE i \in TX \ U : \A j \in TX \ U : i <= j

RECURSIVE ChunkPush(_, _, _)
ChunkPush(st, f1, s1) ==
    IF Mut = "chunk_no_merge" THEN
        Append(st, [fee |-> f1, size |-> s1])
    ELSE IF st = <<>> THEN
        <<[fee |-> f1, size |-> s1]>>
    ELSE
        LET bk == st[Len(st)]
            doMerge ==
                IF Mut = "chunk_merge_equal" THEN
                    FRGe(f1, s1, bk.fee, bk.size)
                ELSE
                    FRGt(f1, s1, bk.fee, bk.size)
        IN IF doMerge THEN
               ChunkPush(SubSeq(st, 1, Len(st) - 1), f1 + bk.fee, s1 + bk.size)
           ELSE
               Append(st, [fee |-> f1, size |-> s1])

RECURSIVE ChunkLinRec(_, _, _, _, _)
ChunkLinRec(seq, i, f, s, acc) ==
    IF i > Len(seq) THEN acc
    ELSE ChunkLinRec(seq, i + 1, f, s, ChunkPush(acc, f[seq[i]], s[seq[i]]))

ChunkLin(seq, f, s) == ChunkLinRec(seq, 1, f, s, <<>>)

RECURSIVE ChunkInfoPush(_, _, _, _)
ChunkInfoPush(st, txSet, f1, s1) ==
    IF st = <<>> THEN
        <<[txs |-> txSet, fee |-> f1, size |-> s1]>>
    ELSE
        LET bk == st[Len(st)]
        IN IF FRGt(f1, s1, bk.fee, bk.size) THEN
               ChunkInfoPush(SubSeq(st, 1, Len(st) - 1), bk.txs \cup txSet, f1 + bk.fee, s1 + bk.size)
           ELSE
               Append(st, [txs |-> txSet, fee |-> f1, size |-> s1])

RECURSIVE ChunkInfoRec(_, _, _, _, _)
ChunkInfoRec(seq, i, f, s, acc) ==
    IF i > Len(seq) THEN acc
    ELSE ChunkInfoRec(seq, i + 1, f, s, ChunkInfoPush(acc, {seq[i]}, f[seq[i]], s[seq[i]]))

ChunkInfo(seq, f, s) == ChunkInfoRec(seq, 1, f, s, <<>>)

RECURSIVE AppendTopoRec(_, _, _)
AppendTopoRec(rem, a, acc) ==
    IF rem = {} THEN acc
    ELSE LET best == CHOOSE x \in rem :
                         \A y \in rem :
                             Cardinality(a[x]) < Cardinality(a[y])
                             \/ (Cardinality(a[x]) = Cardinality(a[y]) /\ x <= y)
         IN AppendTopoRec(rem \ {best}, a, Append(acc, best))

AppendTopo(U, a) == AppendTopoRec(U, a, <<>>)

RECURSIVE DropAllRec(_, _, _, _)
DropAllRec(seq, D, i, acc) ==
    IF i > Len(seq) THEN acc
    ELSE DropAllRec(seq, D, i + 1, IF seq[i] \in D THEN acc ELSE Append(acc, seq[i]))

DropAll(seq, D) == DropAllRec(seq, D, 1, <<>>)

RECURSIVE RevSeqRec(_, _, _)
RevSeqRec(seq, i, acc) ==
    IF i < 1 THEN acc
    ELSE RevSeqRec(seq, i - 1, Append(acc, seq[i]))

RevSeq(seq) == RevSeqRec(seq, Len(seq), <<>>)

RECURSIVE ConcatGroups(_, _)
ConcatGroups(gs, i) ==
    IF i > Len(gs) THEN <<>>
    ELSE gs[i].txs \o ConcatGroups(gs, i + 1)

RECURSIVE BubbleGroup(_, _)
BubbleGroup(gs, cur) ==
    IF gs = <<>> THEN <<cur>>
    ELSE LET prev == gs[Len(gs)]
             rest == SubSeq(gs, 1, Len(gs) - 1)
         IN IF FRGt(cur.fee, cur.size, prev.fee, prev.size) THEN
                IF cur.deps \cap prev.set # {} THEN
                    BubbleGroup(rest, [
                        txs |-> prev.txs \o cur.txs,
                        set |-> prev.set \cup cur.set,
                        deps |-> prev.deps \cup cur.deps,
                        fee |-> prev.fee + cur.fee,
                        size |-> prev.size + cur.size
                    ])
                ELSE
                    Append(BubbleGroup(rest, cur), prev)
            ELSE
                Append(gs, cur)

RECURSIVE PostLinPassRec(_, _, _, _, _, _, _, _)
PostLinPassRec(seq, i, isRev, a, d, f, s, gs) ==
    IF i > Len(seq) THEN
        IF isRev THEN RevSeq(ConcatGroups(gs, 1)) ELSE ConcatGroups(gs, 1)
    ELSE
        LET idx == IF isRev THEN seq[Len(seq) + 1 - i] ELSE seq[i]
            g == [
                txs |-> <<idx>>,
                set |-> {idx},
                deps |-> IF isRev THEN d[idx] ELSE a[idx],
                fee |-> IF isRev THEN -f[idx] ELSE f[idx],
                size |-> s[idx]
            ]
        IN PostLinPassRec(seq, i + 1, isRev, a, d, f, s, BubbleGroup(gs, g))

PostLin(seq, a, d, f, s) ==
    LET afterRev == IF Mut = "postlin_skip_rev" THEN seq
                    ELSE PostLinPassRec(seq, 1, TRUE, a, d, f, s, <<>>)
    IN PostLinPassRec(afterRev, 1, FALSE, a, d, f, s, <<>>)

RECURSIVE CmpLoop(_, _, _, _, _, _, _, _, _, _)
CmpLoop(c0, c1, i0, i1, af0, as0, af1, as1, b0, b1) ==
    LET d0 == i0 > Len(c0)
        d1 == i1 > Len(c1)
    IN IF d0 /\ d1 THEN
           IF b0 /\ b1 THEN 2
           ELSE IF b0 THEN IF Mut = "cmp_ignore_strict" THEN 0 ELSE 1
           ELSE IF b1 THEN -1
           ELSE 0
       ELSE
           LET nf0 == IF d0 THEN af0 ELSE af0 + c0[i0].fee
               ns0 == IF d0 THEN as0 ELSE as0 + c0[i0].size
               nf1 == IF d1 THEN af1 ELSE af1 + c1[i1].fee
               ns1 == IF d1 THEN as1 ELSE as1 + c1[i1].size
               unproc == IF d0 \/ d1 THEN (IF d0 THEN 1 ELSE 0)
                         ELSE (IF ns0 > ns1 THEN 1 ELSE 0)
               pf == IF unproc = 0 THEN nf0 ELSE nf1
               ps == IF unproc = 0 THEN ns0 ELSE ns1
               af == IF unproc = 0 THEN af1 ELSE af0
               as == IF unproc = 0 THEN as1 ELSE as0
               apf == pf - af
               aps == ps - as
               cmp ==
                   IF d0 \/ d1 THEN
                       IF apf > 0 THEN 1 ELSE IF apf < 0 THEN -1 ELSE 0
                   ELSE
                       LET bf == IF unproc = 0 THEN nf1 ELSE nf0
                           bs == IF unproc = 0 THEN ns1 ELSE ns0
                           abf == bf - af
                           abs == bs - as
                       IN IF FRGt(apf, aps, abf, abs) THEN 1
                          ELSE IF FRLt(apf, aps, abf, abs) THEN -1
                          ELSE 0
               sameSize == ~(d0 \/ d1) /\ ns0 = ns1
               nb0 == b0 \/ (IF unproc = 0 THEN cmp > 0 ELSE cmp < 0)
               nb1 == b1 \/ (IF unproc = 1 THEN cmp > 0 ELSE cmp < 0)
               ni0 == IF unproc = 0 \/ sameSize THEN i0 + 1 ELSE i0
               ni1 == IF unproc = 1 \/ sameSize THEN i1 + 1 ELSE i1
               naf0 == IF unproc = 0 \/ sameSize THEN nf0 ELSE af0
               nas0 == IF unproc = 0 \/ sameSize THEN ns0 ELSE as0
               naf1 == IF unproc = 1 \/ sameSize THEN nf1 ELSE af1
               nas1 == IF unproc = 1 \/ sameSize THEN ns1 ELSE as1
           IN IF nb0 /\ nb1 THEN 2
              ELSE CmpLoop(c0, c1, ni0, ni1, naf0, nas0, naf1, nas1, nb0, nb1)

CompareChunks(c0, c1) == CmpLoop(c0, c1, 1, 1, 0, 0, 0, 0, FALSE, FALSE)

IsAncClosedIn(S, R, a) ==
    \A x \in S : (a[x] \cap R) \subseteq S

TxBetter(x, y, f, s) ==
    \/ FRGt(f[x], s[x], f[y], s[y])
    \/ (FREq(f[x], s[x], f[y], s[y]) /\ s[x] < s[y])
    \/ (FREq(f[x], s[x], f[y], s[y]) /\ s[x] = s[y] /\ x < y)

RECURSIVE OrderChunkRec(_, _, _, _, _)
OrderChunkRec(rem, a, f, s, acc) ==
    IF rem = {} THEN acc
    ELSE LET ready == {x \in rem : (a[x] \cap rem) = {x}}
             best == CHOOSE x \in ready :
                         \A y \in ready : x = y \/ TxBetter(x, y, f, s)
         IN OrderChunkRec(rem \ {best}, a, f, s, Append(acc, best))

ChunkBetter(S1, S2, f, s) ==
    LET f1 == SetFee(S1, f)
        s1 == SetSize(S1, s)
        f2 == SetFee(S2, f)
        s2 == SetSize(S2, s)
    IN \/ FRGt(f1, s1, f2, s2)
       \/ (FREq(f1, s1, f2, s2) /\ s1 < s2)
       \/ (FREq(f1, s1, f2, s2) /\ s1 = s2 /\ MaxOf(S1) < MaxOf(S2))

RECURSIVE OptLinRec(_, _, _, _, _)
OptLinRec(rem, a, f, s, acc) ==
    IF rem = {} THEN acc
    ELSE LET cands == {S \in (SUBSET rem) \ {{}} : IsAncClosedIn(S, rem, a)}
             best == CHOOSE S \in cands :
                         \A T \in cands : S = T \/ ChunkBetter(S, T, f, s)
         IN OptLinRec(rem \ best, a, f, s, acc \o OrderChunkRec(best, a, f, s, <<>>))

OptLin(U, a, f, s) == OptLinRec(U, a, f, s, <<>>)

RECURSIVE ConnRec(_, _, _, _)
ConnRec(cur, todo, a, d) ==
    LET nxt == (UNION {(a[x] \cup d[x]) : x \in cur}) \cap todo
    IN IF nxt = cur THEN cur ELSE ConnRec(nxt, todo, a, d)

IsConnectedSub(S, a, d) ==
    IF S = {} THEN TRUE
    ELSE LET fst == CHOOSE x \in S : \A y \in S : x <= y
         IN ConnRec({fst}, S, a, d) = S

ReducedParents(i, a) ==
    LET ps == a[i] \ {i}
    IN {p \in ps : ~\E q \in ps \ {p} : p \in a[q]}

RECURSIVE ClosureIter(_, _, _)
ClosureIter(rel, U, k) ==
    IF k = 0 THEN rel
    ELSE ClosureIter([i \in TX |-> IF i \in U THEN rel[i] \cup (UNION {rel[j] : j \in rel[i] \cap U}) ELSE {}], U, k - 1)

DropDirectAnc(U, a) ==
    LET base == [i \in TX |-> IF i \in U THEN ({i} \cup (ReducedParents(i, a) \cap U)) ELSE {}]
    IN ClosureIter(base, U, MaxTx)

RECURSIVE PointLeDiagRec(_, _, _, _, _, _)
PointLeDiagRec(pf, ps, cs, i, af, as) ==
    IF ps = 0 THEN pf <= 0
    ELSE IF i > Len(cs) THEN pf <= af
    ELSE LET nf == af + cs[i].fee
             ns == as + cs[i].size
         IN IF ps <= ns THEN
                (pf - af) * (ns - as) <= (nf - af) * (ps - as)
            ELSE
                PointLeDiagRec(pf, ps, cs, i + 1, nf, ns)

PointLeDiag(pf, ps, cs) == PointLeDiagRec(pf, ps, cs, 1, 0, 0)

RECURSIVE SumChunkFee(_, _)
SumChunkFee(cs, i) == IF i > Len(cs) THEN 0 ELSE cs[i].fee + SumChunkFee(cs, i + 1)

RECURSIVE SumChunkSize(_, _)
SumChunkSize(cs, i) == IF i > Len(cs) THEN 0 ELSE cs[i].size + SumChunkSize(cs, i + 1)

Init ==
    /\ used = {}
    /\ fee = [i \in TX |-> 0]
    /\ sz = [i \in TX |-> 1]
    /\ anc = [i \in TX |-> {}]
    /\ desc = [i \in TX |-> {}]
    /\ lin = <<>>
    /\ chunks = <<>>
    /\ isOpt = TRUE
    /\ isPostLin = TRUE
    /\ lastCmp = 0
    /\ lastOp = EmptyOp

AddTx ==
    /\ Cardinality(used) < MaxTx
    /\ \E f \in FeeDomain, s \in SizeDomain :
        LET idx == FirstUnused(used)
            nUsed == used \cup {idx}
            nFee == [fee EXCEPT ![idx] = f]
            nSz == [sz EXCEPT ![idx] = s]
            nLin == Append(lin, idx)
        IN /\ used' = nUsed
           /\ fee' = nFee
           /\ sz' = nSz
           /\ anc' = [anc EXCEPT ![idx] = {idx}]
           /\ desc' = [desc EXCEPT ![idx] = {idx}]
           /\ lin' = nLin
           /\ chunks' = ChunkLin(nLin, nFee, nSz)
           /\ isOpt' = FALSE
           /\ isPostLin' = FALSE
           /\ lastCmp' = CompareChunks(ChunkLin(nLin, nFee, nSz), chunks)
           /\ lastOp' = EmptyOp

AddDep ==
    /\ \E P \in (SUBSET used) \ {{}}, c \in used :
        /\ (IF Mut = "allow_cycle" THEN TRUE ELSE \A p \in P : p = c \/ ~(c \in anc[p]))
        /\ LET parAnc == (UNION {anc[p] : p \in P \ anc[c]}) \ anc[c]
               chlDesc == desc[c]
               nAnc == [i \in TX |-> IF i \in chlDesc THEN anc[i] \cup parAnc ELSE anc[i]]
               nDesc == [i \in TX |-> IF i \in parAnc THEN desc[i] \cup chlDesc ELSE desc[i]]
               nLin == AppendTopo(used, nAnc)
           IN /\ anc' = nAnc
              /\ desc' = nDesc
              /\ lin' = nLin
              /\ chunks' = ChunkLin(nLin, fee, sz)
              /\ isOpt' = FALSE
              /\ isPostLin' = FALSE
              /\ lastCmp' = CompareChunks(ChunkLin(nLin, fee, sz), chunks)
              /\ lastOp' = IF TrackLink THEN [kind |-> "add_dep", b |-> c, ps |-> P] ELSE EmptyOp
              /\ UNCHANGED <<used, fee, sz>>

RemoveTx ==
    /\ \E D \in (SUBSET used) \ {{}} :
        LET nUsed == used \ D
            nFee == [i \in TX |-> IF i \in D THEN 0 ELSE fee[i]]
            nSz == [i \in TX |-> IF i \in D THEN 1 ELSE sz[i]]
            nAnc ==
                IF Mut = "remove_drops_grandparent" THEN
                    DropDirectAnc(nUsed, anc)
                ELSE
                    [i \in TX |-> IF i \in nUsed THEN anc[i] \cap nUsed ELSE {}]
            nDesc ==
                IF Mut = "remove_drops_grandparent" THEN
                    [i \in TX |-> IF i \in nUsed THEN {j \in nUsed : i \in nAnc[j]} ELSE {}]
                ELSE
                    [i \in TX |-> IF i \in nUsed THEN desc[i] \cap nUsed ELSE {}]
            nLin == DropAll(lin, D)
        IN /\ used' = nUsed
           /\ fee' = nFee
           /\ sz' = nSz
           /\ anc' = nAnc
           /\ desc' = nDesc
           /\ lin' = nLin
           /\ chunks' = ChunkLin(nLin, nFee, nSz)
           /\ isOpt' = FALSE
           /\ isPostLin' = FALSE
           /\ lastCmp' = CompareChunks(ChunkLin(nLin, nFee, nSz), chunks)
           /\ lastOp' = EmptyOp

RunPostLinearize ==
    /\ used # {}
    /\ ~isPostLin
    /\ LET nLin == PostLin(lin, anc, desc, fee, sz)
           nChunks == ChunkLin(nLin, fee, sz)
       IN /\ lin' = nLin
          /\ chunks' = nChunks
          /\ isOpt' = isOpt
          /\ isPostLin' = TRUE
          /\ lastCmp' = CompareChunks(nChunks, chunks)
          /\ lastOp' = EmptyOp
          /\ UNCHANGED <<used, fee, sz, anc, desc>>

RunLinearize ==
    /\ used # {}
    /\ ~isOpt
    /\ LET nLin == IF Mut = "lin_drop_opt" THEN lin ELSE OptLin(used, anc, fee, sz)
           nChunks == ChunkLin(nLin, fee, sz)
       IN /\ lin' = nLin
          /\ chunks' = nChunks
          /\ isOpt' = TRUE
          /\ isPostLin' = TRUE
          /\ lastCmp' = CompareChunks(nChunks, chunks)
          /\ lastOp' = EmptyOp
          /\ UNCHANGED <<used, fee, sz, anc, desc>>

Next ==
    \/ AddTx
    \/ AddDep
    \/ RemoveTx
    \/ RunPostLinearize
    \/ RunLinearize

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ used \subseteq TX
    /\ DOMAIN fee = TX
    /\ DOMAIN sz = TX
    /\ \A i \in used : fee[i] \in FeeDomain /\ sz[i] \in SizeDomain
    /\ \A i \in TX \ used : fee[i] = 0 /\ sz[i] = 1
    /\ DOMAIN anc = TX
    /\ DOMAIN desc = TX
    /\ \A i \in TX : anc[i] \subseteq used /\ desc[i] \subseteq used
    /\ isOpt \in BOOLEAN
    /\ isPostLin \in BOOLEAN
    /\ lastCmp \in {-1, 0, 1, 2}

GraphAcyclic ==
    \A i \in used : (anc[i] \cap desc[i]) = {i}

AncDescDual ==
    \A i \in used, j \in used : (j \in anc[i]) <=> (i \in desc[j])

AncTransitive ==
    \A i \in used, j \in used, k \in used : (j \in anc[i] /\ k \in anc[j]) => (k \in anc[i])

LinTopological ==
    /\ Len(lin) = Cardinality(used)
    /\ Range(lin) = used
    /\ \A i \in 1..Len(lin), j \in 1..Len(lin) :
        (lin[j] \in anc[lin[i]]) => (j <= i)

ChunksCoverAndMonotonic ==
    /\ SumChunkFee(chunks, 1) = SetFee(used, fee)
    /\ SumChunkSize(chunks, 1) = SetSize(used, sz)
    /\ \A k \in 1..(Len(chunks) - 1) :
        FRGe(chunks[k].fee, chunks[k].size, chunks[k + 1].fee, chunks[k + 1].size)

DiagMonotonic ==
    isPostLin => lastCmp \in {0, 1}

PostLinChunksConnected ==
    isPostLin =>
        LET ci == ChunkInfo(lin, fee, sz)
        IN \A k \in 1..Len(ci) : IsConnectedSub(ci[k].txs, anc, desc)

PostLinTreeOptimal ==
    (isPostLin /\ ((\A i \in used : Cardinality(ReducedParents(i, anc)) <= 1)
                   \/ (\A i \in used : Cardinality({j \in used : i \in ReducedParents(j, anc)}) <= 1))) =>
        \A S \in (SUBSET used) \ {{}} :
            IsAncClosedIn(S, used, anc) => PointLeDiag(SetFee(S, fee), SetSize(S, sz), chunks)

OptimalAfterLinearize ==
    isOpt =>
        /\ \A S \in (SUBSET used) \ {{}} :
            IsAncClosedIn(S, used, anc) => PointLeDiag(SetFee(S, fee), SetSize(S, sz), chunks)
        /\ LET ci == ChunkInfo(lin, fee, sz)
           IN \A k \in 1..Len(ci) : IsConnectedSub(ci[k].txs, anc, desc)

WNoStrictImprovement ==
    ~(isOpt /\ lastCmp = 1)

WNoPostLinImprovement ==
    ~(isPostLin /\ ~isOpt /\ lastCmp = 1)

WNoGrandparentPreserved ==
    ~(\E m \in TX : m \notin used /\ (\E z \in used : m < z) /\ (\E x \in used, y \in used : x # y /\ x \in anc[y]))

====
