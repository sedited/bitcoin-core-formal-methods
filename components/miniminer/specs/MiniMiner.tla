---- MODULE MiniMiner ----
EXTENDS Integers, Sequences, FiniteSets, Util, FeeFrac

CONSTANTS
    MaxTx,
    FeeDomain,
    SizeDomain,
    TargetRates,
    GraphMode,
    AllowSpent,
    AllowMissing,
    AllowClusterLimit,
    AllowManual,
    AllowedModes,
    FixTotalBump,
    Mut

ASSUME MaxTx \in Nat /\ MaxTx >= 1
ASSUME GraphMode \in {"dag", "diamond"}
ASSUME AllowSpent \in BOOLEAN /\ AllowMissing \in BOOLEAN /\ AllowClusterLimit \in BOOLEAN /\ AllowManual \in BOOLEAN
ASSUME FixTotalBump \in BOOLEAN
ASSUME AllowedModes \subseteq {"template", "linearize", "bump", "total_bump"}
ASSUME Mut \in {
    "none",
    "sort_anc_only",
    "bump_anc_only",
    "no_replace_desc",
    "double_deduct",
    "ignore_not_ready",
    "wrong_tiebreak",
    "skip_delete",
    "stall_finish"
}

TX == 1..MaxTx

VARIABLES
    mp,
    fee,
    sz,
    parents,
    clusterOverLimit,
    phase,
    ctorKind,
    ready,
    mode,
    hasTarget,
    targetRate,
    reqOps,
    reqTxsInit,
    reqTxs,
    toBeReplaced,
    initEntries,
    rem,
    ancFee,
    ancSz,
    descCache,
    inBlock,
    totalFees,
    totalVsize,
    incOrder,
    seqNum,
    bumpFees,
    hasTotalBump,
    totalBump,
    rechecked,
    recheckEmpty

vars == <<
    mp, fee, sz, parents, clusterOverLimit,
    phase, ctorKind, ready, mode, hasTarget, targetRate,
    reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
    rem, ancFee, ancSz, descCache,
    inBlock, totalFees, totalVsize, incOrder, seqNum,
    bumpFees, hasTotalBump, totalBump, rechecked, recheckEmpty
>>

CeilDiv(a, b) == (a + b - 1) \div b

FeeForRate(perK, vsz) == CeilDiv(perK * vsz, 1000)

RECURSIVE AncClo(_, _, _)
AncClo(R, S, par) ==
    LET nxt == R \cup {p \in S : \E r \in R : p \in par[r]}
    IN IF nxt = R THEN R ELSE AncClo(nxt, S, par)

RECURSIVE DescClo(_, _, _)
DescClo(R, S, par) ==
    LET nxt == R \cup {c \in S : \E r \in R : r \in par[c]}
    IN IF nxt = R THEN R ELSE DescClo(nxt, S, par)

RECURSIVE ClusterClo(_, _, _)
ClusterClo(R, S, par) ==
    LET nxt == R \cup {u \in S : \E r \in R : u \in par[r] \/ r \in par[u]}
    IN IF nxt = R THEN R ELSE ClusterClo(nxt, S, par)

RatioNegLt(a, b) ==
    FRLt(a[1], a[2], b[1], b[2]) \/ (FREq(a[1], a[2], b[1], b[2]) /\ a[2] > b[2])

RatioNegGt(a, b) ==
    FRGt(a[1], a[2], b[1], b[2]) \/ (FREq(a[1], a[2], b[1], b[2]) /\ a[2] < b[2])

EntryScore(t) ==
    LET sf == <<fee[t], sz[t]>>
        af == <<ancFee[t], ancSz[t]>>
    IN IF Mut = "sort_anc_only" THEN af
       ELSE IF RatioNegLt(sf, af) THEN sf ELSE af

BetterEntry(a, b) ==
    LET sa == EntryScore(a)
        sb == EntryScore(b)
    IN IF Mut = "wrong_tiebreak"
       THEN FRGt(sa[1], sa[2], sb[1], sb[2])
            \/ (FREq(sa[1], sa[2], sb[1], sb[2]) /\ (sa[2] > sb[2] \/ (sa[2] = sb[2] /\ a > b)))
       ELSE IF sa # sb THEN RatioNegGt(sa, sb) ELSE a < b

BestEntry == CHOOSE x \in rem : \A y \in rem \ {x} : BetterEntry(x, y)

UnspentOpSets ==
    (SUBSET {<<t, 0>> : t \in mp}) \ {{}}

MissingOpSets ==
    IF AllowMissing
    THEN {{<<0, 0>>}} \cup {{<<0, 0>>, <<t, 0>>} : t \in mp}
    ELSE {}

SpentOpSets ==
    IF AllowSpent
    THEN UNION {
        {{<<p, c>>}, {<<p, c>>, <<p, 0>>}, {<<p, c>>, <<c, 0>>}}
        : <<p, c>> \in {x \in mp \X mp : x[1] \in parents[x[2]]}
    }
    ELSE {}

ReqOpSets == UnspentOpSets \cup MissingOpSets \cup SpentOpSets

Init ==
    /\ mp = {}
    /\ fee = [t \in TX |-> 0]
    /\ sz = [t \in TX |-> 0]
    /\ parents = [t \in TX |-> {}]
    /\ clusterOverLimit = FALSE
    /\ phase = "pool"
    /\ ctorKind = "none"
    /\ ready = TRUE
    /\ mode = "none"
    /\ hasTarget = FALSE
    /\ targetRate = 0
    /\ reqOps = {}
    /\ reqTxsInit = {}
    /\ reqTxs = {}
    /\ toBeReplaced = {}
    /\ initEntries = {}
    /\ rem = {}
    /\ ancFee = [t \in TX |-> 0]
    /\ ancSz = [t \in TX |-> 0]
    /\ descCache = [t \in TX |-> {}]
    /\ inBlock = {}
    /\ totalFees = 0
    /\ totalVsize = 0
    /\ incOrder = [t \in TX |-> -1]
    /\ seqNum = 0
    /\ bumpFees = [o \in {} |-> 0]
    /\ hasTotalBump = FALSE
    /\ totalBump = 0
    /\ rechecked = FALSE
    /\ recheckEmpty = FALSE

AddTx ==
    /\ phase = "pool"
    /\ GraphMode = "dag"
    /\ ~clusterOverLimit
    /\ Cardinality(mp) < MaxTx
    /\ LET t == Cardinality(mp) + 1
       IN \E f \in FeeDomain, s \in SizeDomain, ps \in SUBSET mp :
            /\ mp' = mp \cup {t}
            /\ fee' = [fee EXCEPT ![t] = f]
            /\ sz' = [sz EXCEPT ![t] = s]
            /\ parents' = [parents EXCEPT ![t] = ps]
            /\ UNCHANGED <<
                clusterOverLimit, phase, ctorKind, ready, mode, hasTarget, targetRate,
                reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
                rem, ancFee, ancSz, descCache,
                inBlock, totalFees, totalVsize, incOrder, seqNum,
                bumpFees, hasTotalBump, totalBump, rechecked, recheckEmpty
               >>

LoadDiamond ==
    /\ phase = "pool"
    /\ GraphMode = "diamond"
    /\ MaxTx = 4
    /\ mp = {}
    /\ mp' = {1, 2, 3, 4}
    /\ fee' = [t \in TX |->
        CASE t = 1 -> 3400
          [] t = 2 -> 34000
          [] t = 3 -> 6000
          [] OTHER -> 1800]
    /\ sz' = [t \in TX |->
        CASE t = 1 -> 3400
          [] t = 2 -> 400
          [] t = 3 -> 400
          [] OTHER -> 200]
    /\ parents' = [t \in TX |->
        CASE t = 1 -> {}
          [] t = 2 -> {1}
          [] t = 3 -> {1}
          [] OTHER -> {2, 3}]
    /\ UNCHANGED <<
        clusterOverLimit, phase, ctorKind, ready, mode, hasTarget, targetRate,
        reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
        rem, ancFee, ancSz, descCache,
        inBlock, totalFees, totalVsize, incOrder, seqNum,
        bumpFees, hasTotalBump, totalBump, rechecked, recheckEmpty
       >>

MarkClusterOverLimit ==
    /\ phase = "pool"
    /\ AllowClusterLimit
    /\ ~clusterOverLimit
    /\ mp = {1}
    /\ clusterOverLimit' = TRUE
    /\ UNCHANGED <<
        mp, fee, sz, parents,
        phase, ctorKind, ready, mode, hasTarget, targetRate,
        reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
        rem, ancFee, ancSz, descCache,
        inBlock, totalFees, totalVsize, incOrder, seqNum,
        bumpFees, hasTotalBump, totalBump, rechecked, recheckEmpty
       >>

InitMempool ==
    /\ phase = "pool"
    /\ (GraphMode = "dag" => (mp # {} \/ AllowMissing))
    /\ (GraphMode = "diamond" => mp = {1, 2, 3, 4})
    /\ \E ops \in ReqOpSets :
        LET missingOps == {o \in ops : o[1] \notin mp}
            memOps == {o \in ops : o[1] \in mp}
            txsNeeded == {o[1] : o \in memOps}
            directConf == {o[2] : o \in {x \in memOps : x[2] \in mp /\ x[1] \in parents[x[2]]}}
            tbr == IF directConf = {} THEN {}
                   ELSE IF Mut = "no_replace_desc" THEN directConf
                   ELSE DescClo(directConf, mp, parents)
            bailout == txsNeeded # {} /\ clusterOverLimit
            gathered == IF txsNeeded = {} \/ bailout THEN {} ELSE ClusterClo(txsNeeded, mp, parents)
            entries == gathered \ tbr
            replOps == {o \in memOps : o[1] \in tbr}
            remReqTxs == IF bailout THEN txsNeeded ELSE txsNeeded \ tbr
            initBumps == IF bailout THEN missingOps ELSE missingOps \cup replOps
        IN /\ phase' = "ready"
           /\ ctorKind' = "mempool"
           /\ ready' = ~bailout
           /\ mode' = "none"
           /\ hasTarget' = FALSE
           /\ targetRate' = 0
           /\ reqOps' = ops
           /\ reqTxsInit' = txsNeeded
           /\ reqTxs' = remReqTxs
           /\ toBeReplaced' = tbr
           /\ initEntries' = entries
           /\ rem' = entries
           /\ ancFee' = [t \in TX |-> IF t \in entries THEN SumOf(AncClo({t}, mp, parents), fee) ELSE 0]
           /\ ancSz' = [t \in TX |-> IF t \in entries THEN SumOf(AncClo({t}, mp, parents), sz) ELSE 0]
           /\ descCache' = [t \in TX |-> IF t \in entries THEN DescClo({t}, entries, parents) ELSE {}]
           /\ inBlock' = {}
           /\ totalFees' = 0
           /\ totalVsize' = 0
           /\ incOrder' = [t \in TX |-> -1]
           /\ seqNum' = 0
           /\ bumpFees' = [o \in initBumps |-> 0]
           /\ hasTotalBump' = FALSE
           /\ totalBump' = 0
           /\ rechecked' = FALSE
           /\ recheckEmpty' = FALSE
           /\ UNCHANGED <<mp, fee, sz, parents, clusterOverLimit>>

InitManual ==
    /\ phase = "pool"
    /\ AllowManual
    /\ ~clusterOverLimit
    /\ mp # {}
    /\ phase' = "ready"
    /\ ctorKind' = "manual"
    /\ ready' = TRUE
    /\ mode' = "none"
    /\ hasTarget' = FALSE
    /\ targetRate' = 0
    /\ reqOps' = {}
    /\ reqTxsInit' = {}
    /\ reqTxs' = {}
    /\ toBeReplaced' = {}
    /\ initEntries' = mp
    /\ rem' = mp
    /\ ancFee' = [t \in TX |-> IF t \in mp THEN SumOf(AncClo({t}, mp, parents), fee) ELSE 0]
    /\ ancSz' = [t \in TX |-> IF t \in mp THEN SumOf(AncClo({t}, mp, parents), sz) ELSE 0]
    /\ descCache' = [t \in TX |-> IF t \in mp THEN DescClo({t}, mp, parents) ELSE {}]
    /\ inBlock' = {}
    /\ totalFees' = 0
    /\ totalVsize' = 0
    /\ incOrder' = [t \in TX |-> -1]
    /\ seqNum' = 0
    /\ bumpFees' = [o \in {} |-> 0]
    /\ hasTotalBump' = FALSE
    /\ totalBump' = 0
    /\ rechecked' = FALSE
    /\ recheckEmpty' = FALSE
    /\ UNCHANGED <<mp, fee, sz, parents, clusterOverLimit>>

StartTemplate ==
    /\ phase = "ready"
    /\ "template" \in AllowedModes
    /\ \E pair \in ({<<FALSE, 0>>} \cup (({TRUE} \X TargetRates))) :
        /\ phase' = "building"
        /\ mode' = "template"
        /\ hasTarget' = pair[1]
        /\ targetRate' = pair[2]
        /\ UNCHANGED <<
            mp, fee, sz, parents, clusterOverLimit,
            ctorKind, ready, reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
            rem, ancFee, ancSz, descCache,
            inBlock, totalFees, totalVsize, incOrder, seqNum,
            bumpFees, hasTotalBump, totalBump, rechecked, recheckEmpty
           >>

StartLinearize ==
    /\ phase = "ready"
    /\ "linearize" \in AllowedModes
    /\ phase' = "building"
    /\ mode' = "linearize"
    /\ hasTarget' = FALSE
    /\ targetRate' = 0
    /\ UNCHANGED <<
        mp, fee, sz, parents, clusterOverLimit,
        ctorKind, ready, reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
        rem, ancFee, ancSz, descCache,
        inBlock, totalFees, totalVsize, incOrder, seqNum,
        bumpFees, hasTotalBump, totalBump, rechecked, recheckEmpty
       >>

StartBumpFees ==
    /\ phase = "ready"
    /\ "bump" \in AllowedModes
    /\ ctorKind = "mempool"
    /\ \E rate \in TargetRates :
        IF ~ready /\ Mut # "ignore_not_ready"
        THEN /\ phase' = "done"
             /\ mode' = "bump"
             /\ hasTarget' = TRUE
             /\ targetRate' = rate
             /\ bumpFees' = [o \in {} |-> 0]
             /\ UNCHANGED <<
                 mp, fee, sz, parents, clusterOverLimit,
                 ctorKind, ready, reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
                 rem, ancFee, ancSz, descCache,
                 inBlock, totalFees, totalVsize, incOrder, seqNum,
                 hasTotalBump, totalBump, rechecked, recheckEmpty
                >>
        ELSE /\ phase' = "building"
             /\ mode' = "bump"
             /\ hasTarget' = TRUE
             /\ targetRate' = rate
             /\ UNCHANGED <<
                 mp, fee, sz, parents, clusterOverLimit,
                 ctorKind, ready, reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
                 rem, ancFee, ancSz, descCache,
                 inBlock, totalFees, totalVsize, incOrder, seqNum,
                 bumpFees, hasTotalBump, totalBump, rechecked, recheckEmpty
                >>

StartTotalBumpFees ==
    /\ phase = "ready"
    /\ "total_bump" \in AllowedModes
    /\ ctorKind = "mempool"
    /\ \E rate \in TargetRates :
        IF ~ready /\ Mut # "ignore_not_ready"
        THEN /\ phase' = "done"
             /\ mode' = "total_bump"
             /\ hasTarget' = TRUE
             /\ targetRate' = rate
             /\ hasTotalBump' = FALSE
             /\ totalBump' = 0
             /\ UNCHANGED <<
                 mp, fee, sz, parents, clusterOverLimit,
                 ctorKind, ready, reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
                 rem, ancFee, ancSz, descCache,
                 inBlock, totalFees, totalVsize, incOrder, seqNum,
                 bumpFees, rechecked, recheckEmpty
                >>
        ELSE /\ phase' = "building"
             /\ mode' = "total_bump"
             /\ hasTarget' = TRUE
             /\ targetRate' = rate
             /\ UNCHANGED <<
                 mp, fee, sz, parents, clusterOverLimit,
                 ctorKind, ready, reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
                 rem, ancFee, ancSz, descCache,
                 inBlock, totalFees, totalVsize, incOrder, seqNum,
                 bumpFees, hasTotalBump, totalBump, rechecked, recheckEmpty
                >>

StepBuild ==
    /\ phase = "building"
    /\ IF rem = {}
       THEN /\ phase' = "built"
            /\ ready' = IF Mut = "ignore_not_ready" THEN ready ELSE FALSE
            /\ UNCHANGED <<
                mp, fee, sz, parents, clusterOverLimit,
                ctorKind, mode, hasTarget, targetRate,
                reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
                rem, ancFee, ancSz, descCache,
                inBlock, totalFees, totalVsize, incOrder, seqNum,
                bumpFees, hasTotalBump, totalBump, rechecked, recheckEmpty
               >>
       ELSE LET best == BestEntry
            IN IF hasTarget /\ ancFee[best] < FeeForRate(targetRate, ancSz[best])
               THEN /\ phase' = "built"
                    /\ ready' = IF Mut = "ignore_not_ready" THEN ready ELSE FALSE
                    /\ UNCHANGED <<
                        mp, fee, sz, parents, clusterOverLimit,
                        ctorKind, mode, hasTarget, targetRate,
                        reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
                        rem, ancFee, ancSz, descCache,
                        inBlock, totalFees, totalVsize, incOrder, seqNum,
                        bumpFees, hasTotalBump, totalBump, rechecked, recheckEmpty
                       >>
               ELSE IF Mut = "skip_delete"
               THEN UNCHANGED vars
               ELSE LET ancs == AncClo({best}, rem, parents)
                        newRem == rem \ ancs
                    IN /\ rem' = newRem
                       /\ inBlock' = inBlock \cup ancs
                       /\ totalFees' = totalFees + SumOf(ancs, fee)
                       /\ totalVsize' = totalVsize + SumOf(ancs, sz)
                       /\ incOrder' = [t \in TX |-> IF t \in ancs THEN seqNum ELSE incOrder[t]]
                       /\ seqNum' = seqNum + 1
                       /\ ancFee' = [d \in TX |->
                            IF d \notin newRem THEN 0
                            ELSE IF Mut = "double_deduct" THEN ancFee[d]
                            ELSE ancFee[d] - SumOf({a \in ancs : d \in descCache[a]}, fee)]
                       /\ ancSz' = [d \in TX |->
                            IF d \notin newRem THEN 0
                            ELSE IF Mut = "double_deduct" THEN ancSz[d]
                            ELSE ancSz[d] - SumOf({a \in ancs : d \in descCache[a]}, sz)]
                       /\ descCache' = [d \in TX |->
                            IF d \in newRem THEN descCache[d] \ ancs ELSE {}]
                       /\ UNCHANGED <<
                           mp, fee, sz, parents, clusterOverLimit,
                           phase, ctorKind, ready, mode, hasTarget, targetRate,
                           reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
                           bumpFees, hasTotalBump, totalBump, rechecked, recheckEmpty
                          >>

CalcTxBump(t) ==
    LET bfAnc == FeeForRate(targetRate, ancSz[t]) - ancFee[t]
        bfInd == FeeForRate(targetRate, sz[t]) - fee[t]
    IN IF Mut = "bump_anc_only" THEN bfAnc ELSE Max(bfAnc, bfInd)

FinishCalc ==
    /\ phase = "built"
    /\ Mut # "stall_finish"
    /\ IF mode \in {"template", "linearize"}
       THEN /\ phase' = "done"
            /\ UNCHANGED <<
                mp, fee, sz, parents, clusterOverLimit,
                ctorKind, ready, mode, hasTarget, targetRate,
                reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
                rem, ancFee, ancSz, descCache,
                inBlock, totalFees, totalVsize, incOrder, seqNum,
                bumpFees, hasTotalBump, totalBump, rechecked, recheckEmpty
               >>
       ELSE IF mode = "bump"
       THEN /\ phase' = "done"
            /\ bumpFees' = [o \in reqOps |->
                IF o \in DOMAIN bumpFees THEN bumpFees[o]
                ELSE IF o[1] \in inBlock THEN 0
                ELSE IF o[1] \in rem THEN CalcTxBump(o[1])
                ELSE 0]
            /\ UNCHANGED <<
                mp, fee, sz, parents, clusterOverLimit,
                ctorKind, ready, mode, hasTarget, targetRate,
                reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
                rem, ancFee, ancSz, descCache,
                inBlock, totalFees, totalVsize, incOrder, seqNum,
                hasTotalBump, totalBump, rechecked, recheckEmpty
               >>
       ELSE LET unminedReq == reqTxs \cap rem
                ancSet == UNION {AncClo({t}, rem, parents) : t \in unminedReq}
                pkgSz == SumOf(ancSet, sz)
                pkgFee == SumOf(ancSet, fee)
                raw == FeeForRate(targetRate, pkgSz) - pkgFee
            IN /\ phase' = "done"
               /\ hasTotalBump' = TRUE
               /\ totalBump' = IF FixTotalBump THEN Max(0, raw) ELSE raw
               /\ UNCHANGED <<
                   mp, fee, sz, parents, clusterOverLimit,
                   ctorKind, ready, mode, hasTarget, targetRate,
                   reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
                   rem, ancFee, ancSz, descCache,
                   inBlock, totalFees, totalVsize, incOrder, seqNum,
                   bumpFees, rechecked, recheckEmpty
                  >>

RequeryNotReady ==
    /\ phase = "done"
    /\ ~rechecked
    /\ mode \in {"bump", "total_bump"}
    /\ rechecked' = TRUE
    /\ recheckEmpty' = ~ready
    /\ UNCHANGED <<
        mp, fee, sz, parents, clusterOverLimit,
        phase, ctorKind, ready, mode, hasTarget, targetRate,
        reqOps, reqTxsInit, reqTxs, toBeReplaced, initEntries,
        rem, ancFee, ancSz, descCache,
        inBlock, totalFees, totalVsize, incOrder, seqNum,
        bumpFees, hasTotalBump, totalBump
       >>

Next ==
    \/ AddTx
    \/ LoadDiamond
    \/ MarkClusterOverLimit
    \/ InitMempool
    \/ InitManual
    \/ StartTemplate
    \/ StartLinearize
    \/ StartBumpFees
    \/ StartTotalBumpFees
    \/ StepBuild
    \/ FinishCalc
    \/ RequeryNotReady

Spec == Init /\ [][Next]_vars

LiveSpec == Spec /\ WF_vars(StepBuild) /\ WF_vars(FinishCalc)

TypeOK ==
    /\ mp \subseteq TX
    /\ fee \in [TX -> Int]
    /\ sz \in [TX -> Nat]
    /\ parents \in [TX -> SUBSET TX]
    /\ clusterOverLimit \in BOOLEAN
    /\ phase \in {"pool", "ready", "building", "built", "done"}
    /\ ctorKind \in {"none", "mempool", "manual"}
    /\ ready \in BOOLEAN
    /\ mode \in {"none", "template", "linearize", "bump", "total_bump"}
    /\ hasTarget \in BOOLEAN
    /\ targetRate \in Nat
    /\ reqTxsInit \subseteq TX
    /\ reqTxs \subseteq TX
    /\ toBeReplaced \subseteq TX
    /\ initEntries \subseteq TX
    /\ rem \subseteq TX
    /\ ancFee \in [TX -> Int]
    /\ ancSz \in [TX -> Nat]
    /\ descCache \in [TX -> SUBSET TX]
    /\ inBlock \subseteq TX
    /\ totalFees \in Int
    /\ totalVsize \in Nat
    /\ incOrder \in [TX -> Int]
    /\ seqNum \in 0..MaxTx
    /\ hasTotalBump \in BOOLEAN
    /\ totalBump \in Int
    /\ rechecked \in BOOLEAN
    /\ recheckEmpty \in BOOLEAN

SanityCheckInv ==
    /\ \A t \in rem : ancSz[t] >= sz[t]
    /\ toBeReplaced \cap rem = {}
    /\ inBlock \cap rem = {}
    /\ \A t \in rem : t \in descCache[t] /\ descCache[t] \subseteq rem
    /\ \A t \in toBeReplaced : \A c \in mp : t \in parents[c] => c \in toBeReplaced

AncestorCacheExact ==
    (phase \in {"ready", "building", "built"} /\ rem # {}) =>
        \A t \in rem :
            /\ ancSz[t] = SumOf(AncClo({t}, rem, parents), sz)
            /\ ancFee[t] = SumOf(AncClo({t}, rem, parents), fee)

TopologicalInclusion ==
    \A t \in inBlock : \A p \in initEntries :
        p \in parents[t] => (p \in inBlock /\ incOrder[p] <= incOrder[t])

TemplateMeetsTarget ==
    /\ (phase \in {"built", "done"} /\ hasTarget /\ inBlock # {}) =>
         totalFees >= FeeForRate(targetRate, totalVsize)
    /\ (phase \in {"built", "done"} /\ ~hasTarget /\ mode \in {"template", "linearize"}) =>
         (rem = {} /\ inBlock = initEntries)

BumpFeesNonNegative ==
    (phase = "done" /\ mode = "bump") =>
        \A o \in DOMAIN bumpFees : bumpFees[o] >= 0

SameTxSameBumpFee ==
    (phase = "done" /\ mode = "bump") =>
        \A o1 \in DOMAIN bumpFees, o2 \in DOMAIN bumpFees :
            (o1[1] = o2[1] /\ o1[1] # 0) => bumpFees[o1] = bumpFees[o2]

TotalBumpFeeNonNegative ==
    (phase = "done" /\ mode = "total_bump" /\ hasTotalBump) =>
        totalBump >= 0

NotReadyReturnsEmpty ==
    /\ (phase = "done" /\ mode \in {"bump", "total_bump"} /\ rechecked) => recheckEmpty
    /\ (phase = "done" /\ mode = "bump" /\ clusterOverLimit /\ reqTxsInit # {}) => DOMAIN bumpFees = {}
    /\ (phase = "done" /\ mode = "total_bump" /\ clusterOverLimit /\ reqTxsInit # {}) => ~hasTotalBump

ReadyClearedAfterBuild ==
    phase \in {"built", "done"} => ~ready

TrueScore(t, S) ==
    LET a == AncClo({t}, S, parents)
        sf == <<fee[t], sz[t]>>
        af == <<SumOf(a, fee), SumOf(a, sz)>>
    IN IF RatioNegLt(sf, af) THEN sf ELSE af

BestScoreUsesMin ==
    (phase \in {"building", "built", "done"} /\ inBlock # {}) =>
        LET s0 == {t \in inBlock : incOrder[t] = 0}
        IN \E b \in s0 :
             /\ AncClo({b}, initEntries, parents) = s0
             /\ \A u \in initEntries :
                  LET sb == TrueScore(b, initEntries)
                      su == TrueScore(u, initEntries)
                  IN ~FRGt(su[1], su[2], sb[1], sb[2])

BuildTerminates ==
    [](phase = "building" => <>(phase = "built"))

CalcCompletes ==
    [](phase \in {"building", "built"} => <>(phase = "done"))

LinearizeDrainsAll ==
    []((phase = "building" /\ mode = "linearize") => <>(phase = "done" /\ rem = {}))

WReachCpfpInclude ==
    ~(phase = "done" /\ mode = "bump"
      /\ \E t \in inBlock, p \in inBlock : p \in parents[t] /\ incOrder[p] = incOrder[t])

WReachReplacedZero ==
    ~(phase = "done" /\ mode = "bump"
      /\ toBeReplaced # {}
      /\ \E o \in DOMAIN bumpFees : o[1] \in toBeReplaced /\ bumpFees[o] = 0)

WReachClusterBailout ==
    ~(phase = "done" /\ mode = "total_bump" /\ clusterOverLimit /\ ~hasTotalBump)

WReachDiamondBumpPos ==
    ~(phase = "done" /\ mode = "bump" /\ <<4, 0>> \in DOMAIN bumpFees /\ bumpFees[<<4, 0>>] > 0)

====
