---- MODULE MiningMempool ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Util

CONSTANTS MaxTxUpd, AllowIntr, AllowPreMpPrio, AllowCatcherSteps, AllowBounds, AllowSigop, AllowBailout, AllowMinerLimits, AllowWaitBounds, AllowMinDiff, Mut

ASSUME Mut \in {
    "none",
    "waitnext_uses_modfee",
    "keep_prio_on_block",
    "clear_delta_on_conflict",
    "clear_delta_on_rbf",
    "prio_no_bump_txupd",
    "pre_mp_bumps_txupd",
    "ignore_interrupt_wait",
    "no_val_notify",
    "waitnext_misses_tip",
    "p_ignores_alt",
    "vs_catcher_leak",
    "vs_stall_checked",
    "vs_stall_unregister",
    "adj_weight_in_limits",
    "no_bailout_break"
}
ASSUME MaxTxUpd \in Nat /\ AllowIntr \in BOOLEAN /\ AllowPreMpPrio \in BOOLEAN /\ AllowCatcherSteps \in BOOLEAN /\ AllowBounds \in BOOLEAN /\ AllowSigop \in BOOLEAN /\ AllowBailout \in BOOLEAN /\ AllowMinerLimits \in BOOLEAN /\ AllowWaitBounds \in BOOLEAN /\ AllowMinDiff \in BOOLEAN

Tips == {"base", "mined", "comp", "compConf", "fork2"}
Txs == {"P", "C1", "C2"}
MineableTxs == {"P", "C1", "C2", "S"}
AllTxs == {"P", "C1", "C2", "ALT", "S", "NF"}
TmplModes == {"full", "tight", "min", "bailout", "exact_w", "sigop_cap", "bailout_eq"}
Results == {
    "none", "mp_ok", "sib_evict", "rbf_fail", "rbf_relay_fail", "diag_fail", "fee_fail", "truc_fail", "prio_ok",
    "tmpl_new", "wait_new", "wait_null", "intr_ok",
    "sub_ok", "sub_inconc", "sub_dup", "sub_invalid", "blk_ok", "reorg_ok", "pool_ok", "clk_ok"
}

TxIn == [t \in AllTxs |->
    CASE t = "P"   -> {"f_p"}
      [] t = "ALT" -> {"f_p"}
      [] t = "C1"  -> {"p1"}
      [] t = "S"   -> {"f_s"}
      [] t = "NF"  -> {"f_nf"}
      [] OTHER     -> {"p2"}]

TxOut == [t \in AllTxs |->
    CASE t = "P"   -> {"p1", "p2"}
      [] t = "ALT" -> {"alt0"}
      [] t = "C1"  -> {"c1_0"}
      [] t = "S"   -> {"s0"}
      [] t = "NF"  -> {"nf0"}
      [] OTHER     -> {"c2_0"}]

TrucSet == {"P", "C1", "C2"}
TxSize == [t \in AllTxs |-> 200]

ChainN == 9
ChainPar == [b \in 0..8 |->
    CASE b = 4 -> 1
      [] b = 5 -> 2
      [] b = 7 -> 6
      [] b = 8 -> 7
      [] OTHER -> 0]
ChainW == [b \in 0..8 |-> 1]

FeeThresh == 1000
ExactFeeThresh == 10000

VsSubsSet == {"listener", "catcher"}
VsAsyncKindsSet == {"BlockConnected", "UpdatedBlockTip"}
VsSyncKindsSet == {"BlockChecked"}
SubPhases == {"idle", "registered", "checked", "done"}
CatcherTargets == {"none", "mined"}
CatcherStates == {"none", "valid"}
SubOutcomes == {"none", "ok", "inconc", "dup"}

VARIABLES
    tip,
    valTip,
    pInMp,
    c1InMp,
    c2InMp,
    sInMp,
    nfInMp,
    deltaP,
    deltaC1,
    deltaC2,
    alt,
    minedOn,
    minedTxs,
    tmplPrev,
    tmplTxs,
    tmplSkips,
    tmplIntr,
    tmplSubd,
    txUpd,
    lastRes,
    vsSubs,
    vsSyncActive,
    subPhase,
    catcherTarget,
    catcherState,
    subOutcome,
    txWeight,
    txAdjWeight,
    tmplMode,
    bailoutPool,
    clockMinDiff,
    minDiff

catcherVars == <<vsSubs, vsSyncActive, subPhase, catcherTarget, catcherState, subOutcome>>

vars == <<
    tip, valTip, pInMp, c1InMp, c2InMp, sInMp, nfInMp, deltaP, deltaC1, deltaC2, alt, minedOn,
    minedTxs, tmplPrev, tmplTxs, tmplSkips, tmplIntr, tmplSubd, txUpd, lastRes,
    vsSubs, vsSyncActive, subPhase, catcherTarget, catcherState, subOutcome, txWeight, txAdjWeight, tmplMode, bailoutPool, clockMinDiff, minDiff
>>

TipIdOf(t, mOn) ==
    CASE t = "base"     -> 0
      [] t = "comp"     -> 1
      [] t = "compConf" -> 2
      [] t = "fork2"    -> 7
      [] OTHER          -> CASE mOn = "comp"     -> 4
                             [] mOn = "compConf" -> 5
                             [] mOn = "fork2"    -> 8
                             [] OTHER            -> 3

TipId == TipIdOf(tip, minedOn)

MpSet ==
    (IF pInMp THEN {"P"} ELSE {})
    \cup (IF c1InMp THEN {"C1"} ELSE {})
    \cup (IF c2InMp THEN {"C2"} ELSE {})
    \cup (IF sInMp THEN {"S"} ELSE {})
    \cup (IF nfInMp THEN {"NF"} ELSE {})

MpAll == MpSet \cup (IF alt = "mp" THEN {"ALT"} ELSE {})
MpDeps(P) == {<<a, b>> \in P \X P : TxOut[a] \cap TxIn[b] # {}}

DeltaPAmt(d) ==
    CASE d = 0 -> 0
      [] d = 1 -> 20000
      [] OTHER -> 855
DeltaC1Amt(d) ==
    CASE d = 0 -> 0
      [] d = 1 -> 20000
      [] d = 2 -> 80000
      [] d = 3 -> 49800
      [] OTHER -> 49817
DeltaC2Amt(d) == IF d = 0 THEN 0 ELSE -50000

TxBaseFee == [t \in AllTxs |->
    CASE t = "C2" -> 50000
      [] t = "S"  -> 10000
      [] t = "NF" -> 10000
      [] OTHER    -> 200]

TxWeightInit == [t \in AllTxs |->
    CASE t = "P" -> 844
      [] t = "S" -> 676
      [] OTHER   -> 668]

TxSigOps == [t \in AllTxs |->
    CASE t = "P" -> 8
      [] t = "S" -> 80
      [] OTHER   -> 4]

TxLockTime == [t \in AllTxs |-> IF t = "NF" THEN 1 ELSE 0]

BytesPerSigOp == 20
MinRelayFeePerK == 100
IncrRelayFeePerK == 100
BlockMinFeePerK == 5000
BlockMaxWeight == 4000000
TightBlockMaxWeight == 8845
ExactWeightBlockMaxWeight == 8676
MinBlockReservedWeight == 2000
BailoutBlockMaxWeight == 2700
BailoutEqBlockMaxWeight == 6000
BailoutPoolExact == 1000
BailoutPoolSize == 1002
BailoutChunkWeight == 4308
BlockReservedWeight == 8000
CoinbaseMaxSigOps == 400
SigopCapReservedSigOps == 79920
MaxBlockSigOpsCost == 80000
MaxConsecutiveFailures == 1000
BlockFullEnoughWeightDelta == 4000
TrucMaxVSize == 10000
TrucChildMaxVSize == 1000

Version(t) == IF t \in TrucSet THEN 3 ELSE 2

CeilDiv(a, b) == (a + b - 1) \div b

AdjWeightOf(w, s) == IF s * BytesPerSigOp > w THEN s * BytesPerSigOp ELSE w

TxAdjWeightInit == [t \in AllTxs |-> AdjWeightOf(TxWeightInit[t], TxSigOps[t])]

VSizeOf(t) == CeilDiv(txAdjWeight[t], 4)

FeeForSize(perK, vsz) == CeilDiv(perK * vsz, 1000)

BaseFee(S) == SumOf(S, TxBaseFee)

DeltaOf(t, dp, d1, d2) ==
    CASE t = "P"  -> DeltaPAmt(dp)
      [] t = "C1" -> DeltaC1Amt(d1)
      [] t = "C2" -> DeltaC2Amt(d2)
      [] OTHER    -> 0

DeltaMap == [t \in AllTxs |-> DeltaOf(t, deltaP, deltaC1, deltaC2)]

ModFeeMap(dp, d1, d2) == [t \in AllTxs |-> TxBaseFee[t] + DeltaOf(t, dp, d1, d2)]

ModFee(S, dp, d1, d2) == SumOf(S, ModFeeMap(dp, d1, d2))

ChunkFr(S, mf) == <<SumOf(S, mf), SumOf(S, txAdjWeight)>>

FrGt(a, b) == a[1] * b[2] > b[1] * a[2]

Spends(a, b) == TxOut[a] \cap TxIn[b] # {}

ParentsIn(t, S) == {p \in S : Spends(p, t)}

RECURSIVE DescClo(_, _)
DescClo(R, S) ==
    LET n == R \cup {c \in S : \E r \in R : Spends(r, c)}
    IN IF n = R THEN R ELSE DescClo(n, S)

RECURSIVE AncClo(_, _)
AncClo(R, S) ==
    LET n == R \cup {p \in S : \E r \in R : Spends(p, r)}
    IN IF n = R THEN R ELSE AncClo(n, S)

RECURSIVE ClusterClo(_, _)
ClusterClo(R, S) ==
    LET n == R \cup {u \in S : \E r \in R : Spends(r, u) \/ Spends(u, r)}
    IN IF n = R THEN R ELSE ClusterClo(n, S)

ClustersOf(S) == {ClusterClo({t}, S) : t \in S}

ReadyChunks(R) == {c \in R : \A d \in R \ {c} : AncClo(c, UNION R) \cap d = {}}

MaxChunk(R, mf) ==
    LET ready == ReadyChunks(R)
    IN CHOOSE c \in ready : \A d \in ready : ~FrGt(ChunkFr(d, mf), ChunkFr(c, mf))

RECURSIVE OrderRoots(_, _)
OrderRoots(R, mf) ==
    IF R = {} THEN <<>>
    ELSE LET m == CHOOSE x \in R : \A y \in R : ~FrGt(ChunkFr({y}, mf), ChunkFr({x}, mf))
         IN <<m>> \o OrderRoots(R \ {m}, mf)

RECURSIVE Linearize(_, _)
Linearize(K, mf) ==
    IF K = {} THEN <<>>
    ELSE LET roots == {t \in K : ParentsIn(t, K) = {}}
         IN OrderRoots(roots, mf) \o Linearize(K \ roots, mf)

RECURSIVE MergeChunk(_, _, _)
MergeChunk(acc, c, mf) ==
    IF acc # <<>> /\ FrGt(ChunkFr(c, mf), ChunkFr(acc[Len(acc)], mf))
    THEN MergeChunk(SubSeq(acc, 1, Len(acc) - 1), acc[Len(acc)] \cup c, mf)
    ELSE Append(acc, c)

RECURSIVE ChunkLin(_, _, _)
ChunkLin(lin, acc, mf) ==
    IF lin = <<>> THEN acc
    ELSE ChunkLin(Tail(lin), MergeChunk(acc, {Head(lin)}, mf), mf)

ClusterChunks(K, mf) ==
    LET cs == ChunkLin(Linearize(K, mf), <<>>, mf)
    IN {cs[i] : i \in 1..Len(cs)}

ChunksOf(S, mf) == UNION {ClusterChunks(K, mf) : K \in ClustersOf(S)}

ChunkWeight(c) == SumOf(c, txWeight)
ChunkAdjWeight(c) == SumOf(c, txAdjWeight)
ChunkSigOps(c) == SumOf(c, TxSigOps)

LimitWeight(c) ==
    IF Mut = "adj_weight_in_limits" THEN ChunkAdjWeight(c) ELSE ChunkWeight(c)

BelowBlockMinFee(c, mf) ==
    LET fr == ChunkFr(c, mf)
    IN fr[1] * 1000 < BlockMinFeePerK * CeilDiv(fr[2], 4)

TestChunkBlockLimits(w, sig, c, mw) ==
    /\ w + LimitWeight(c) < mw
    /\ sig + ChunkSigOps(c) < MaxBlockSigOpsCost

TestChunkTransactions(c) == \A t \in c : TxLockTime[t] = 0

FullEnough(w, mw) ==
    IF Mut = "no_bailout_break"
    THEN IF mw >= BlockFullEnoughWeightDelta
         THEN w > mw - BlockFullEnoughWeightDelta
         ELSE FALSE
    ELSE w + BlockFullEnoughWeightDelta > mw

RECURSIVE AddChunks(_, _, _, _, _, _, _, _)
AddChunks(rem, inc, w, sig, fails, skips, mf, mw) ==
    IF rem = {} THEN [inc |-> inc, skips |-> skips]
    ELSE LET ch == MaxChunk(rem, mf)
         IN IF BelowBlockMinFee(ch, mf) THEN [inc |-> inc, skips |-> skips]
            ELSE IF TestChunkBlockLimits(w, sig, ch, mw) /\ TestChunkTransactions(ch)
            THEN AddChunks(rem \ {ch}, inc \cup ch, w + ChunkWeight(ch), sig + ChunkSigOps(ch), 0, skips, mf, mw)
            ELSE IF fails + 1 > MaxConsecutiveFailures /\ FullEnough(w, mw)
            THEN [inc |-> inc, skips |-> skips + 1]
            ELSE AddChunks({d \in rem : DescClo(ch, UNION rem) \cap d = {}}, inc, w, sig, fails + 1, skips + 1, mf, mw)

TmplReservedWeight(mode) ==
    IF mode \in {"min", "bailout", "bailout_eq"} THEN MinBlockReservedWeight ELSE BlockReservedWeight

TmplMaxWeight(mode) ==
    CASE mode = "tight"      -> TightBlockMaxWeight
      [] mode = "exact_w"    -> ExactWeightBlockMaxWeight
      [] mode = "min"        -> MinBlockReservedWeight
      [] mode = "bailout"    -> BailoutBlockMaxWeight
      [] mode = "bailout_eq" -> BailoutEqBlockMaxWeight
      [] OTHER               -> BlockMaxWeight

TmplReservedSigOps(mode) ==
    IF mode = "sigop_cap" THEN SigopCapReservedSigOps ELSE CoinbaseMaxSigOps

AssembleRes(mp, dp, d1, d2, rw, mw, rsig, bp) ==
    LET mf == ModFeeMap(dp, d1, d2)
        rem == ChunksOf(mp, mf)
    IN IF bp = 0 THEN AddChunks(rem, {}, rw, rsig, 0, 0, mf, mw)
       ELSE IF rw + BailoutChunkWeight >= mw
       THEN IF FullEnough(rw, mw) /\ bp > MaxConsecutiveFailures
            THEN [inc |-> {}, skips |-> MaxConsecutiveFailures + 1]
            ELSE AddChunks(rem, {}, rw, rsig, bp, bp, mf, mw)
       ELSE AddChunks(rem, {}, rw, rsig, 0, 0, mf, mw)

CandResW(mode) == AssembleRes(MpAll, deltaP, deltaC1, deltaC2, TmplReservedWeight(mode), TmplMaxWeight(mode), TmplReservedSigOps(mode), bailoutPool)

CandTxsW(mode) == CandResW(mode).inc

CandSkipsW(mode) == CandResW(mode).skips

CandTxs == CandTxsW(tmplMode)

CandSkips == CandSkipsW(tmplMode)

CS == INSTANCE ChainSelect_If WITH
    N <- ChainN,
    Par <- ChainPar,
    W <- ChainW,
    absHdr <- 0..8,
    absData <- 0..8,
    absFailed <- {},
    absTip <- TipId

MP == INSTANCE Mempool_If WITH
    Txs <- AllTxs,
    In <- TxIn,
    Out <- TxOut,
    Truc <- TrucSet,
    Size <- TxSize,
    MaxCluster <- 64,
    MaxPool <- 20,
    MaxBytes <- 0,
    TrucMax <- 10000,
    TrucChildMax <- 1000,
    absMp <- MpAll,
    absDeps <- MpDeps(MpAll),
    absDelta <- DeltaMap,
    absMinFee <- <<0, 1>>

MN == INSTANCE Mining_If WITH
    Slots <- {"T"},
    FeeThresh <- FeeThresh,
    absTip <- 1 + TipId,
    absFees <- BaseFee(CandTxs),
    absLive <- [t \in {"T"} |-> TRUE],
    absPrev <- [t \in {"T"} |-> 1 + TipIdOf(tmplPrev, minedOn)],
    absTfee <- [t \in {"T"} |-> BaseFee(tmplTxs)],
    absIntr <- [t \in {"T"} |-> tmplIntr],
    absSubd <- [t \in {"T"} |-> tmplSubd],
    absRunning <- TRUE

VS == INSTANCE ValidationSignals_If WITH
    VsSubs <- VsSubsSet,
    VsAsyncKinds <- VsAsyncKindsSet,
    VsSyncKinds <- VsSyncKindsSet,
    VsLimitThresh <- 10,
    absSubs <- vsSubs,
    absQueue <- <<>>,
    absAsyncActive <- FALSE,
    absSyncActive <- vsSyncActive,
    absStopped <- FALSE

MM == INSTANCE MiniMiner_If WITH
    Txs <- AllTxs,
    absMp <- MpAll,
    absDeps <- MpDeps(MpAll),
    absFee <- ModFeeMap(deltaP, deltaC1, deltaC2),
    absSize <- [t \in AllTxs |-> VSizeOf(t)],
    absReady <- TRUE,
    absInBlock <- CandTxs,
    absRem <- MpAll \ CandTxs,
    absIncOrder <- [t \in AllTxs |-> IF t \in CandTxs THEN (IF t = "P" THEN 0 ELSE 1) ELSE -1]

CatcherBlockChecked(curSubs, curTarget, curState, blkHash) ==
    IF "catcher" \in curSubs /\ blkHash = curTarget
    THEN "valid"
    ELSE curState

PConfirmed == tip = "mined" /\ "P" \in minedTxs
C1Confirmed == tip = "mined" /\ "C1" \in minedTxs
C2Confirmed == tip = "mined" /\ "C2" \in minedTxs
SConfirmed == tip = "mined" /\ "S" \in minedTxs
AltConfirmed == 2 \in CS!AOS[TipId]

WaitFeeTriggered ==
    IF Mut = "waitnext_uses_modfee"
    THEN CandTxs # tmplTxs /\ MN!FeeWaitTriggered(ModFee(CandTxs, deltaP, deltaC1, deltaC2), BaseFee(tmplTxs))
    ELSE MN!FeeWaitTriggered(BaseFee(CandTxs), BaseFee(tmplTxs))

WaitTipChanged ==
    (tip # tmplPrev /\ Mut # "waitnext_misses_tip") \/ (clockMinDiff /\ minDiff)

Init ==
    /\ tip = "base"
    /\ valTip = "base"
    /\ pInMp = FALSE
    /\ c1InMp = FALSE
    /\ c2InMp = FALSE
    /\ sInMp = FALSE
    /\ nfInMp = FALSE
    /\ deltaP = 0
    /\ deltaC1 = 0
    /\ deltaC2 = 0
    /\ alt = "out"
    /\ minedOn = "none"
    /\ minedTxs = {}
    /\ tmplPrev = "base"
    /\ tmplTxs = {}
    /\ tmplSkips = 0
    /\ tmplIntr = FALSE
    /\ tmplSubd = FALSE
    /\ txUpd = 0
    /\ lastRes = "none"
    /\ vsSubs = {"listener"}
    /\ vsSyncActive = FALSE
    /\ subPhase = "idle"
    /\ catcherTarget = "none"
    /\ catcherState = "none"
    /\ subOutcome = "none"
    /\ txWeight = TxWeightInit
    /\ txAdjWeight = TxAdjWeightInit
    /\ tmplMode = "full"
    /\ bailoutPool = 0
    /\ clockMinDiff = FALSE
    /\ minDiff = AllowMinDiff

FrBefore(a, b) == FrGt(a, b) \/ (~FrGt(b, a) /\ a[2] <= b[2])

RECURSIVE SortChunks(_, _)
SortChunks(R, mf) ==
    IF R = {} THEN <<>>
    ELSE LET m == CHOOSE c \in R : \A d \in R : FrBefore(ChunkFr(c, mf), ChunkFr(d, mf))
         IN <<ChunkFr(m, mf)>> \o SortChunks(R \ {m}, mf)

FfAdd(a, b) == <<a[1] + b[1], a[2] + b[2]>>
FfSub(a, b) == <<a[1] - b[1], a[2] - b[2]>>
RatioCmp(a, b) == a[1] * b[2] - b[1] * a[2]

RECURSIVE CompareChunksLoop(_, _, _, _)
CompareChunksLoop(C, nx, acc, better) ==
    LET done1 == nx[1] > Len(C[1])
        done2 == nx[2] > Len(C[2])
        NextPt(d) == FfAdd(C[d][nx[d]], acc[d])
    IN IF done1 /\ done2
       THEN IF better[1] /\ ~better[2] THEN "gt" ELSE IF better[2] /\ ~better[1] THEN "lt" ELSE "eq"
       ELSE LET u == IF done1 \/ done2 THEN (IF done1 THEN 2 ELSE 1)
                     ELSE (IF NextPt(1)[2] > NextPt(2)[2] THEN 2 ELSE 1)
                o == 3 - u
                pp == NextPt(u)
                slopeAp == FfSub(pp, acc[o])
                cmp == IF done1 \/ done2 THEN RatioCmp(slopeAp, <<0, 1>>)
                       ELSE RatioCmp(slopeAp, FfSub(NextPt(o), acc[o]))
                advO == ~(done1 \/ done2) /\ NextPt(o)[2] = pp[2]
                acc2 == [d \in {1, 2} |->
                            IF d = u THEN pp
                            ELSE IF advO THEN NextPt(o) ELSE acc[d]]
                nx2 == [d \in {1, 2} |->
                            IF d = u \/ (d = o /\ advO) THEN nx[d] + 1 ELSE nx[d]]
                better2 == [d \in {1, 2} |->
                            better[d] \/ (d = u /\ cmp > 0) \/ (d = o /\ cmp < 0)]
            IN IF better2[1] /\ better2[2] THEN "unordered"
               ELSE CompareChunksLoop(C, nx2, acc2, better2)

CompareChunks(c0, c1) ==
    CompareChunksLoop(<<c0, c1>>, <<1, 1>>, <<<<0, 0>>, <<0, 0>>>>, <<FALSE, FALSE>>)

ImprovesFeerateDiagram(t, all, S, mf) ==
    LET mainCl == {K \in ClustersOf(S) : K \cap (all \cup ParentsIn(t, S)) # {}}
        stTx == ((UNION mainCl) \ all) \cup {t}
        oldD == SortChunks(UNION {ClusterChunks(K, mf) : K \in mainCl}, mf)
        newD == SortChunks(ChunksOf(stTx, mf), mf)
    IN CompareChunks(newD, oldD) = "gt"

TrucErr == [kind |-> "err", sib |-> "none"]
TrucOk == [kind |-> "ok", sib |-> "none"]

SingleTRUCChecks(t, conf, S) ==
    LET par == ParentsIn(t, S)
    IN IF \E p \in par : Version(t) # 3 /\ Version(p) = 3 THEN TrucErr
       ELSE IF \E p \in par : Version(t) = 3 /\ Version(p) # 3 THEN TrucErr
       ELSE IF Version(t) # 3 THEN TrucOk
       ELSE IF VSizeOf(t) > TrucMaxVSize THEN TrucErr
       ELSE IF Cardinality(par) + 1 > 2 THEN TrucErr
       ELSE IF par = {} THEN TrucOk
       ELSE LET p == CHOOSE p \in par : TRUE
                desc == DescClo({p}, S) \ {p}
            IN IF Cardinality(AncClo({p}, S)) + 1 > 2 THEN TrucErr
               ELSE IF VSizeOf(t) > TrucChildMaxVSize THEN TrucErr
               ELSE IF Cardinality(desc) + 2 > 2 /\ desc \cap conf = {}
               THEN IF Cardinality(desc) = 1 /\ Cardinality(AncClo(desc, S)) = 2
                    THEN [kind |-> "sib", sib |-> CHOOSE d \in desc : TRUE]
                    ELSE TrucErr
               ELSE TrucOk

DirectConflicts(t) ==
    IF Mut = "p_ignores_alt" /\ t = "P" THEN {} ELSE MP!MpConf({t}, MpAll)

AcceptFail(r) == [ok |-> FALSE, res |-> r, rem |-> {}]

AcceptSingle(t) ==
    LET mf == ModFeeMap(deltaP, deltaC1, deltaC2)
        S == MpAll
        conf0 == DirectConflicts(t)
    IN IF mf[t] < FeeForSize(MinRelayFeePerK, VSizeOf(t)) THEN AcceptFail("fee_fail")
       ELSE LET tc == SingleTRUCChecks(t, conf0, S)
                conf == conf0 \cup (IF tc.kind = "sib" THEN {tc.sib} ELSE {})
            IN IF tc.kind = "err" THEN AcceptFail("truc_fail")
               ELSE IF conf = {} THEN [ok |-> TRUE, res |-> "mp_ok", rem |-> {}]
               ELSE LET all == DescClo(conf, S)
                        cf == SumOf(all, mf)
                    IN IF mf[t] < cf THEN AcceptFail("rbf_fail")
                       ELSE IF mf[t] - cf < FeeForSize(IncrRelayFeePerK, VSizeOf(t)) THEN AcceptFail("rbf_relay_fail")
                       ELSE IF ~ImprovesFeerateDiagram(t, all, S, mf) THEN AcceptFail("diag_fail")
                       ELSE [ok |-> TRUE, res |-> "sib_evict", rem |-> all]

SubmitTx(t) ==
    LET r == AcceptSingle(t)
        newMp == (MpAll \ r.rem) \cup {t}
        clr(x) == x \in r.rem /\ Mut = "clear_delta_on_rbf"
    IN IF r.ok
       THEN /\ txUpd + 1 + Cardinality(r.rem) <= MaxTxUpd
            /\ pInMp' = ("P" \in newMp)
            /\ c1InMp' = ("C1" \in newMp)
            /\ c2InMp' = ("C2" \in newMp)
            /\ sInMp' = ("S" \in newMp)
            /\ alt' = IF "ALT" \in r.rem THEN "gone" ELSE alt
            /\ deltaP' = IF clr("P") THEN 0 ELSE deltaP
            /\ deltaC1' = IF clr("C1") THEN 0 ELSE deltaC1
            /\ deltaC2' = IF clr("C2") THEN 0 ELSE deltaC2
            /\ txUpd' = txUpd + 1 + Cardinality(r.rem)
            /\ lastRes' = r.res
       ELSE /\ lastRes' = r.res
            /\ UNCHANGED <<pInMp, c1InMp, c2InMp, sInMp, alt, deltaP, deltaC1, deltaC2, txUpd>>

SubmitP ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ subPhase = "idle"
    /\ ~pInMp
    /\ ~PConfirmed
    /\ ~AltConfirmed
    /\ SubmitTx("P")
    /\ UNCHANGED <<tip, valTip, nfInMp, minedOn, minedTxs, tmplPrev, tmplTxs, tmplSkips, tmplIntr, tmplSubd, txWeight, txAdjWeight, tmplMode, bailoutPool, clockMinDiff, minDiff>>
    /\ UNCHANGED catcherVars

SubmitC1 ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ subPhase = "idle"
    /\ ~c1InMp
    /\ ~C1Confirmed
    /\ (pInMp \/ PConfirmed)
    /\ SubmitTx("C1")
    /\ UNCHANGED <<tip, valTip, nfInMp, minedOn, minedTxs, tmplPrev, tmplTxs, tmplSkips, tmplIntr, tmplSubd, txWeight, txAdjWeight, tmplMode, bailoutPool, clockMinDiff, minDiff>>
    /\ UNCHANGED catcherVars

SubmitC2 ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ subPhase = "idle"
    /\ ~c2InMp
    /\ ~C2Confirmed
    /\ (pInMp \/ PConfirmed)
    /\ SubmitTx("C2")
    /\ UNCHANGED <<tip, valTip, nfInMp, minedOn, minedTxs, tmplPrev, tmplTxs, tmplSkips, tmplIntr, tmplSubd, txWeight, txAdjWeight, tmplMode, bailoutPool, clockMinDiff, minDiff>>
    /\ UNCHANGED catcherVars

SubmitS ==
    /\ minDiff
    /\ AllowSigop
    /\ subPhase = "idle"
    /\ ~sInMp
    /\ ~SConfirmed
    /\ SubmitTx("S")
    /\ UNCHANGED <<tip, valTip, nfInMp, minedOn, minedTxs, tmplPrev, tmplTxs, tmplSkips, tmplIntr, tmplSubd, txWeight, txAdjWeight, tmplMode, bailoutPool, clockMinDiff, minDiff>>
    /\ UNCHANGED catcherVars

StageNonFinal ==
    /\ minDiff
    /\ AllowMinerLimits
    /\ bailoutPool = 0
    /\ ~clockMinDiff
    /\ subPhase = "idle"
    /\ tip = "base"
    /\ ~nfInMp
    /\ ~sInMp
    /\ ~pInMp
    /\ txUpd + 1 <= MaxTxUpd
    /\ nfInMp' = TRUE
    /\ txUpd' = txUpd + 1
    /\ lastRes' = "mp_ok"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplSkips, tmplIntr, tmplSubd, txWeight, txAdjWeight, tmplMode, bailoutPool, clockMinDiff, minDiff>>
    /\ UNCHANGED catcherVars

FillBailoutPool ==
    /\ minDiff
    /\ AllowBailout
    /\ bailoutPool = 0
    /\ ~nfInMp
    /\ ~clockMinDiff
    /\ subPhase = "idle"
    /\ bailoutPool' = BailoutPoolSize
    /\ lastRes' = "pool_ok"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, nfInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplSkips, tmplIntr, tmplSubd, txUpd, txWeight, txAdjWeight, tmplMode, clockMinDiff, minDiff>>
    /\ UNCHANGED catcherVars

FillBailoutPoolExact ==
    /\ minDiff
    /\ AllowMinerLimits
    /\ bailoutPool = 0
    /\ ~nfInMp
    /\ ~clockMinDiff
    /\ sInMp
    /\ subPhase = "idle"
    /\ bailoutPool' = BailoutPoolExact
    /\ lastRes' = "pool_ok"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, nfInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplSkips, tmplIntr, tmplSubd, txUpd, txWeight, txAdjWeight, tmplMode, clockMinDiff, minDiff>>
    /\ UNCHANGED catcherVars

PrioritiseC1Lo ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, tmplSkips, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ deltaC1 = 0
    /\ (AllowPreMpPrio \/ c1InMp)
    /\ LET bump == IF c1InMp
                   THEN (IF Mut = "prio_no_bump_txupd" THEN 0 ELSE 1)
                   ELSE (IF Mut = "pre_mp_bumps_txupd" THEN 1 ELSE 0)
       IN /\ txUpd + bump <= MaxTxUpd
          /\ deltaC1' = 1
          /\ txUpd' = txUpd + bump
          /\ lastRes' = "prio_ok"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, deltaP, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd>>
    /\ UNCHANGED catcherVars

PrioritiseC1Hi ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, tmplSkips, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ deltaC1 = 1
    /\ (AllowPreMpPrio \/ c1InMp)
    /\ LET bump == IF c1InMp
                   THEN (IF Mut = "prio_no_bump_txupd" THEN 0 ELSE 1)
                   ELSE (IF Mut = "pre_mp_bumps_txupd" THEN 1 ELSE 0)
       IN /\ txUpd + bump <= MaxTxUpd
          /\ deltaC1' = 2
          /\ txUpd' = txUpd + bump
          /\ lastRes' = "prio_ok"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, deltaP, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd>>
    /\ UNCHANGED catcherVars

PrioritiseP ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, tmplSkips, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ deltaP = 0
    /\ LET bump == IF pInMp
                   THEN (IF Mut = "prio_no_bump_txupd" THEN 0 ELSE 1)
                   ELSE (IF Mut = "pre_mp_bumps_txupd" THEN 1 ELSE 0)
       IN /\ txUpd + bump <= MaxTxUpd
          /\ deltaP' = 1
          /\ txUpd' = txUpd + bump
          /\ lastRes' = "prio_ok"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd>>
    /\ UNCHANGED catcherVars

DeprioritiseC2 ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, tmplSkips, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ deltaC2 = 0
    /\ (AllowPreMpPrio \/ c2InMp)
    /\ LET bump == IF c2InMp
                   THEN (IF Mut = "prio_no_bump_txupd" THEN 0 ELSE 1)
                   ELSE (IF Mut = "pre_mp_bumps_txupd" THEN 1 ELSE 0)
       IN /\ txUpd + bump <= MaxTxUpd
          /\ deltaC2' = -1
          /\ txUpd' = txUpd + bump
          /\ lastRes' = "prio_ok"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, deltaP, deltaC1, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd>>
    /\ UNCHANGED catcherVars

PrioBump(inMp) ==
    IF inMp
    THEN (IF Mut = "prio_no_bump_txupd" THEN 0 ELSE 1)
    ELSE (IF Mut = "pre_mp_bumps_txupd" THEN 1 ELSE 0)

PrioritisePMin ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ AllowBounds
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, tmplSkips, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ deltaP = 0
    /\ txUpd + PrioBump(pInMp) <= MaxTxUpd
    /\ deltaP' = 2
    /\ txUpd' = txUpd + PrioBump(pInMp)
    /\ lastRes' = "prio_ok"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd>>
    /\ UNCHANGED catcherVars

PrioritiseC1Eq ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ AllowBounds
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, tmplSkips, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ deltaC1 = 0
    /\ (AllowPreMpPrio \/ c1InMp)
    /\ txUpd + PrioBump(c1InMp) <= MaxTxUpd
    /\ deltaC1' = 3
    /\ txUpd' = txUpd + PrioBump(c1InMp)
    /\ lastRes' = "prio_ok"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, deltaP, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd>>
    /\ UNCHANGED catcherVars

PrioritiseC1Bw ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ AllowBounds
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, tmplSkips, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ deltaC1 = 3
    /\ (AllowPreMpPrio \/ c1InMp)
    /\ txUpd + PrioBump(c1InMp) <= MaxTxUpd
    /\ deltaC1' = 4
    /\ txUpd' = txUpd + PrioBump(c1InMp)
    /\ lastRes' = "prio_ok"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, deltaP, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd>>
    /\ UNCHANGED catcherVars

CreateNewTemplate ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ UNCHANGED <<txWeight, txAdjWeight, bailoutPool, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ tmplMode' = "full"
    /\ tmplPrev' = tip
    /\ tmplTxs' = CandTxsW("full")
    /\ tmplSkips' = CandSkipsW("full")
    /\ tmplIntr' = FALSE
    /\ tmplSubd' = FALSE
    /\ lastRes' = "tmpl_new"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, txUpd>>
    /\ UNCHANGED catcherVars

CreateNewTemplateTight ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ (AllowBounds \/ AllowSigop)
    /\ UNCHANGED <<txWeight, txAdjWeight, bailoutPool, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ tmplMode' = "tight"
    /\ tmplPrev' = tip
    /\ tmplTxs' = CandTxsW("tight")
    /\ tmplSkips' = CandSkipsW("tight")
    /\ tmplIntr' = FALSE
    /\ tmplSubd' = FALSE
    /\ lastRes' = "tmpl_new"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, txUpd>>
    /\ UNCHANGED catcherVars

CreateNewTemplateExactWeight ==
    /\ minDiff
    /\ AllowMinerLimits
    /\ bailoutPool = 0
    /\ ~nfInMp
    /\ sInMp
    /\ UNCHANGED <<txWeight, txAdjWeight, bailoutPool, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ tmplMode' = "exact_w"
    /\ tmplPrev' = tip
    /\ tmplTxs' = CandTxsW("exact_w")
    /\ tmplSkips' = CandSkipsW("exact_w")
    /\ tmplIntr' = FALSE
    /\ tmplSubd' = FALSE
    /\ lastRes' = "tmpl_new"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, txUpd>>
    /\ UNCHANGED catcherVars

CreateNewTemplateSigopCap ==
    /\ minDiff
    /\ AllowMinerLimits
    /\ bailoutPool = 0
    /\ ~nfInMp
    /\ sInMp
    /\ UNCHANGED <<txWeight, txAdjWeight, bailoutPool, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ tmplMode' = "sigop_cap"
    /\ tmplPrev' = tip
    /\ tmplTxs' = CandTxsW("sigop_cap")
    /\ tmplSkips' = CandSkipsW("sigop_cap")
    /\ tmplIntr' = FALSE
    /\ tmplSubd' = FALSE
    /\ lastRes' = "tmpl_new"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, txUpd>>
    /\ UNCHANGED catcherVars

CreateNewTemplateMinWeight ==
    /\ minDiff
    /\ AllowBailout
    /\ UNCHANGED <<txWeight, txAdjWeight, bailoutPool, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ tmplMode' = "min"
    /\ tmplPrev' = tip
    /\ tmplTxs' = CandTxsW("min")
    /\ tmplSkips' = CandSkipsW("min")
    /\ tmplIntr' = FALSE
    /\ tmplSubd' = FALSE
    /\ lastRes' = "tmpl_new"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, txUpd>>
    /\ UNCHANGED catcherVars

CreateNewTemplateBailout ==
    /\ minDiff
    /\ AllowBailout
    /\ UNCHANGED <<txWeight, txAdjWeight, bailoutPool, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ tmplMode' = "bailout"
    /\ tmplPrev' = tip
    /\ tmplTxs' = CandTxsW("bailout")
    /\ tmplSkips' = CandSkipsW("bailout")
    /\ tmplIntr' = FALSE
    /\ tmplSubd' = FALSE
    /\ lastRes' = "tmpl_new"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, txUpd>>
    /\ UNCHANGED catcherVars

CreateNewTemplateBailoutEq ==
    /\ minDiff
    /\ AllowMinerLimits
    /\ bailoutPool = BailoutPoolSize
    /\ sInMp
    /\ UNCHANGED <<txWeight, txAdjWeight, bailoutPool, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ tmplMode' = "bailout_eq"
    /\ tmplPrev' = tip
    /\ tmplTxs' = CandTxsW("bailout_eq")
    /\ tmplSkips' = CandSkipsW("bailout_eq")
    /\ tmplIntr' = FALSE
    /\ tmplSubd' = FALSE
    /\ lastRes' = "tmpl_new"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, txUpd>>
    /\ UNCHANGED catcherVars

InterruptWait ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, tmplSkips, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ AllowIntr
    /\ ~tmplIntr
    /\ tmplIntr' = TRUE
    /\ lastRes' = "intr_ok"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplSubd, txUpd>>
    /\ UNCHANGED catcherVars

AdvanceClockMinDiff ==
    /\ AllowWaitBounds
    /\ bailoutPool = 0
    /\ ~nfInMp
    /\ ~clockMinDiff
    /\ tip = "base"
    /\ tmplPrev = "base"
    /\ subPhase = "idle"
    /\ clockMinDiff' = TRUE
    /\ lastRes' = "clk_ok"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, nfInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplSkips, tmplIntr, tmplSubd, txUpd, txWeight, txAdjWeight, tmplMode, bailoutPool, minDiff>>
    /\ UNCHANGED catcherVars

WaitNext ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ IF MN!WaitNextNullOnIntr(tmplIntr) /\ Mut # "ignore_interrupt_wait"
       THEN /\ tmplPrev' = tmplPrev
            /\ tmplTxs' = tmplTxs
            /\ tmplSkips' = tmplSkips
            /\ tmplIntr' = FALSE
            /\ tmplSubd' = tmplSubd
            /\ lastRes' = "wait_null"
       ELSE IF WaitTipChanged \/ WaitFeeTriggered
       THEN /\ tmplPrev' = tip
            /\ tmplTxs' = CandTxs
            /\ tmplSkips' = CandSkips
            /\ tmplIntr' = FALSE
            /\ tmplSubd' = FALSE
            /\ lastRes' = "wait_new"
       ELSE /\ tmplPrev' = tmplPrev
            /\ tmplTxs' = tmplTxs
            /\ tmplSkips' = tmplSkips
            /\ tmplIntr' = FALSE
            /\ tmplSubd' = tmplSubd
            /\ lastRes' = "wait_null"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, txUpd>>
    /\ UNCHANGED catcherVars

WaitNextExactFee ==
    /\ minDiff
    /\ AllowWaitBounds
    /\ bailoutPool = 0
    /\ ~nfInMp
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ IF MN!WaitNextNullOnIntr(tmplIntr) /\ Mut # "ignore_interrupt_wait"
       THEN /\ tmplPrev' = tmplPrev
            /\ tmplTxs' = tmplTxs
            /\ tmplSkips' = tmplSkips
            /\ tmplIntr' = FALSE
            /\ tmplSubd' = tmplSubd
            /\ lastRes' = "wait_null"
       ELSE IF WaitTipChanged \/ (BaseFee(CandTxs) >= BaseFee(tmplTxs) + ExactFeeThresh)
       THEN /\ tmplPrev' = tip
            /\ tmplTxs' = CandTxs
            /\ tmplSkips' = CandSkips
            /\ tmplIntr' = FALSE
            /\ tmplSubd' = FALSE
            /\ lastRes' = "wait_new"
       ELSE /\ tmplPrev' = tmplPrev
            /\ tmplTxs' = tmplTxs
            /\ tmplSkips' = tmplSkips
            /\ tmplIntr' = FALSE
            /\ tmplSubd' = tmplSubd
            /\ lastRes' = "wait_null"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, txUpd>>
    /\ UNCHANGED catcherVars

WaitNextMaxFee ==
    /\ AllowWaitBounds
    /\ bailoutPool = 0
    /\ ~nfInMp
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ IF MN!WaitNextNullOnIntr(tmplIntr) /\ Mut # "ignore_interrupt_wait"
       THEN /\ tmplPrev' = tmplPrev
            /\ tmplTxs' = tmplTxs
            /\ tmplSkips' = tmplSkips
            /\ tmplIntr' = FALSE
            /\ tmplSubd' = tmplSubd
            /\ lastRes' = "wait_null"
       ELSE IF WaitTipChanged
       THEN /\ tmplPrev' = tip
            /\ tmplTxs' = CandTxs
            /\ tmplSkips' = CandSkips
            /\ tmplIntr' = FALSE
            /\ tmplSubd' = FALSE
            /\ lastRes' = "wait_new"
       ELSE /\ tmplPrev' = tmplPrev
            /\ tmplTxs' = tmplTxs
            /\ tmplSkips' = tmplSkips
            /\ tmplIntr' = FALSE
            /\ tmplSubd' = tmplSubd
            /\ lastRes' = "wait_null"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, txUpd>>
    /\ UNCHANGED catcherVars

WaitNextZeroFee ==
    /\ minDiff
    /\ AllowWaitBounds
    /\ bailoutPool = 0
    /\ ~nfInMp
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ IF MN!WaitNextNullOnIntr(tmplIntr) /\ Mut # "ignore_interrupt_wait"
       THEN /\ tmplPrev' = tmplPrev
            /\ tmplTxs' = tmplTxs
            /\ tmplSkips' = tmplSkips
            /\ tmplIntr' = FALSE
            /\ tmplSubd' = tmplSubd
            /\ lastRes' = "wait_null"
       ELSE IF WaitTipChanged \/ (BaseFee(CandTxs) >= BaseFee(tmplTxs))
       THEN /\ tmplPrev' = tip
            /\ tmplTxs' = CandTxs
            /\ tmplSkips' = CandSkips
            /\ tmplIntr' = FALSE
            /\ tmplSubd' = FALSE
            /\ lastRes' = "wait_new"
       ELSE /\ tmplPrev' = tmplPrev
            /\ tmplTxs' = tmplTxs
            /\ tmplSkips' = tmplSkips
            /\ tmplIntr' = FALSE
            /\ tmplSubd' = tmplSubd
            /\ lastRes' = "wait_null"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, txUpd>>
    /\ UNCHANGED catcherVars

WaitNextTipFast ==
    /\ minDiff
    /\ AllowWaitBounds
    /\ bailoutPool = 0
    /\ ~clockMinDiff
    /\ ~nfInMp
    /\ subPhase = "idle"
    /\ tip # tmplPrev
    /\ ~tmplIntr
    /\ tmplPrev' = tip
    /\ tmplTxs' = CandTxs
    /\ tmplSkips' = CandSkips
    /\ tmplIntr' = FALSE
    /\ tmplSubd' = FALSE
    /\ lastRes' = "wait_new"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, nfInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, txUpd, txWeight, txAdjWeight, tmplMode, bailoutPool, clockMinDiff, minDiff>>
    /\ UNCHANGED catcherVars

SubmitInvalidSolution ==
    /\ minDiff
    /\ AllowWaitBounds
    /\ bailoutPool = 0
    /\ ~clockMinDiff
    /\ ~nfInMp
    /\ ~AllowCatcherSteps
    /\ subPhase = "idle"
    /\ lastRes' = "sub_invalid"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, nfInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplSkips, tmplIntr, tmplSubd, txUpd, txWeight, txAdjWeight, tmplMode, bailoutPool, clockMinDiff, minDiff>>
    /\ UNCHANGED catcherVars

SubmitSolution ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ ~nfInMp
    /\ ~clockMinDiff
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, tmplSkips, nfInMp, clockMinDiff, minDiff>>
    /\ ~AllowCatcherSteps
    /\ subPhase = "idle"
    /\ (tmplSubd \/ tmplPrev = "base" \/ (tmplPrev = tip /\ tip # "mined"))
    /\ IF tmplSubd
       THEN /\ lastRes' = "sub_dup"
            /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd, txUpd>>
            /\ UNCHANGED catcherVars
       ELSE IF ~MN!CanSubmitSolution(tmplPrev, tip, tmplSubd, TRUE)
       THEN /\ tmplSubd' = TRUE
            /\ lastRes' = "sub_inconc"
            /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, txUpd>>
            /\ UNCHANGED catcherVars
       ELSE LET rem == Cardinality(MpSet \cap tmplTxs)
            IN /\ txUpd + 1 + rem <= MaxTxUpd
               /\ tip' = "mined"
               /\ valTip' = IF Mut = "no_val_notify" THEN valTip ELSE "mined"
               /\ pInMp' = (pInMp /\ ("P" \notin tmplTxs))
               /\ c1InMp' = (c1InMp /\ ("C1" \notin tmplTxs))
               /\ c2InMp' = (c2InMp /\ ("C2" \notin tmplTxs))
               /\ sInMp' = (sInMp /\ ("S" \notin tmplTxs))
               /\ deltaP' = IF "P" \in tmplTxs /\ Mut # "keep_prio_on_block" THEN 0 ELSE deltaP
               /\ deltaC1' = IF "C1" \in tmplTxs /\ Mut # "keep_prio_on_block" THEN 0 ELSE deltaC1
               /\ deltaC2' = IF "C2" \in tmplTxs /\ Mut # "keep_prio_on_block" THEN 0 ELSE deltaC2
               /\ minedTxs' = tmplTxs
               /\ minedOn' = tip
               /\ tmplSubd' = TRUE
               /\ txUpd' = txUpd + 1 + rem
               /\ lastRes' = "sub_ok"
               /\ UNCHANGED <<alt, tmplPrev, tmplTxs, tmplIntr>>
               /\ UNCHANGED catcherVars

SubmitBlockRegister ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ ~nfInMp
    /\ ~clockMinDiff
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, tmplSkips, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ AllowCatcherSteps
    /\ subPhase = "idle"
    /\ (tmplSubd \/ tmplPrev = "base" \/ (tmplPrev = tip /\ tip # "mined"))
    /\ ((~tmplSubd /\ MN!CanSubmitSolution(tmplPrev, tip, tmplSubd, TRUE)) =>
         txUpd + 1 + Cardinality(MpSet \cap tmplTxs) <= MaxTxUpd)
    /\ vsSubs' = vsSubs \cup {"catcher"}
    /\ subPhase' = "registered"
    /\ catcherTarget' = "mined"
    /\ catcherState' = "none"
    /\ subOutcome' = "none"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd, txUpd, lastRes, vsSyncActive>>

SubmitBlockProcess ==
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, tmplSkips, nfInMp, clockMinDiff, minDiff>>
    /\ AllowCatcherSteps
    /\ subPhase = "registered"
    /\ IF tmplSubd
       THEN /\ subPhase' = "done"
            /\ subOutcome' = "dup"
            /\ vsSyncActive' = FALSE
            /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd, txUpd, lastRes, vsSubs, catcherTarget, catcherState>>
       ELSE IF ~MN!CanSubmitSolution(tmplPrev, tip, tmplSubd, TRUE)
       THEN /\ tmplSubd' = TRUE
            /\ subPhase' = "done"
            /\ subOutcome' = "inconc"
            /\ vsSyncActive' = FALSE
            /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, sInMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, txUpd, lastRes, vsSubs, catcherTarget, catcherState>>
       ELSE LET rem == Cardinality(MpSet \cap tmplTxs)
            IN /\ txUpd + 1 + rem <= MaxTxUpd
               /\ tip' = "mined"
               /\ valTip' = IF Mut = "no_val_notify" THEN valTip ELSE "mined"
               /\ pInMp' = (pInMp /\ ("P" \notin tmplTxs))
               /\ c1InMp' = (c1InMp /\ ("C1" \notin tmplTxs))
               /\ c2InMp' = (c2InMp /\ ("C2" \notin tmplTxs))
               /\ sInMp' = (sInMp /\ ("S" \notin tmplTxs))
               /\ deltaP' = IF "P" \in tmplTxs /\ Mut # "keep_prio_on_block" THEN 0 ELSE deltaP
               /\ deltaC1' = IF "C1" \in tmplTxs /\ Mut # "keep_prio_on_block" THEN 0 ELSE deltaC1
               /\ deltaC2' = IF "C2" \in tmplTxs /\ Mut # "keep_prio_on_block" THEN 0 ELSE deltaC2
               /\ minedTxs' = tmplTxs
               /\ minedOn' = tip
               /\ tmplSubd' = TRUE
               /\ txUpd' = txUpd + 1 + rem
               /\ vsSyncActive' = TRUE
               /\ subPhase' = "checked"
               /\ subOutcome' = "ok"
               /\ UNCHANGED <<alt, tmplPrev, tmplTxs, tmplIntr, lastRes, vsSubs, catcherTarget, catcherState>>

SubmitBlockChecked ==
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, tmplSkips, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ AllowCatcherSteps
    /\ Mut # "vs_stall_checked"
    /\ subPhase = "checked"
    /\ vsSyncActive
    /\ catcherState' = CatcherBlockChecked(vsSubs, catcherTarget, catcherState, "mined")
    /\ vsSyncActive' = FALSE
    /\ subPhase' = "done"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd, txUpd, lastRes, vsSubs, catcherTarget, subOutcome>>

SubmitBlockUnregister ==
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, tmplSkips, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ AllowCatcherSteps
    /\ Mut # "vs_stall_unregister"
    /\ subPhase = "done"
    /\ ~vsSyncActive
    /\ vsSubs' = IF Mut = "vs_catcher_leak" THEN vsSubs ELSE vsSubs \ {"catcher"}
    /\ lastRes' =
         IF subOutcome = "dup" THEN "sub_dup"
         ELSE IF catcherState = "valid" /\ subOutcome = "ok" THEN "sub_ok"
         ELSE "sub_inconc"
    /\ subPhase' = "idle"
    /\ catcherTarget' = "none"
    /\ catcherState' = "none"
    /\ subOutcome' = "none"
    /\ UNCHANGED <<tip, valTip, pInMp, c1InMp, c2InMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd, txUpd, vsSyncActive>>

MineCompEmpty ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ ~nfInMp
    /\ ~clockMinDiff
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, tmplSkips, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase \in {"idle", "registered"}
    /\ tip = "base"
    /\ txUpd + 1 <= MaxTxUpd
    /\ tip' = "comp"
    /\ valTip' = IF Mut = "no_val_notify" THEN valTip ELSE "comp"
    /\ txUpd' = txUpd + 1
    /\ lastRes' = "blk_ok"
    /\ catcherState' = CatcherBlockChecked(vsSubs, catcherTarget, catcherState, "comp")
    /\ UNCHANGED <<pInMp, c1InMp, c2InMp, deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd, vsSubs, vsSyncActive, subPhase, catcherTarget, subOutcome>>

MineCompConf ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ ~nfInMp
    /\ ~clockMinDiff
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, tmplSkips, sInMp, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase \in {"idle", "registered"}
    /\ tip = "base"
    /\ LET direct == MP!MpConf({"ALT"}, MpSet)
           gone == DescClo(direct, MpSet)
           rem == Cardinality(gone)
           clr(x) == x \in direct \/ (x \in gone /\ Mut = "clear_delta_on_conflict")
       IN /\ txUpd + 1 + rem <= MaxTxUpd
          /\ tip' = "compConf"
          /\ valTip' = IF Mut = "no_val_notify" THEN valTip ELSE "compConf"
          /\ pInMp' = (pInMp /\ "P" \notin gone)
          /\ c1InMp' = (c1InMp /\ "C1" \notin gone)
          /\ c2InMp' = (c2InMp /\ "C2" \notin gone)
          /\ deltaP' = IF clr("P") THEN 0 ELSE deltaP
          /\ deltaC1' = IF clr("C1") THEN 0 ELSE deltaC1
          /\ deltaC2' = IF clr("C2") THEN 0 ELSE deltaC2
          /\ txUpd' = txUpd + 1 + rem
          /\ lastRes' = "blk_ok"
          /\ catcherState' = CatcherBlockChecked(vsSubs, catcherTarget, catcherState, "compConf")
          /\ UNCHANGED <<alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd, vsSubs, vsSyncActive, subPhase, catcherTarget, subOutcome>>

ReorgToFork ==
    /\ minDiff
    /\ bailoutPool = 0
    /\ ~nfInMp
    /\ ~clockMinDiff
    /\ UNCHANGED <<txWeight, txAdjWeight, tmplMode, bailoutPool, tmplSkips, nfInMp, clockMinDiff, minDiff>>
    /\ subPhase = "idle"
    /\ (tip \in {"comp", "compConf"} \/ (tip = "mined" /\ minedOn = "base"))
    /\ IF tip = "mined"
       THEN LET add == Cardinality(minedTxs \ MpSet)
            IN /\ txUpd + 3 + add <= MaxTxUpd
               /\ tip' = "fork2"
               /\ valTip' = IF Mut = "no_val_notify" THEN valTip ELSE "fork2"
               /\ pInMp' = (pInMp \/ ("P" \in minedTxs))
               /\ c1InMp' = (c1InMp \/ ("C1" \in minedTxs))
               /\ c2InMp' = (c2InMp \/ ("C2" \in minedTxs))
               /\ sInMp' = (sInMp \/ ("S" \in minedTxs))
               /\ txUpd' = txUpd + 3 + add
               /\ lastRes' = "reorg_ok"
               /\ UNCHANGED <<deltaP, deltaC1, deltaC2, alt, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd>>
               /\ UNCHANGED catcherVars
       ELSE LET add == IF tip = "compConf" THEN 1 ELSE 0
            IN /\ txUpd + 3 + add <= MaxTxUpd
               /\ tip' = "fork2"
               /\ valTip' = IF Mut = "no_val_notify" THEN valTip ELSE "fork2"
               /\ alt' = IF tip = "compConf" THEN "mp" ELSE alt
               /\ txUpd' = txUpd + 3 + add
               /\ lastRes' = "reorg_ok"
               /\ UNCHANGED <<pInMp, c1InMp, c2InMp, sInMp, deltaP, deltaC1, deltaC2, minedOn, minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd>>
               /\ UNCHANGED catcherVars

Next ==
    \/ SubmitP
    \/ SubmitC1
    \/ SubmitC2
    \/ SubmitS
    \/ StageNonFinal
    \/ FillBailoutPool
    \/ FillBailoutPoolExact
    \/ PrioritiseC1Lo
    \/ PrioritiseC1Hi
    \/ PrioritiseP
    \/ DeprioritiseC2
    \/ PrioritisePMin
    \/ PrioritiseC1Eq
    \/ PrioritiseC1Bw
    \/ CreateNewTemplate
    \/ CreateNewTemplateTight
    \/ CreateNewTemplateExactWeight
    \/ CreateNewTemplateSigopCap
    \/ CreateNewTemplateMinWeight
    \/ CreateNewTemplateBailout
    \/ CreateNewTemplateBailoutEq
    \/ InterruptWait
    \/ AdvanceClockMinDiff
    \/ WaitNext
    \/ WaitNextExactFee
    \/ WaitNextMaxFee
    \/ WaitNextZeroFee
    \/ WaitNextTipFast
    \/ SubmitInvalidSolution
    \/ SubmitSolution
    \/ SubmitBlockRegister
    \/ SubmitBlockProcess
    \/ SubmitBlockChecked
    \/ SubmitBlockUnregister
    \/ MineCompEmpty
    \/ MineCompConf
    \/ ReorgToFork

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(SubmitBlockProcess)
    /\ WF_vars(SubmitBlockChecked)
    /\ WF_vars(SubmitBlockUnregister)

TypeOK ==
    /\ tip \in Tips
    /\ valTip \in Tips
    /\ pInMp \in BOOLEAN
    /\ c1InMp \in BOOLEAN
    /\ c2InMp \in BOOLEAN
    /\ sInMp \in BOOLEAN
    /\ nfInMp \in BOOLEAN
    /\ deltaP \in {0, 1, 2}
    /\ deltaC1 \in {0, 1, 2, 3, 4}
    /\ deltaC2 \in {-1, 0}
    /\ alt \in {"out", "mp", "gone"}
    /\ minedOn \in Tips \cup {"none"}
    /\ minedTxs \subseteq MineableTxs
    /\ tmplPrev \in Tips
    /\ tmplTxs \subseteq MineableTxs
    /\ tmplSkips \in 0..(MaxConsecutiveFailures + BailoutPoolSize + Cardinality(AllTxs))
    /\ tmplIntr \in BOOLEAN
    /\ tmplSubd \in BOOLEAN
    /\ txUpd \in 0..MaxTxUpd
    /\ lastRes \in Results
    /\ vsSubs \subseteq VsSubsSet
    /\ vsSyncActive \in BOOLEAN
    /\ subPhase \in SubPhases
    /\ catcherTarget \in CatcherTargets
    /\ catcherState \in CatcherStates
    /\ subOutcome \in SubOutcomes
    /\ txWeight = TxWeightInit
    /\ txAdjWeight = TxAdjWeightInit
    /\ tmplMode \in TmplModes
    /\ bailoutPool \in {0, BailoutPoolExact, BailoutPoolSize}
    /\ clockMinDiff \in BOOLEAN
    /\ minDiff = AllowMinDiff

ComponentInvs ==
    /\ MP!AbsNoConflicts
    /\ MN!AbsTypeOK
    /\ MM!AbsTypeOK
    /\ MM!AbsTopologicalSelected
    /\ ((tmplMode = "full" /\ bailoutPool = 0 /\ ~nfInMp) =>
        LET mf == ModFeeMap(deltaP, deltaC1, deltaC2)
            vsz == [t \in AllTxs |-> VSizeOf(t)]
            rem == MpAll \ CandTxs
        IN \A t \in rem :
            LET anc == AncClo({t}, rem)
            IN MM!AbsBumpFeeForTarget(BlockMinFeePerK, SumOf(anc, vsz), SumOf(anc, mf), vsz[t], mf[t]) > 0)
    /\ VS!AbsTypeOK

CatcherUnregisteredAfterSubmitInv ==
    subPhase = "idle" => "catcher" \notin vsSubs

CatcherLifecycleInv ==
    /\ (subPhase = "idle" => (~vsSyncActive /\ catcherTarget = "none" /\ catcherState = "none" /\ subOutcome = "none"))
    /\ (subPhase \in {"registered", "checked", "done"} => ("catcher" \in vsSubs /\ catcherTarget = "mined"))
    /\ (vsSyncActive <=> subPhase = "checked")
    /\ (catcherState = "valid" => (subPhase = "done" /\ subOutcome = "ok" /\ tip = "mined"))

ValTipTracksTip == valTip = tip

TemplateTopological ==
    \A t \in tmplTxs : MP!MpParent("P", t) =>
        ("P" \in tmplTxs \/ (tmplPrev = "mined" /\ "P" \in minedTxs))

TemplateNoDoubleConfirm ==
    /\ (tmplPrev = "mined" => tmplTxs \cap minedTxs = {})
    /\ (tmplPrev = "compConf" => tmplTxs \cap Txs = {})

MempoolConsistentWithTip ==
    /\ (AltConfirmed => (MpSet \cap Txs) = {})
    /\ MP!AbsNoConflicts
    /\ (tip = "mined" => MpSet \cap minedTxs = {})
    /\ ((~pInMp /\ ~PConfirmed) => {t \in MpSet : MP!MpParent("P", t)} = {})

NoPrioOnConfirmed ==
    lastRes = "sub_ok" =>
        /\ (PConfirmed => deltaP = 0)
        /\ (C1Confirmed => deltaC1 = 0)
        /\ (C2Confirmed => deltaC2 = 0)

SigopChunkNotFalselySkipped ==
    (lastRes = "tmpl_new"
     /\ bailoutPool = 0
     /\ sInMp
     /\ tmplTxs = {}
     /\ TmplReservedWeight(tmplMode) + txWeight["S"] < TmplMaxWeight(tmplMode)
     /\ TmplReservedSigOps(tmplMode) + TxSigOps["S"] < MaxBlockSigOpsCost
     /\ ~BelowBlockMinFee({"S"}, ModFeeMap(deltaP, deltaC1, deltaC2)))
    => FALSE

BailoutWorkBounded ==
    tmplMode \in {"min", "bailout"} =>
        /\ tmplSkips <= (1 + Cardinality(tmplTxs)) * MaxConsecutiveFailures + 1
        /\ CandSkips <= (1 + Cardinality(CandTxs)) * MaxConsecutiveFailures + 1

NoPrioritiseWaitNextBlindspot ==
    ~(lastRes = "wait_null"
      /\ tip = tmplPrev
      /\ ~tmplIntr
      /\ CandTxs # tmplTxs
      /\ ModFee(CandTxs, deltaP, deltaC1, deltaC2) >= BaseFee(tmplTxs) + FeeThresh)

TemplateFinalAndWithinLimits ==
    (lastRes \in {"tmpl_new", "wait_new"} /\ subPhase = "idle") =>
        /\ "NF" \notin tmplTxs
        /\ (tmplTxs # {} => TmplReservedWeight(tmplMode) + SumOf(tmplTxs, txWeight) < TmplMaxWeight(tmplMode))
        /\ (tmplTxs # {} => TmplReservedSigOps(tmplMode) + SumOf(tmplTxs, TxSigOps) < MaxBlockSigOpsCost)
        /\ (tmplPrev = tip => tmplTxs \subseteq MpAll)

WaitNextTipFreshness ==
    (lastRes = "wait_new" /\ subPhase = "idle") =>
        /\ tmplPrev = tip
        /\ ~tmplSubd
        /\ (tip = "mined" => tmplTxs \cap minedTxs = {})
        /\ tmplTxs \subseteq MpAll

NoEligibleHighFeeChunkDropped ==
    (lastRes = "tmpl_new" /\ bailoutPool = 0 /\ ~nfInMp) =>
        LET mf == ModFeeMap(deltaP, deltaC1, deltaC2)
            wUsed == TmplReservedWeight(tmplMode) + SumOf(tmplTxs, txWeight)
            sUsed == TmplReservedSigOps(tmplMode) + SumOf(tmplTxs, TxSigOps)
        IN \A c \in ChunksOf(MpAll, mf) :
            ((c \cap tmplTxs = {})
             /\ (AncClo(c, MpAll) \ c \subseteq tmplTxs)
             /\ ~BelowBlockMinFee(c, mf)
             /\ TestChunkTransactions(c)
             /\ wUsed + ChunkWeight(c) < TmplMaxWeight(tmplMode)
             /\ sUsed + ChunkSigOps(c) < MaxBlockSigOpsCost)
            => FALSE

NoNonPositiveModFeeChunkMined ==
    lastRes \in {"tmpl_new", "wait_new"} =>
        LET mf == ModFeeMap(deltaP, deltaC1, deltaC2)
        IN \A c \in ChunksOf(tmplTxs, mf) : SumOf(c, mf) > 0

SubmitBlockEventuallyFinishes ==
    (subPhase # "idle") ~> (subPhase = "idle" /\ "catcher" \notin vsSubs)

WWaitNextZeroFeeDropsOnDeprio ==
    ~(lastRes = "wait_null"
      /\ tip = tmplPrev
      /\ deltaC2 = -1
      /\ c2InMp
      /\ BaseFee(CandTxs) < BaseFee(tmplTxs))

WReorgDropsConfirmedPrio == ~(tip = "fork2" /\ "C1" \in minedTxs /\ c1InMp /\ deltaC1 = 0)

WConflictDescKeepsDelta == ~(tip = "compConf" /\ ~c1InMp /\ deltaC1 > 0)

WRbfReplacedKeepsDelta == ~(lastRes = "sib_evict" /\ ((~c1InMp /\ deltaC1 > 0) \/ (~c2InMp /\ deltaC2 < 0)))

WCpfpPrioBlock == ~(tip = "mined" /\ minedTxs = {"P", "C1"})
WWaitNextWakesOnC2 == ~(lastRes = "wait_new" /\ tip = "base" /\ tmplTxs = {"P", "C2"})
WWaitNextWakesOnTip == ~(lastRes = "wait_new" /\ tip = "fork2")
WReorgTruc3TxCluster == ~(tip = "fork2" /\ pInMp /\ c1InMp /\ c2InMp /\ tmplTxs = {"P", "C1", "C2"})
WPrioBlocksRbf == ~(lastRes = "rbf_fail" /\ c1InMp /\ deltaC1 = 2)
WDeprioPoisonResubmit == ~(lastRes = "fee_fail" /\ deltaC2 = -1)
WSubmitCompInconcDup == ~(tip = "comp" /\ tmplSubd /\ lastRes = "sub_dup")
WPostReorgTrucSubmit == ~(lastRes = "sub_ok" /\ minedOn = "fork2" /\ minedTxs = Txs)
WConflictDeltaReturns == ~(tip = "fork2" /\ alt = "gone" /\ c1InMp /\ deltaC1 > 0 /\ lastRes = "mp_ok")
WDeprioCoinbaseFallback == ~(pInMp /\ c2InMp /\ deltaC2 = -1 /\ lastRes = "tmpl_new" /\ tmplTxs = {})
WNoRbfRelayFail == ~(lastRes = "rbf_relay_fail")
WNoMinFeerateChunk == ~(lastRes = "tmpl_new" /\ deltaP = 2 /\ tmplTxs = {"P"})
WNoTightChunkSkip == ~(lastRes = "tmpl_new" /\ tmplMode = "tight" /\ pInMp /\ c2InMp /\ tmplTxs = {})
WNoCatcherChecked == ~(AllowCatcherSteps /\ subPhase = "idle" /\ "catcher" \notin vsSubs /\ lastRes = "sub_ok")

MaxMempoolTxs == Cardinality(MpAll)
MaxTemplateTxs == Cardinality(tmplTxs)
MaxMinedTxs == Cardinality(minedTxs)
MaxTxUpdates == txUpd
====
