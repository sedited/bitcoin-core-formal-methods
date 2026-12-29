---- MODULE FeeBump ----
EXTENDS Naturals, Integers, FiniteSets, Util, BlockTree

CONSTANTS
    OrigMode,
    HasExtraConf,
    HasUnconfCoin,
    AllowPrioritise,
    AllowDesc,
    AllowChain,
    AllowEvict,
    RateSet,
    FixMarkReplaced,
    FixFeeCheck,
    FixPrioritiseFee,
    Mut

VARIABLES
    hdr,
    failed,
    chainTip,
    mp,
    mpDelta,
    mmInBlock,
    mmRem,
    mmReady,
    mmLastBumpFee,
    origState,
    replacedBy,
    diskReplacedBy,
    bumpStage,
    bumpRate,
    bumpFee,
    bumpVsize,
    bumpHasChange,
    bumpChangeVal,
    bumpExtraCoin,
    bumpReusesOld,
    bumpLocktime,
    bumpDeltaSnap,
    bumpWalletState,
    diskBumpState

vars == <<
    hdr, failed, chainTip, mp, mpDelta,
    mmInBlock, mmRem, mmReady, mmLastBumpFee,
    origState, replacedBy, diskReplacedBy,
    bumpStage, bumpRate, bumpFee, bumpVsize,
    bumpHasChange, bumpChangeVal, bumpExtraCoin, bumpReusesOld, bumpLocktime, bumpDeltaSnap,
    bumpWalletState, diskBumpState
>>

TX_PARENT == 0
TX_ORIG == 1
TX_BUMP == 2
TX_DESC == 3
TX_UNCONF == 4
TXS == 0..4
BLOCKS == 0..(N - 1)

BASE_HEIGHT == 101
INC_RELAY_PER_K == 100
MIN_RELAY_PER_K == 100
WALLET_INC_PER_K == 5000
MIN_VIABLE_CHANGE == 681

VSIZE_1I_1O == 110
VSIZE_1I_2O == 141
VSIZE_2I_2O == 208

U1_VAL == 200000
U2_VAL == 100000
UNCONF_VAL == 100000
PARENT_FEE == 300
PARENT_VSIZE == 141

OrigRecipVal ==
    CASE OrigMode = "normal" -> 195000
      [] OrigMode = "two_change" -> 0
      [] OTHER -> 150000

OrigChangeVal ==
    CASE OrigMode = "normal" -> 3000
      [] OrigMode = "two_change" -> 199400
      [] OTHER -> 48000

OrigFee ==
    CASE OrigMode = "two_change" -> 600
      [] OTHER -> 2000

OrigVsize == VSIZE_1I_2O

OrigDeltaVal ==
    CASE OrigMode = "cpfp" -> 6000
      [] OTHER -> 5000

ParentDeltaVal == 4000

OrigIn == IF OrigMode = "cpfp" THEN {"p0"} ELSE {"u1"}

BumpIn ==
    LET base == IF bumpReusesOld THEN OrigIn ELSE {}
        extra == CASE bumpExtraCoin = "conf" -> {"u2"}
                   [] bumpExtraCoin = "unconf" -> {"uu"}
                   [] OTHER -> {}
    IN base \cup extra

MpIn == [t \in TXS |->
    CASE t = TX_PARENT -> {"ep"}
      [] t = TX_ORIG -> OrigIn
      [] t = TX_BUMP -> IF Mut = "drop_old_input" THEN {"alt"} ELSE OrigIn
      [] t = TX_DESC -> {"o0"}
      [] OTHER -> {"eu"}]

MpSize == [t \in TXS |->
    CASE t = TX_PARENT -> PARENT_VSIZE
      [] t = TX_ORIG -> OrigVsize
      [] t = TX_BUMP -> VSIZE_1I_2O
      [] t = TX_DESC -> VSIZE_1I_1O
      [] OTHER -> VSIZE_1I_1O]

TxOut == [t \in TXS |->
    CASE t = TX_PARENT -> {"p0"}
      [] t = TX_ORIG -> {"o0"}
      [] t = TX_BUMP -> {"b0"}
      [] t = TX_DESC -> {"d0"}
      [] OTHER -> {"uu"}]

TxSize == [t \in TXS |->
    CASE t = TX_PARENT -> PARENT_VSIZE
      [] t = TX_ORIG -> OrigVsize
      [] t = TX_BUMP -> IF bumpVsize > 0 THEN bumpVsize ELSE VSIZE_1I_2O
      [] t = TX_DESC -> VSIZE_1I_1O
      [] OTHER -> VSIZE_1I_1O]

TxModFee == [t \in TXS |->
    CASE t = TX_PARENT -> PARENT_FEE + mpDelta[TX_PARENT]
      [] t = TX_ORIG -> OrigFee + mpDelta[TX_ORIG]
      [] t = TX_BUMP -> bumpFee + mpDelta[TX_BUMP]
      [] t = TX_DESC -> 1000
      [] OTHER -> 1000]

MpDeps(P) == {<<a, b>> \in P \X P : TxOut[a] \cap MpIn[b] # {}}

CurHeight == BASE_HEIGHT + Height[chainTip]

ParentConfirmed == OrigMode = "cpfp" /\ chainTip = 1
OrigConfirmed == OrigMode # "cpfp" /\ chainTip = 1

U1SpentConfirmed == OrigConfirmed
U1SpentMempool == OrigMode # "cpfp" /\ (TX_ORIG \in mp \/ (TX_BUMP \in mp /\ bumpReusesOld))
U1SpentNonMempool ==
    OrigMode # "cpfp"
    /\ (origState = "INACTIVE" \/ (bumpWalletState = "INACTIVE" /\ bumpReusesOld))

U2SpentMempool == TX_BUMP \in mp /\ bumpExtraCoin = "conf"
U2SpentNonMempool == bumpWalletState = "INACTIVE" /\ bumpExtraCoin = "conf"

TrustedBalSat ==
    LET bU1 == IF OrigMode # "cpfp" /\ ~U1SpentConfirmed /\ ~U1SpentMempool /\ ~U1SpentNonMempool THEN U1_VAL ELSE 0
        bU2 == IF HasExtraConf /\ ~U2SpentMempool /\ ~U2SpentNonMempool THEN U2_VAL ELSE 0
        bP0 == IF OrigMode = "cpfp" /\ ParentConfirmed /\ TX_ORIG \notin mp /\ origState # "INACTIVE" /\ TX_BUMP \notin mp /\ bumpWalletState # "INACTIVE" THEN U1_VAL ELSE 0
        origTrusted == origState = "CONFIRMED" \/ (origState = "IN_MEMPOOL" /\ (OrigMode # "cpfp" \/ ParentConfirmed))
        bOrig == IF origTrusted THEN OrigChangeVal ELSE 0
        bumpTrusted == bumpWalletState = "IN_MEMPOOL" /\ (OrigMode # "cpfp" \/ ParentConfirmed) /\ bumpExtraCoin # "unconf"
        bBump == IF bumpTrusted THEN bumpChangeVal ELSE 0
    IN bU1 + bU2 + bP0 + bOrig + bBump

UntrustedBalSat ==
    LET uUnconf == IF HasUnconfCoin /\ TX_UNCONF \in mp /\ ~(TX_BUMP \in mp /\ bumpExtraCoin = "unconf") /\ ~(bumpWalletState = "INACTIVE" /\ bumpExtraCoin = "unconf") THEN UNCONF_VAL ELSE 0
        uP0 == IF OrigMode = "cpfp" /\ TX_PARENT \in mp /\ TX_ORIG \notin mp /\ origState # "INACTIVE" /\ TX_BUMP \notin mp /\ bumpWalletState # "INACTIVE" THEN U1_VAL ELSE 0
        uOrig == IF OrigMode = "cpfp" /\ ~ParentConfirmed /\ origState = "IN_MEMPOOL" THEN OrigChangeVal ELSE 0
        uBump == IF bumpWalletState = "IN_MEMPOOL" /\ ((OrigMode = "cpfp" /\ ~ParentConfirmed) \/ bumpExtraCoin = "unconf") THEN bumpChangeVal ELSE 0
    IN uUnconf + uP0 + uOrig + uBump

CS == INSTANCE ChainSelect_If WITH
    N <- N,
    Par <- Par,
    W <- W,
    absHdr <- hdr,
    absData <- hdr,
    absFailed <- failed,
    absTip <- chainTip

MP == INSTANCE Mempool_If WITH
    Txs <- TXS,
    In <- MpIn,
    Out <- TxOut,
    Truc <- {},
    Size <- MpSize,
    MaxCluster <- 10,
    MaxPool <- 10,
    MaxBytes <- 0,
    TrucMax <- 0,
    TrucChildMax <- 0,
    absMp <- mp,
    absDeps <- MpDeps(mp),
    absDelta <- mpDelta,
    absMinFee <- <<MIN_RELAY_PER_K, 1000>>

MM == INSTANCE MiniMiner_If WITH
    Txs <- TXS,
    absMp <- mp,
    absDeps <- MpDeps(mp),
    absFee <- TxModFee,
    absSize <- TxSize,
    absReady <- mmReady,
    absInBlock <- mmInBlock,
    absRem <- mmRem,
    absIncOrder <- [t \in TXS |-> IF t \in mmInBlock THEN 0 ELSE -1]

WR == INSTANCE WalletReorg_If WITH
    N <- N,
    absTip <- chainTip,
    absTrustedBal <- Min(10, TrustedBalSat \div 50000),
    absUntrustedBal <- Min(10, UntrustedBalSat \div 50000),
    absTxnActive <- FALSE,
    absDurableKv <- [k \in {0, 1} |-> IF k = 0 THEN diskReplacedBy ELSE diskBumpState]

FeeFor(perK, vsz) == MM!CeilDivK(perK * vsz)

ParentNeedsBump(perK) ==
    /\ OrigMode = "cpfp"
    /\ TX_PARENT \in mp
    /\ (PARENT_FEE + mpDelta[TX_PARENT]) < FeeFor(perK, PARENT_VSIZE)

CalcMiniMinerBumpFee(perK) ==
    IF Mut = "ignore_miniminer_bump" \/ ~ParentNeedsBump(perK) THEN 0
    ELSE MM!AbsBumpFeeForTarget(perK, PARENT_VSIZE, PARENT_FEE + mpDelta[TX_PARENT], PARENT_VSIZE, PARENT_FEE + mpDelta[TX_PARENT])

CalcMmInBlock(perK) ==
    IF OrigMode = "cpfp" /\ TX_PARENT \in mp /\ ~ParentNeedsBump(perK) THEN {TX_PARENT} ELSE {}

CalcMmRem(perK) ==
    IF OrigMode = "cpfp" /\ TX_PARENT \in mp /\ ParentNeedsBump(perK) THEN {TX_PARENT} ELSE {}

PrecondOK ==
    /\ (Mut = "skip_desc_check" \/ TX_DESC \notin mp)
    /\ (Mut = "skip_mined_check" \/ origState # "CONFIRMED")
    /\ replacedBy = 0

CanBeBumped ==
    /\ TX_DESC \notin mp
    /\ origState # "CONFIRMED"
    /\ replacedBy = 0

EstFeeRatePerK(oldBase) ==
    ((oldBase * 1000) \div OrigVsize) + 1 + WALLET_INC_PER_K

EffectiveOldFee ==
    IF FixPrioritiseFee /\ TX_ORIG \in mp THEN OrigFee + mpDelta[TX_ORIG] ELSE OrigFee

RatePerK(r) ==
    IF r = 0 THEN EstFeeRatePerK(EffectiveOldFee) ELSE r * 1000

EvalCreate(r) ==
    LET perK == RatePerK(r)
        mmBf == CalcMiniMinerBumpFee(perK)
        oldRef == EffectiveOldFee
        maxSz == OrigVsize
        chkNewTotal == FeeFor(perK, maxSz) + mmBf
        chkMinTotal == oldRef + FeeFor(INC_RELAY_PER_K, maxSz)
        chkRateOk == (r = 0) \/ (perK >= MIN_RELAY_PER_K /\ chkNewTotal >= chkMinTotal)
        twoChgFee == FeeFor(perK, VSIZE_1I_1O)
        twoChgOk == ~FixFeeCheck \/ twoChgFee >= oldRef + FeeFor(INC_RELAY_PER_K, VSIZE_1I_1O)
        nonInFee == FeeFor(perK, 42)
        selTarget == OrigRecipVal + nonInFee
        u1Eff == U1_VAL - FeeFor(perK, 68) - mmBf
        chgFee == FeeFor(perK, 31)
        needExtra == OrigMode # "two_change" /\ u1Eff < selTarget
        canExtraConf == HasExtraConf
        canExtraUnconf == ~HasExtraConf /\ HasUnconfCoin /\ TX_UNCONF \in mp /\ Mut = "allow_unconf_input"
        extraOk == ~needExtra \/ canExtraConf \/ canExtraUnconf
        extraKind == IF ~needExtra THEN "none" ELSE IF canExtraConf THEN "conf" ELSE "unconf"
        rawChg1 == u1Eff - selTarget - chgFee
        dropChg == OrigMode # "two_change" /\ ~needExtra /\ rawChg1 < MIN_VIABLE_CHANGE /\ Mut # "keep_dust_change"
        vsz == CASE OrigMode = "two_change" -> VSIZE_1I_1O
                 [] needExtra -> VSIZE_2I_2O
                 [] dropChg -> VSIZE_1I_1O
                 [] OTHER -> VSIZE_1I_2O
        fee == CASE OrigMode = "two_change" -> twoChgFee
                 [] needExtra -> FeeFor(perK, VSIZE_2I_2O) + mmBf
                 [] dropChg -> U1_VAL - OrigRecipVal
                 [] OTHER -> FeeFor(perK, VSIZE_1I_2O) + mmBf
        hasChg == (OrigMode # "two_change") /\ ~dropChg
        chgVal == CASE OrigMode = "two_change" -> U1_VAL - fee
                    [] needExtra -> U1_VAL + U2_VAL - OrigRecipVal - fee
                    [] dropChg -> 0
                    [] OTHER -> U1_VAL - OrigRecipVal - fee
        finalOk == PrecondOK /\ chkRateOk /\ extraOk /\ (OrigMode # "two_change" \/ twoChgOk)
    IN [ok |-> finalOk, fee |-> fee, vsz |-> vsz, hasChg |-> hasChg, chgVal |-> chgVal,
        extra |-> extraKind, mmBf |-> mmBf, mmIn |-> CalcMmInBlock(perK), mmR |-> CalcMmRem(perK)]

MempoolAcceptsBump ==
    IF OrigMode = "cpfp" /\ TX_PARENT \notin mp /\ ~ParentConfirmed THEN FALSE
    ELSE IF TX_ORIG \in mp THEN
        /\ bumpFee >= (OrigFee + mpDelta[TX_ORIG]) + FeeFor(INC_RELAY_PER_K, bumpVsize)
        /\ bumpFee > OrigFee + mpDelta[TX_ORIG]
    ELSE
        bumpFee >= FeeFor(MIN_RELAY_PER_K, bumpVsize)

Init ==
    /\ hdr = {0}
    /\ failed = {}
    /\ chainTip = 0
    /\ mp = {TX_ORIG}
            \cup (IF OrigMode = "cpfp" THEN {TX_PARENT} ELSE {})
            \cup (IF HasUnconfCoin THEN {TX_UNCONF} ELSE {})
    /\ mpDelta = [t \in TXS |-> 0]
    /\ mmInBlock = {}
    /\ mmRem = {}
    /\ mmReady = TRUE
    /\ mmLastBumpFee = 0
    /\ origState = "IN_MEMPOOL"
    /\ replacedBy = 0
    /\ diskReplacedBy = 0
    /\ bumpStage = "none"
    /\ bumpRate = -1
    /\ bumpFee = 0
    /\ bumpVsize = 0
    /\ bumpHasChange = FALSE
    /\ bumpChangeVal = 0
    /\ bumpExtraCoin = "none"
    /\ bumpReusesOld = TRUE
    /\ bumpLocktime = 0
    /\ bumpDeltaSnap = -1
    /\ bumpWalletState = "NONE"
    /\ diskBumpState = 0

CreateBump(r) ==
    /\ r \in RateSet
    /\ bumpStage = "none"
    /\ LET res == EvalCreate(r)
       IN /\ res.ok
          /\ bumpStage' = "created"
          /\ bumpRate' = r
          /\ bumpFee' = res.fee
          /\ bumpVsize' = res.vsz
          /\ bumpHasChange' = res.hasChg
          /\ bumpChangeVal' = res.chgVal
          /\ bumpExtraCoin' = res.extra
          /\ bumpReusesOld' = (Mut # "drop_old_input")
          /\ bumpLocktime' = IF Mut = "zero_locktime" THEN 0 ELSE BASE_HEIGHT
          /\ bumpDeltaSnap' = IF TX_ORIG \in mp THEN mpDelta[TX_ORIG] ELSE -1
          /\ mmInBlock' = res.mmIn
          /\ mmRem' = res.mmR
          /\ mmReady' = FALSE
          /\ mmLastBumpFee' = res.mmBf
    /\ UNCHANGED <<hdr, failed, chainTip, mp, mpDelta, origState, replacedBy, diskReplacedBy, bumpWalletState, diskBumpState>>

CreateBumpRejected(r) ==
    /\ r \in RateSet
    /\ bumpStage = "none"
    /\ ~EvalCreate(r).ok
    /\ UNCHANGED vars

SignBump ==
    /\ bumpStage = "created"
    /\ Mut # "stall_sign"
    /\ bumpStage' = "signed"
    /\ UNCHANGED <<
        hdr, failed, chainTip, mp, mpDelta,
        mmInBlock, mmRem, mmReady, mmLastBumpFee,
        origState, replacedBy, diskReplacedBy,
        bumpRate, bumpFee, bumpVsize, bumpHasChange, bumpChangeVal,
        bumpExtraCoin, bumpReusesOld, bumpLocktime, bumpDeltaSnap,
        bumpWalletState, diskBumpState
       >>

CommitBump ==
    /\ bumpStage = "signed"
    /\ Mut # "stall_commit"
    /\ PrecondOK
    /\ LET accepted == MempoolAcceptsBump
           newMp == IF accepted THEN (IF bumpReusesOld THEN (mp \ {TX_ORIG}) \cup {TX_BUMP} ELSE mp \cup {TX_BUMP}) ELSE mp
           newOrigSt == IF accepted /\ bumpReusesOld /\ origState = "IN_MEMPOOL" THEN "INACTIVE" ELSE origState
           doMarkRepl == accepted \/ ~FixMarkReplaced
           newRepl == IF doMarkRepl THEN 1 ELSE replacedBy
           newDiskRepl == IF doMarkRepl /\ Mut # "no_persist_replaced" THEN 1 ELSE diskReplacedBy
           newBumpWSt == IF accepted THEN "IN_MEMPOOL" ELSE "INACTIVE"
       IN /\ bumpStage' = "committed"
          /\ mp' = newMp
          /\ origState' = newOrigSt
          /\ replacedBy' = newRepl
          /\ diskReplacedBy' = newDiskRepl
          /\ bumpWalletState' = newBumpWSt
          /\ diskBumpState' = 1
          /\ mmInBlock' = mmInBlock \cap newMp
          /\ mmRem' = mmRem \cap newMp
    /\ UNCHANGED <<
        hdr, failed, chainTip, mpDelta, mmReady, mmLastBumpFee,
        bumpRate, bumpFee, bumpVsize, bumpHasChange, bumpChangeVal,
        bumpExtraCoin, bumpReusesOld, bumpLocktime, bumpDeltaSnap
       >>

CommitBumpRejected ==
    /\ bumpStage = "signed"
    /\ Mut # "stall_commit"
    /\ ~PrecondOK
    /\ bumpStage' = "none"
    /\ bumpRate' = -1
    /\ bumpFee' = 0
    /\ bumpVsize' = 0
    /\ bumpHasChange' = FALSE
    /\ bumpChangeVal' = 0
    /\ bumpExtraCoin' = "none"
    /\ bumpReusesOld' = TRUE
    /\ bumpLocktime' = 0
    /\ bumpDeltaSnap' = -1
    /\ UNCHANGED <<
        hdr, failed, chainTip, mp, mpDelta,
        mmInBlock, mmRem, mmReady, mmLastBumpFee,
        origState, replacedBy, diskReplacedBy,
        bumpWalletState, diskBumpState
       >>

PrioritiseOrig ==
    /\ AllowPrioritise
    /\ TX_ORIG \in mp
    /\ mpDelta[TX_ORIG] = 0
    /\ mpDelta' = [mpDelta EXCEPT ![TX_ORIG] = OrigDeltaVal]
    /\ UNCHANGED <<
        hdr, failed, chainTip, mp,
        mmInBlock, mmRem, mmReady, mmLastBumpFee,
        origState, replacedBy, diskReplacedBy,
        bumpStage, bumpRate, bumpFee, bumpVsize, bumpHasChange, bumpChangeVal,
        bumpExtraCoin, bumpReusesOld, bumpLocktime, bumpDeltaSnap,
        bumpWalletState, diskBumpState
       >>

PrioritiseParent ==
    /\ AllowPrioritise
    /\ OrigMode = "cpfp"
    /\ TX_PARENT \in mp
    /\ mpDelta[TX_PARENT] = 0
    /\ mpDelta' = [mpDelta EXCEPT ![TX_PARENT] = ParentDeltaVal]
    /\ UNCHANGED <<
        hdr, failed, chainTip, mp,
        mmInBlock, mmRem, mmReady, mmLastBumpFee,
        origState, replacedBy, diskReplacedBy,
        bumpStage, bumpRate, bumpFee, bumpVsize, bumpHasChange, bumpChangeVal,
        bumpExtraCoin, bumpReusesOld, bumpLocktime, bumpDeltaSnap,
        bumpWalletState, diskBumpState
       >>

AddDesc ==
    /\ AllowDesc
    /\ OrigMode # "two_change"
    /\ TX_ORIG \in mp
    /\ TX_DESC \notin mp
    /\ mp' = mp \cup {TX_DESC}
    /\ UNCHANGED <<
        hdr, failed, chainTip, mpDelta,
        mmInBlock, mmRem, mmReady, mmLastBumpFee,
        origState, replacedBy, diskReplacedBy,
        bumpStage, bumpRate, bumpFee, bumpVsize, bumpHasChange, bumpChangeVal,
        bumpExtraCoin, bumpReusesOld, bumpLocktime, bumpDeltaSnap,
        bumpWalletState, diskBumpState
       >>

EvictDesc ==
    /\ AllowDesc
    /\ TX_DESC \in mp
    /\ mp' = mp \ {TX_DESC}
    /\ UNCHANGED <<
        hdr, failed, chainTip, mpDelta,
        mmInBlock, mmRem, mmReady, mmLastBumpFee,
        origState, replacedBy, diskReplacedBy,
        bumpStage, bumpRate, bumpFee, bumpVsize, bumpHasChange, bumpChangeVal,
        bumpExtraCoin, bumpReusesOld, bumpLocktime, bumpDeltaSnap,
        bumpWalletState, diskBumpState
       >>

EvictOrig ==
    /\ AllowEvict
    /\ TX_ORIG \in mp
    /\ mp' = mp \ {TX_ORIG, TX_DESC}
    /\ origState' = "INACTIVE"
    /\ UNCHANGED <<
        hdr, failed, chainTip, mpDelta,
        mmInBlock, mmRem, mmReady, mmLastBumpFee,
        replacedBy, diskReplacedBy,
        bumpStage, bumpRate, bumpFee, bumpVsize, bumpHasChange, bumpChangeVal,
        bumpExtraCoin, bumpReusesOld, bumpLocktime, bumpDeltaSnap,
        bumpWalletState, diskBumpState
       >>

MineBlock1 ==
    /\ AllowChain
    /\ 1 \notin hdr
    /\ hdr' = {0, 1}
    /\ chainTip' = 1
    /\ IF OrigMode = "cpfp" THEN
           /\ mp' = mp \ {TX_PARENT}
           /\ mpDelta' = [mpDelta EXCEPT ![TX_PARENT] = 0]
           /\ mmInBlock' = mmInBlock \ {TX_PARENT}
           /\ mmRem' = mmRem \ {TX_PARENT}
           /\ UNCHANGED <<origState, bumpWalletState, diskBumpState>>
       ELSE
           /\ mp' = mp \ {TX_ORIG, TX_BUMP}
           /\ mpDelta' = [mpDelta EXCEPT ![TX_ORIG] = 0]
           /\ origState' = "CONFIRMED"
           /\ bumpWalletState' = IF bumpWalletState # "NONE" /\ bumpReusesOld THEN "CONFLICTED" ELSE bumpWalletState
           /\ diskBumpState' = IF bumpWalletState # "NONE" /\ bumpReusesOld THEN 1 ELSE diskBumpState
           /\ mmInBlock' = {}
           /\ mmRem' = {}
    /\ UNCHANGED <<
        failed, mmReady, mmLastBumpFee, replacedBy, diskReplacedBy,
        bumpStage, bumpRate, bumpFee, bumpVsize, bumpHasChange, bumpChangeVal,
        bumpExtraCoin, bumpReusesOld, bumpLocktime, bumpDeltaSnap
       >>

InvalidateBlock1 ==
    /\ AllowChain
    /\ chainTip = 1
    /\ 1 \notin failed
    /\ failed' = {1}
    /\ chainTip' = 0
    /\ IF OrigMode = "cpfp" THEN
           /\ mp' = mp \cup {TX_PARENT}
           /\ UNCHANGED <<origState, bumpWalletState, replacedBy, diskReplacedBy>>
       ELSE
           /\ mp' = mp \cup {TX_ORIG}
           /\ origState' = "IN_MEMPOOL"
           /\ bumpWalletState' = IF bumpWalletState = "CONFLICTED" THEN "INACTIVE" ELSE bumpWalletState
           /\ replacedBy' = IF FixMarkReplaced /\ TX_BUMP \notin mp THEN 0 ELSE replacedBy
           /\ diskReplacedBy' = IF FixMarkReplaced /\ TX_BUMP \notin mp THEN 0 ELSE diskReplacedBy
    /\ UNCHANGED <<
        hdr, mpDelta, mmInBlock, mmRem, mmReady, mmLastBumpFee,
        bumpStage, bumpRate, bumpFee, bumpVsize, bumpHasChange, bumpChangeVal,
        bumpExtraCoin, bumpReusesOld, bumpLocktime, bumpDeltaSnap, diskBumpState
       >>

ReconsiderBlock1 ==
    /\ AllowChain
    /\ 1 \in failed
    /\ failed' = {}
    /\ chainTip' = 1
    /\ IF OrigMode = "cpfp" THEN
           /\ mp' = mp \ {TX_PARENT}
           /\ mpDelta' = [mpDelta EXCEPT ![TX_PARENT] = 0]
           /\ mmInBlock' = mmInBlock \ {TX_PARENT}
           /\ mmRem' = mmRem \ {TX_PARENT}
           /\ UNCHANGED <<origState, bumpWalletState, diskBumpState>>
       ELSE
           /\ mp' = mp \ {TX_ORIG, TX_BUMP}
           /\ mpDelta' = [mpDelta EXCEPT ![TX_ORIG] = 0]
           /\ origState' = "CONFIRMED"
           /\ bumpWalletState' = IF bumpWalletState # "NONE" /\ bumpReusesOld THEN "CONFLICTED" ELSE bumpWalletState
           /\ diskBumpState' = IF bumpWalletState # "NONE" /\ bumpReusesOld THEN 1 ELSE diskBumpState
           /\ mmInBlock' = {}
           /\ mmRem' = {}
    /\ UNCHANGED <<
        hdr, mmReady, mmLastBumpFee, replacedBy, diskReplacedBy,
        bumpStage, bumpRate, bumpFee, bumpVsize, bumpHasChange, bumpChangeVal,
        bumpExtraCoin, bumpReusesOld, bumpLocktime, bumpDeltaSnap
       >>

AbandonBump ==
    /\ AllowEvict
    /\ bumpWalletState = "INACTIVE"
    /\ bumpWalletState' = "ABANDONED"
    /\ diskBumpState' = 2
    /\ UNCHANGED <<
        hdr, failed, chainTip, mp, mpDelta,
        mmInBlock, mmRem, mmReady, mmLastBumpFee,
        origState, replacedBy, diskReplacedBy,
        bumpStage, bumpRate, bumpFee, bumpVsize, bumpHasChange, bumpChangeVal,
        bumpExtraCoin, bumpReusesOld, bumpLocktime, bumpDeltaSnap
       >>

ReloadWallet ==
    /\ AllowEvict
    /\ bumpStage \in {"none", "committed"}
    /\ replacedBy' = diskReplacedBy
    /\ origState' =
         IF OrigConfirmed THEN "CONFIRMED"
         ELSE IF TX_ORIG \in mp THEN "IN_MEMPOOL"
         ELSE origState
    /\ bumpWalletState' =
         IF diskBumpState = 0 THEN "NONE"
         ELSE IF OrigConfirmed /\ bumpReusesOld THEN "CONFLICTED"
         ELSE IF TX_BUMP \in mp THEN "IN_MEMPOOL"
         ELSE IF diskBumpState = 2 THEN "ABANDONED"
         ELSE "INACTIVE"
    /\ UNCHANGED <<
        hdr, failed, chainTip, mp, mpDelta,
        mmInBlock, mmRem, mmReady, mmLastBumpFee,
        diskReplacedBy, bumpStage, bumpRate, bumpFee, bumpVsize,
        bumpHasChange, bumpChangeVal, bumpExtraCoin, bumpReusesOld, bumpLocktime, bumpDeltaSnap, diskBumpState
       >>

Next ==
    \/ \E r \in RateSet : CreateBump(r)
    \/ SignBump
    \/ CommitBump
    \/ CommitBumpRejected
    \/ PrioritiseOrig
    \/ PrioritiseParent
    \/ AddDesc
    \/ EvictDesc
    \/ EvictOrig
    \/ MineBlock1
    \/ InvalidateBlock1
    \/ ReconsiderBlock1
    \/ AbandonBump
    \/ ReloadWallet

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(SignBump)
    /\ WF_vars(CommitBump \/ CommitBumpRejected)

TypeOK ==
    /\ hdr \subseteq BLOCKS
    /\ 0 \in hdr
    /\ failed \subseteq hdr
    /\ 0 \notin failed
    /\ chainTip \in hdr \ failed
    /\ mp \subseteq TXS
    /\ DOMAIN mpDelta = TXS
    /\ \A t \in TXS : mpDelta[t] \in {0, 4000, 5000, 6000}
    /\ mmInBlock \subseteq mp
    /\ mmRem \subseteq mp
    /\ mmReady \in BOOLEAN
    /\ mmLastBumpFee \in Nat
    /\ origState \in {"IN_MEMPOOL", "CONFIRMED", "INACTIVE", "ABANDONED"}
    /\ replacedBy \in {0, 1}
    /\ diskReplacedBy \in {0, 1}
    /\ bumpStage \in {"none", "created", "signed", "committed"}
    /\ bumpRate \in RateSet \cup {-1}
    /\ bumpFee \in Nat
    /\ bumpVsize \in {0, VSIZE_1I_1O, VSIZE_1I_2O, VSIZE_2I_2O}
    /\ bumpHasChange \in BOOLEAN
    /\ bumpChangeVal \in Nat
    /\ bumpExtraCoin \in {"none", "conf", "unconf"}
    /\ bumpReusesOld \in BOOLEAN
    /\ bumpLocktime \in {0, BASE_HEIGHT}
    /\ bumpDeltaSnap \in {-1, 0, 5000, 6000}
    /\ bumpWalletState \in {"NONE", "IN_MEMPOOL", "INACTIVE", "ABANDONED", "CONFLICTED"}
    /\ diskBumpState \in {0, 1, 2}

ComponentInvs ==
    /\ CS!AbsTypeOK
    /\ MP!AbsTypeOK
    /\ MP!AbsNoConflicts
    /\ MM!AbsTypeOK
    /\ MM!AbsDisjointSelected
    /\ MM!AbsTopologicalSelected
    /\ WR!AbsTypeOK

NoDoublePay ==
    /\ ~(TX_ORIG \in mp /\ TX_BUMP \in mp)
    /\ ~(origState = "CONFIRMED" /\ bumpWalletState = "IN_MEMPOOL")

BumpReusesAllOldInputs ==
    bumpStage # "none" => OrigIn \subseteq BumpIn

NoNewUnconfirmedInputs ==
    bumpStage # "none" => bumpExtraCoin # "unconf"

LocktimeMonotonic ==
    bumpStage # "none" => bumpLocktime >= BASE_HEIGHT

ReplacedOnlyIfReplacementAccepted ==
    (replacedBy = 1 /\ TX_ORIG \in mp) => TX_BUMP \in mp

ValidBumpMeetsRbfRules ==
    (bumpStage \in {"created", "signed"} /\ TX_ORIG \in mp /\ mpDelta[TX_ORIG] = bumpDeltaSnap) =>
        bumpFee >= (OrigFee + mpDelta[TX_ORIG]) + FeeFor(INC_RELAY_PER_K, bumpVsize)

WalletBalanceConsistent ==
    /\ TrustedBalSat >= 0
    /\ UntrustedBalSat >= 0
    /\ WR!TotalWalletBal(Min(10, TrustedBalSat \div 50000), Min(10, UntrustedBalSat \div 50000)) <= 10
    /\ (origState = "IN_MEMPOOL") <=> (TX_ORIG \in mp)
    /\ (bumpWalletState = "IN_MEMPOOL") <=> (TX_BUMP \in mp)
    /\ (origState = "CONFIRMED") <=> OrigConfirmed

ComponentSteps ==
    /\ CS!AbsBatchStepSpec
    /\ MP!AbsStepSpec

PendingBumpResolves ==
    [](bumpStage \in {"created", "signed"} => <>(bumpStage \in {"none", "committed"}))

SignedBumpEventuallyResolves ==
    [](bumpStage = "signed" => <>(bumpStage \in {"none", "committed"}))

WNoChangeDrop ==
    ~(bumpStage = "committed" /\ OrigMode = "normal" /\ ~bumpHasChange /\ TX_BUMP \in mp)

WNoExtraConfCoin ==
    ~(bumpStage = "committed" /\ bumpExtraCoin = "conf" /\ TX_BUMP \in mp)

WNoReorgRecovery ==
    ~(chainTip = 0 /\ 1 \in failed /\ bumpStage = "committed" /\ TX_BUMP \in mp)

WNoCpfpBump ==
    ~(OrigMode = "cpfp" /\ bumpStage = "committed" /\ mmLastBumpFee > 0 /\ TX_BUMP \in mp)

WNoBrickedAfterAbandon ==
    ~(replacedBy = 1 /\ TX_ORIG \in mp /\ bumpWalletState = "ABANDONED" /\ ~CanBeBumped)

====
