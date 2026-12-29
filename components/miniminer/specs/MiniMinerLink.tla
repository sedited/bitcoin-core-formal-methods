---- MODULE MiniMinerLink ----
EXTENDS MiniMiner

VARIABLES act, obs

ObsOf(ph, rd, md, ib, io, bf, htb, tb, rc, rce) == [
    phase |-> ph,
    ready |-> rd,
    mode |-> md,
    inBlock |-> ib,
    incOrder |-> io,
    bumpFees |-> bf,
    hasTotalBump |-> htb,
    totalBump |-> tb,
    rechecked |-> rc,
    recheckEmpty |-> rce
]

ObsCur == ObsOf(phase, ready, mode, inBlock, incOrder, bumpFees, hasTotalBump, totalBump, rechecked, recheckEmpty)
ObsNext == ObsOf(phase', ready', mode', inBlock', incOrder', bumpFees', hasTotalBump', totalBump', rechecked', recheckEmpty')

LinkInit ==
    /\ Init
    /\ act = "init"
    /\ obs = ObsCur

AddTxL == AddTx /\ act' = "add_tx" /\ obs' = ObsNext
LoadDiamondL == LoadDiamond /\ act' = "load_diamond" /\ obs' = ObsNext
MarkClusterOverLimitL == MarkClusterOverLimit /\ act' = "mark_cluster_limit" /\ obs' = ObsNext
InitMempoolL == InitMempool /\ act' = "init_mempool" /\ obs' = ObsNext
InitManualL == InitManual /\ act' = "init_manual" /\ obs' = ObsNext
StartTemplateL == StartTemplate /\ act' = "start_template" /\ obs' = ObsNext
StartLinearizeL == StartLinearize /\ act' = "start_linearize" /\ obs' = ObsNext
StartBumpFeesL == StartBumpFees /\ act' = "start_bump" /\ obs' = ObsNext
StartTotalBumpFeesL == StartTotalBumpFees /\ act' = "start_total_bump" /\ obs' = ObsNext
StepBuildL == StepBuild /\ act' = "step_build" /\ obs' = ObsNext
FinishCalcL == FinishCalc /\ act' = "finish_calc" /\ obs' = ObsNext
RequeryNotReadyL == RequeryNotReady /\ act' = "requery" /\ obs' = ObsNext

LinkNext ==
    \/ AddTxL
    \/ LoadDiamondL
    \/ MarkClusterOverLimitL
    \/ InitMempoolL
    \/ InitManualL
    \/ StartTemplateL
    \/ StartLinearizeL
    \/ StartBumpFeesL
    \/ StartTotalBumpFeesL
    \/ StepBuildL
    \/ FinishCalcL
    \/ RequeryNotReadyL

LinkSpec == LinkInit /\ [][LinkNext]_<<vars, act, obs>>

====
