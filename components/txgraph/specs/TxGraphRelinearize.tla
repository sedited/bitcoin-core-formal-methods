---- MODULE TxGraphRelinearize ----
EXTENDS Integers, Sequences

CONSTANTS
  NumClusters,
  Mut

VARIABLES
  mainDirty,
  mainAcc,
  haveStaging,
  stgConflictRemoved,
  stgDirty,
  stgAcc,
  lastOp,
  lastMainRelin,
  lastStgRelin,
  lastDoWorkRet,
  diagCountSinceDirty,
  stgRelinTotal,
  didPartialDrain

vars == <<mainDirty, mainAcc, haveStaging, stgConflictRemoved, stgDirty, stgAcc,
          lastOp, lastMainRelin, lastStgRelin, lastDoWorkRet,
          diagCountSinceDirty, stgRelinTotal, didPartialDrain>>

Init ==
  /\ mainDirty = NumClusters
  /\ mainAcc = 0
  /\ haveStaging = FALSE
  /\ stgConflictRemoved = FALSE
  /\ stgDirty = 0
  /\ stgAcc = 0
  /\ lastOp = "other"
  /\ lastMainRelin = 0
  /\ lastStgRelin = 0
  /\ lastDoWorkRet = "none"
  /\ diagCountSinceDirty = 0
  /\ stgRelinTotal = 0
  /\ didPartialDrain = FALSE

ActDoWorkProbe ==
  /\ ~haveStaging
  /\ lastOp' = "other"
  /\ lastMainRelin' = 0
  /\ lastStgRelin' = 0
  /\ lastDoWorkRet' = IF mainDirty = 0 /\ mainAcc = 0 THEN "true" ELSE "false"
  /\ UNCHANGED <<mainDirty, mainAcc, haveStaging, stgConflictRemoved, stgDirty, stgAcc,
                 diagCountSinceDirty, stgRelinTotal, didPartialDrain>>

ActDoWorkPartial ==
  /\ ~haveStaging
  /\ mainDirty > 0
  /\ IF Mut = "dowork_partial_drains_all" THEN
       /\ mainDirty' = 0
       /\ mainAcc' = mainAcc + mainDirty
       /\ lastMainRelin' = mainDirty
     ELSE
       /\ mainDirty' = mainDirty - 1
       /\ mainAcc' = mainAcc + 1
       /\ lastMainRelin' = 1
  /\ lastStgRelin' = 0
  /\ lastDoWorkRet' = "false"
  /\ didPartialDrain' = TRUE
  /\ lastOp' = "dowork_partial"
  /\ UNCHANGED <<haveStaging, stgConflictRemoved, stgDirty, stgAcc,
                 diagCountSinceDirty, stgRelinTotal>>

ActDoWorkFull ==
  /\ ~haveStaging
  /\ (mainDirty > 0 \/ mainAcc > 0)
  /\ mainDirty' = 0
  /\ mainAcc' = 0
  /\ lastMainRelin' = 2 * mainDirty + mainAcc
  /\ lastStgRelin' = 0
  /\ lastDoWorkRet' = "true"
  /\ lastOp' = "other"
  /\ UNCHANGED <<haveStaging, stgConflictRemoved, stgDirty, stgAcc,
                 diagCountSinceDirty, stgRelinTotal, didPartialDrain>>

ActDirtyAll ==
  /\ ~haveStaging
  /\ mainDirty < NumClusters
  /\ mainDirty' = NumClusters
  /\ mainAcc' = 0
  /\ diagCountSinceDirty' = 0
  /\ lastMainRelin' = 0
  /\ lastStgRelin' = 0
  /\ lastDoWorkRet' = "none"
  /\ lastOp' = "other"
  /\ UNCHANGED <<haveStaging, stgConflictRemoved, stgDirty, stgAcc,
                 stgRelinTotal, didPartialDrain>>

ActDirtyOne ==
  /\ ~haveStaging
  /\ mainDirty = 0
  /\ mainDirty' = 1
  /\ mainAcc' = IF mainAcc > 0 THEN mainAcc - 1 ELSE 0
  /\ diagCountSinceDirty' = 0
  /\ lastMainRelin' = 0
  /\ lastStgRelin' = 0
  /\ lastDoWorkRet' = "none"
  /\ lastOp' = "other"
  /\ UNCHANGED <<haveStaging, stgConflictRemoved, stgDirty, stgAcc,
                 stgRelinTotal, didPartialDrain>>

ActStartStaging ==
  /\ ~haveStaging
  /\ haveStaging' = TRUE
  /\ stgConflictRemoved' = FALSE
  /\ stgDirty' = 0
  /\ stgAcc' = 0
  /\ lastMainRelin' = 0
  /\ lastStgRelin' = 0
  /\ lastDoWorkRet' = "none"
  /\ lastOp' = "other"
  /\ UNCHANGED <<mainDirty, mainAcc, diagCountSinceDirty, stgRelinTotal, didPartialDrain>>

ActRemoveConflict ==
  /\ haveStaging
  /\ ~stgConflictRemoved
  /\ stgConflictRemoved' = TRUE
  /\ stgDirty' = 1
  /\ stgAcc' = 0
  /\ lastMainRelin' = 0
  /\ lastStgRelin' = 0
  /\ lastDoWorkRet' = "none"
  /\ lastOp' = "other"
  /\ UNCHANGED <<mainDirty, mainAcc, haveStaging, diagCountSinceDirty, stgRelinTotal, didPartialDrain>>

ActGetMainStagingDiagrams ==
  /\ haveStaging
  /\ LET mRelin == IF Mut = "diag_skips_main_clean" THEN 0 ELSE mainDirty
         nMainDirty == IF Mut \in {"diag_keeps_main_dirty", "diag_skips_main_clean"} THEN mainDirty ELSE 0
         nMainAcc == IF Mut \in {"diag_keeps_main_dirty", "diag_skips_main_clean"} THEN mainAcc ELSE mainAcc + mainDirty
         sRelin == IF Mut = "diag_skips_stg_clean" THEN 0 ELSE stgDirty
         nStgDirty == IF Mut = "diag_skips_stg_clean" THEN stgDirty ELSE 0
         nStgAcc == IF Mut = "diag_skips_stg_clean" THEN stgAcc ELSE stgAcc + stgDirty
     IN /\ mainDirty' = nMainDirty
        /\ mainAcc' = nMainAcc
        /\ stgDirty' = nStgDirty
        /\ stgAcc' = nStgAcc
        /\ lastMainRelin' = mRelin
        /\ lastStgRelin' = sRelin
        /\ stgRelinTotal' = IF stgRelinTotal + sRelin >= 2 THEN 2 ELSE stgRelinTotal + sRelin
  /\ diagCountSinceDirty' = IF diagCountSinceDirty < 2 THEN diagCountSinceDirty + 1 ELSE 2
  /\ lastDoWorkRet' = "none"
  /\ lastOp' = "diagrams"
  /\ UNCHANGED <<haveStaging, stgConflictRemoved, didPartialDrain>>

ActAbortStaging ==
  /\ haveStaging
  /\ haveStaging' = FALSE
  /\ stgConflictRemoved' = FALSE
  /\ stgDirty' = 0
  /\ stgAcc' = 0
  /\ mainDirty' = IF Mut = "abort_dirties_main" THEN NumClusters ELSE mainDirty
  /\ mainAcc' = IF Mut = "abort_dirties_main" THEN 0 ELSE mainAcc
  /\ lastMainRelin' = 0
  /\ lastStgRelin' = 0
  /\ lastDoWorkRet' = "none"
  /\ lastOp' = "other"
  /\ UNCHANGED <<diagCountSinceDirty, stgRelinTotal, didPartialDrain>>

Next ==
  \/ ActDoWorkProbe
  \/ ActDoWorkPartial
  \/ ActDoWorkFull
  \/ ActDirtyAll
  \/ ActDirtyOne
  \/ ActStartStaging
  \/ ActRemoveConflict
  \/ ActGetMainStagingDiagrams
  \/ ActAbortStaging

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ mainDirty \in 0..NumClusters
  /\ mainAcc \in 0..NumClusters
  /\ mainDirty + mainAcc <= NumClusters
  /\ haveStaging \in BOOLEAN
  /\ stgConflictRemoved \in BOOLEAN
  /\ stgDirty \in 0..1
  /\ stgAcc \in 0..1
  /\ stgDirty + stgAcc <= 1
  /\ lastOp \in {"other", "diagrams", "dowork_partial"}
  /\ lastMainRelin \in 0..(2 * NumClusters)
  /\ lastStgRelin \in 0..1
  /\ lastDoWorkRet \in {"none", "true", "false"}
  /\ diagCountSinceDirty \in 0..2
  /\ stgRelinTotal \in 0..2
  /\ didPartialDrain \in BOOLEAN

MainDiagIdempotentInv ==
  (lastOp = "diagrams" /\ diagCountSinceDirty >= 2) => lastMainRelin = 0

MainDirtyClearedByDiagInv ==
  lastOp = "diagrams" => mainDirty = 0

StgDirtyClearedByDiagInv ==
  lastOp = "diagrams" => stgDirty = 0

PartialDrainProgressInv ==
  lastOp = "dowork_partial" => (lastMainRelin = 1 /\ lastDoWorkRet = "false")

WNoSecondRbfZeroMainWork ==
  ~(lastOp = "diagrams" /\ diagCountSinceDirty >= 2 /\ lastMainRelin = 0 /\ lastStgRelin = 1 /\ stgRelinTotal >= 2)

WNoPartialDrainThenDiag ==
  ~(lastOp = "diagrams" /\ didPartialDrain /\ lastMainRelin > 0 /\ lastMainRelin < NumClusters)

====
