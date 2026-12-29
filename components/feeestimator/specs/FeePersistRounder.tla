---- MODULE FeePersistRounder ----
EXTENDS FeeEstimatorCore

CONSTANTS
  Mode,
  FixReadNaN,
  FixReadBuckets,
  FixReadDirty,
  Mut

VARIABLES
  phase,
  readOk,
  estState,
  readCase,
  rounderCase,
  migrateCase,
  migrateBlockSrc,
  rounderOut,
  migrateLegacyAfter,
  migrateBlockAfter

vars == <<phase, readOk, estState, readCase, rounderCase, migrateCase,
          migrateBlockSrc, rounderOut, migrateLegacyAfter, migrateBlockAfter>>

CUR_VER == 309900
MAX_AGE == 60
DEFAULT_NUM_BUCKETS == 237
SHORT_MAX_CONFIRMS == 12 * 1
MED_MAX_CONFIRMS == 24 * 2
LONG_MAX_CONFIRMS == 42 * 24

DefaultEst == [best |-> 0, hFirst |-> 0, hBest |-> 0, nBuckets |-> DEFAULT_NUM_BUCKETS,
               sMax |-> SHORT_MAX_CONFIRMS, mMax |-> MED_MAX_CONFIRMS, lMax |-> LONG_MAX_CONFIRMS,
               firstRec |-> 0, mapSz |-> 0]

NoReadCase == [id |-> "none", ver |-> 0, best |-> 0, hFirst |-> 0, hBest |-> 0,
   nBuckets |-> 0, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "ok", scale |-> 1, sMax |-> 0, mMax |-> 0, lMax |-> 0,
   vecMatch |-> TRUE, fileAge |-> 0, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0]

NoRounderCase == [id |-> "none", fset |-> <<0>>, inp |-> 0, rmod |-> 0, minInc |-> 0]

NoMigrateCase == [id |-> "none", leg |-> FALSE, blk |-> FALSE]

ReadCases == {
  [id |-> "valid_fresh", ver |-> CUR_VER, best |-> 100, hFirst |-> 10, hBest |-> 100,
   nBuckets |-> 4, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "ok", scale |-> 1, sMax |-> 3, mMax |-> 6, lMax |-> 12,
   vecMatch |-> TRUE, fileAge |-> 10, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0],
  [id |-> "ver_too_old", ver |-> CUR_VER - 1, best |-> 100, hFirst |-> 10, hBest |-> 100,
   nBuckets |-> 4, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "ok", scale |-> 1, sMax |-> 3, mMax |-> 6, lMax |-> 12,
   vecMatch |-> TRUE, fileAge |-> 10, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0],
  [id |-> "ver_too_new", ver |-> CUR_VER + 1, best |-> 100, hFirst |-> 10, hBest |-> 100,
   nBuckets |-> 4, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "ok", scale |-> 1, sMax |-> 3, mMax |-> 6, lMax |-> 12,
   vecMatch |-> TRUE, fileAge |-> 10, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0],
  [id |-> "hist_inverted", ver |-> CUR_VER, best |-> 100, hFirst |-> 50, hBest |-> 10,
   nBuckets |-> 4, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "ok", scale |-> 1, sMax |-> 3, mMax |-> 6, lMax |-> 12,
   vecMatch |-> TRUE, fileAge |-> 10, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0],
  [id |-> "hist_gt_best", ver |-> CUR_VER, best |-> 100, hFirst |-> 10, hBest |-> 101,
   nBuckets |-> 4, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "ok", scale |-> 1, sMax |-> 3, mMax |-> 6, lMax |-> 12,
   vecMatch |-> TRUE, fileAge |-> 10, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0],
  [id |-> "buckets_too_few", ver |-> CUR_VER, best |-> 100, hFirst |-> 10, hBest |-> 100,
   nBuckets |-> 1, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "ok", scale |-> 1, sMax |-> 3, mMax |-> 6, lMax |-> 12,
   vecMatch |-> TRUE, fileAge |-> 10, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0],
  [id |-> "buckets_too_many", ver |-> CUR_VER, best |-> 100, hFirst |-> 10, hBest |-> 100,
   nBuckets |-> 1001, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "ok", scale |-> 1, sMax |-> 3, mMax |-> 6, lMax |-> 12,
   vecMatch |-> TRUE, fileAge |-> 10, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0],
  [id |-> "decay_zero", ver |-> CUR_VER, best |-> 100, hFirst |-> 10, hBest |-> 100,
   nBuckets |-> 4, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "zero", scale |-> 1, sMax |-> 3, mMax |-> 6, lMax |-> 12,
   vecMatch |-> TRUE, fileAge |-> 10, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0],
  [id |-> "decay_one", ver |-> CUR_VER, best |-> 100, hFirst |-> 10, hBest |-> 100,
   nBuckets |-> 4, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "one", scale |-> 1, sMax |-> 3, mMax |-> 6, lMax |-> 12,
   vecMatch |-> TRUE, fileAge |-> 10, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0],
  [id |-> "scale_zero", ver |-> CUR_VER, best |-> 100, hFirst |-> 10, hBest |-> 100,
   nBuckets |-> 4, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "ok", scale |-> 0, sMax |-> 3, mMax |-> 6, lMax |-> 12,
   vecMatch |-> TRUE, fileAge |-> 10, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0],
  [id |-> "maxconf_too_big", ver |-> CUR_VER, best |-> 100, hFirst |-> 10, hBest |-> 100,
   nBuckets |-> 4, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "ok", scale |-> 1, sMax |-> 3, mMax |-> 6, lMax |-> 1009,
   vecMatch |-> TRUE, fileAge |-> 10, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0],
  [id |-> "vec_mismatch", ver |-> CUR_VER, best |-> 100, hFirst |-> 10, hBest |-> 100,
   nBuckets |-> 4, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "ok", scale |-> 1, sMax |-> 3, mMax |-> 6, lMax |-> 12,
   vecMatch |-> FALSE, fileAge |-> 10, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0],
  [id |-> "stale_reject", ver |-> CUR_VER, best |-> 100, hFirst |-> 10, hBest |-> 100,
   nBuckets |-> 4, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "ok", scale |-> 1, sMax |-> 3, mMax |-> 6, lMax |-> 12,
   vecMatch |-> TRUE, fileAge |-> 61, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0],
  [id |-> "stale_accept", ver |-> CUR_VER, best |-> 100, hFirst |-> 10, hBest |-> 100,
   nBuckets |-> 4, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "ok", scale |-> 1, sMax |-> 3, mMax |-> 6, lMax |-> 12,
   vecMatch |-> TRUE, fileAge |-> 61, readStale |-> TRUE, initFirstRec |-> 0, initMapSz |-> 0]
}

ReadBugNaNCases == {
  [id |-> "decay_nan", ver |-> CUR_VER, best |-> 100, hFirst |-> 10, hBest |-> 100,
   nBuckets |-> 4, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "nan", scale |-> 1, sMax |-> 3, mMax |-> 6, lMax |-> 12,
   vecMatch |-> TRUE, fileAge |-> 10, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0]
}

ReadBugBucketCases == {
  [id |-> "no_inf_bucket", ver |-> CUR_VER, best |-> 100, hFirst |-> 10, hBest |-> 100,
   nBuckets |-> 3, hasInf |-> FALSE, sorted |-> TRUE,
   decayKind |-> "ok", scale |-> 1, sMax |-> 3, mMax |-> 6, lMax |-> 12,
   vecMatch |-> TRUE, fileAge |-> 10, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0],
  [id |-> "horizons_inverted", ver |-> CUR_VER, best |-> 100, hFirst |-> 10, hBest |-> 100,
   nBuckets |-> 4, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "ok", scale |-> 1, sMax |-> 12, mMax |-> 6, lMax |-> 12,
   vecMatch |-> TRUE, fileAge |-> 10, readStale |-> FALSE, initFirstRec |-> 0, initMapSz |-> 0]
}

ReadBugDirtyCases == {
  [id |-> "dirty_state_read", ver |-> CUR_VER, best |-> 10, hFirst |-> 1, hBest |-> 10,
   nBuckets |-> 4, hasInf |-> TRUE, sorted |-> TRUE,
   decayKind |-> "ok", scale |-> 1, sMax |-> 3, mMax |-> 6, lMax |-> 12,
   vecMatch |-> TRUE, fileAge |-> 10, readStale |-> FALSE, initFirstRec |-> 20, initMapSz |-> 1]
}

EvalRead(c) ==
  LET staleSkip == c.fileAge > MAX_AGE /\ ~c.readStale
      verOk == (c.ver = CUR_VER) \/ (Mut = "read_accept_old_ver" /\ c.ver < CUR_VER)
      histOk == (c.hFirst <= c.hBest /\ c.hBest <= c.best) \/ (Mut = "read_accept_bad_hist")
      bCountOk == c.nBuckets > 1 /\ c.nBuckets <= 1000
      decayOk == IF c.decayKind = "ok" THEN TRUE
                 ELSE IF c.decayKind = "nan" THEN ~FixReadNaN
                 ELSE FALSE
      scaleOk == (c.scale > 0) \/ (Mut = "read_accept_zero_scale")
      maxCOk == c.sMax > 0 /\ c.sMax <= 1008 /\ c.mMax > 0 /\ c.mMax <= 1008 /\ c.lMax > 0 /\ c.lMax <= 1008
      bucketsOk == IF FixReadBuckets THEN (c.hasInf /\ c.sorted /\ c.sMax <= c.mMax /\ c.mMax <= c.lMax)
                   ELSE TRUE
      ok == ~staleSkip /\ verOk /\ histOk /\ bCountOk /\ decayOk /\ scaleOk /\ maxCOk /\ c.vecMatch /\ bucketsOk
  IN [ok |-> ok,
      est |-> IF ok THEN [best |-> c.best, hFirst |-> c.hFirst, hBest |-> c.hBest, nBuckets |-> c.nBuckets,
                          sMax |-> c.sMax, mMax |-> c.mMax, lMax |-> c.lMax,
                          firstRec |-> IF FixReadDirty THEN 0 ELSE c.initFirstRec,
                          mapSz |-> IF FixReadDirty THEN 0 ELSE c.initMapSz]
              ELSE DefaultEst]

RounderFeeSet1000 == <<0, 500, 550, 605, 665, 732, 805, 885, 974, 1071, 9170997>>
RounderFeeSetHuge == <<0>>

RounderCases == {
  [id |-> "r_neg", fset |-> RounderFeeSet1000, minInc |-> 1000, inp |-> -1, rmod |-> 1],
  [id |-> "r_zero", fset |-> RounderFeeSet1000, minInc |-> 1000, inp |-> 0, rmod |-> 1],
  [id |-> "r_500_up", fset |-> RounderFeeSet1000, minInc |-> 1000, inp |-> 500, rmod |-> 0],
  [id |-> "r_500_dn", fset |-> RounderFeeSet1000, minInc |-> 1000, inp |-> 500, rmod |-> 1],
  [id |-> "r_1000_up", fset |-> RounderFeeSet1000, minInc |-> 1000, inp |-> 1000, rmod |-> 0],
  [id |-> "r_1000_dn", fset |-> RounderFeeSet1000, minInc |-> 1000, inp |-> 1000, rmod |-> 2],
  [id |-> "r_max_up", fset |-> RounderFeeSet1000, minInc |-> 1000, inp |-> 100000000, rmod |-> 0],
  [id |-> "r_max_dn", fset |-> RounderFeeSet1000, minInc |-> 1000, inp |-> 100000000, rmod |-> 1],
  [id |-> "r_huge_min", fset |-> RounderFeeSetHuge, minInc |-> 20000002, inp |-> 1000, rmod |-> 0]
}

MigrateCases == {
  [id |-> "m_none", leg |-> FALSE, blk |-> FALSE],
  [id |-> "m_only_blk", leg |-> FALSE, blk |-> TRUE],
  [id |-> "m_migrate", leg |-> TRUE, blk |-> FALSE],
  [id |-> "m_remove_leg", leg |-> TRUE, blk |-> TRUE]
}

Init ==
  /\ phase = "INIT"
  /\ readOk = FALSE
  /\ estState = DefaultEst
  /\ readCase = NoReadCase
  /\ rounderCase = NoRounderCase
  /\ migrateCase = NoMigrateCase
  /\ migrateBlockSrc = "none"
  /\ rounderOut = 0
  /\ migrateLegacyAfter = FALSE
  /\ migrateBlockAfter = FALSE

ActiveReadCases ==
  IF Mode = "read_valid_invalid" THEN ReadCases
  ELSE IF Mode = "read_bug_nan" THEN ReadBugNaNCases
  ELSE IF Mode = "read_bug_buckets" THEN ReadBugBucketCases
  ELSE IF Mode = "read_bug_dirty" THEN ReadBugDirtyCases
  ELSE IF Mode = "link_read_bugs" THEN ReadBugNaNCases \cup ReadBugBucketCases
  ELSE ReadCases

StepRead ==
  /\ phase = "INIT"
  /\ Mode \in {"read_valid_invalid", "read_bug_nan", "read_bug_buckets", "read_bug_dirty", "link_read_bugs"}
  /\ \E c \in ActiveReadCases :
       LET r == EvalRead(c)
       IN /\ phase' = "DONE"
          /\ readOk' = r.ok
          /\ estState' = r.est
          /\ readCase' = c
          /\ UNCHANGED <<rounderCase, migrateCase, migrateBlockSrc, rounderOut,
                         migrateLegacyAfter, migrateBlockAfter>>

StepRounder ==
  /\ phase = "INIT"
  /\ Mode \in {"rounder", "link_rounder"}
  /\ \E c \in RounderCases :
       LET out == RoundFeeOp(c.fset, c.inp, c.rmod, Mut)
       IN /\ phase' = "DONE"
          /\ rounderOut' = out
          /\ rounderCase' = c
          /\ UNCHANGED <<readOk, estState, readCase, migrateCase, migrateBlockSrc,
                         migrateLegacyAfter, migrateBlockAfter>>

StepMigrate ==
  /\ phase = "INIT"
  /\ Mode \in {"migrate", "link_migrate"}
  /\ \E c \in MigrateCases :
       LET legAfter == IF Mut = "migrate_skip_remove_legacy" /\ c.leg /\ c.blk THEN TRUE
                       ELSE IF Mut = "migrate_skip_rename" /\ c.leg /\ ~c.blk THEN TRUE
                       ELSE FALSE
           blkAfter == IF Mut = "migrate_skip_rename" /\ c.leg /\ ~c.blk THEN FALSE
                       ELSE c.leg \/ c.blk
       IN /\ phase' = "DONE"
          /\ migrateLegacyAfter' = legAfter
          /\ migrateBlockAfter' = blkAfter
          /\ migrateCase' = c
          /\ migrateBlockSrc' = IF ~blkAfter THEN "none" ELSE IF c.blk THEN "block" ELSE "legacy"
          /\ UNCHANGED <<readOk, estState, readCase, rounderCase, rounderOut>>

Next == StepRead \/ StepRounder \/ StepMigrate

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ phase \in {"INIT", "DONE"}
  /\ readOk \in BOOLEAN

ReadRejectsInvalidInv ==
  (phase = "DONE" /\ readCase.id \in {"ver_too_old", "ver_too_new", "hist_inverted", "hist_gt_best",
                                      "buckets_too_few", "buckets_too_many", "decay_zero", "decay_one",
                                      "scale_zero", "maxconf_too_big", "vec_mismatch", "stale_reject"}) => ~readOk

ReadAcceptsValidInv ==
  (phase = "DONE" /\ readCase.id \in {"valid_fresh", "stale_accept"}) => readOk

ReadValidatesDecayFiniteInv == ~(readOk /\ readCase.decayKind = "nan")

ReadValidatesBucketsAndHorizonsInv ==
  readOk => (readCase.hasInf /\ readCase.sMax <= readCase.mMax /\ readCase.mMax <= readCase.lMax)

ReadPreservesStateConsistencyInv ==
  readOk => /\ (estState.firstRec = 0 \/ estState.best >= estState.firstRec)
            /\ estState.mapSz = 0

RounderBoundsInv ==
  (phase = "DONE" /\ Mode \in {"rounder", "link_rounder"}) =>
    LET c == rounderCase
        bIdx == BucketIndex(c.fset, c.inp)
        hiIdx == IF bIdx = -1 THEN Len(c.fset) ELSE bIdx
        loIdx == IF hiIdx > 1 THEN hiIdx - 1 ELSE 1
        lo == IF bIdx = -1 THEN c.fset[Len(c.fset)] ELSE c.fset[loIdx]
        hi == c.fset[hiIdx]
    IN /\ rounderOut >= 0
       /\ rounderOut >= lo
       /\ rounderOut <= hi
       /\ (c.inp <= 0 => rounderOut = 0)
       /\ (c.id = "r_1000_dn" => rounderOut = 974)
       /\ (c.id = "r_1000_up" => rounderOut = 1071)

MigrateCleanInv ==
  (phase = "DONE" /\ Mode \in {"migrate", "link_migrate"}) =>
    /\ ~migrateLegacyAfter
    /\ (migrateCase.id \in {"m_only_blk", "m_migrate", "m_remove_leg"} => migrateBlockAfter)
    /\ (migrateCase.id = "m_none" => ~migrateBlockAfter)

WNoReadValid == ~(phase = "DONE" /\ readCase.id = "valid_fresh" /\ readOk)
WNoReadReject == ~(phase = "DONE" /\ readCase.id = "ver_too_old" /\ ~readOk)
WNoRounderStepDown ==
  ~(phase = "DONE" /\ rounderCase.inp > 0 /\ rounderCase.inp <= rounderCase.fset[Len(rounderCase.fset)] /\ rounderOut < rounderCase.inp)
WNoRounderStepUp ==
  ~(phase = "DONE" /\ rounderCase.inp > 0 /\ rounderCase.inp <= rounderCase.fset[Len(rounderCase.fset)] /\ rounderOut >= rounderCase.inp)
WNoMigrateRename == ~(phase = "DONE" /\ migrateCase.leg /\ ~migrateCase.blk)
WNoMigrateRemove == ~(phase = "DONE" /\ migrateCase.leg /\ migrateCase.blk)

====
