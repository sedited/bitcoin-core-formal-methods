---- MODULE ValidationCache ----
EXTENDS Integers, FiniteSets

CONSTANTS
  Mode,
  Mut

VARIABLES
  inMempool,
  blockConnected,
  scriptCache,
  sigCache,
  scriptDisc,
  sigDisc,
  flagEpoch,
  honestEpoch,
  lastStage,
  lastSubmit,
  scriptCacheHit,
  scriptsRun,
  sigChecks,
  sigMisses,
  didShortCircuit,
  didRbfBeforeScript

vars == <<inMempool, blockConnected, scriptCache, sigCache, scriptDisc, sigDisc,
          flagEpoch, honestEpoch, lastStage, lastSubmit, scriptCacheHit,
          scriptsRun, sigChecks, sigMisses,
          didShortCircuit, didRbfBeforeScript>>

TXS == {"honest", "fail0", "fail1", "lowfee", "rbf_low"}
SIGS == {"h0", "h1", "f0_1", "f1_0", "lf_0", "rbf_0"}
EPOCHS == {"pre", "post"}

IsUnion == Mode = "union"

Init ==
  /\ inMempool = FALSE
  /\ blockConnected = "none"
  /\ scriptCache = {}
  /\ sigCache = {}
  /\ scriptDisc = {}
  /\ sigDisc = {}
  /\ flagEpoch = IF IsUnion THEN "pre" ELSE "post"
  /\ honestEpoch = "none"
  /\ lastStage = "none"
  /\ lastSubmit = "none"
  /\ scriptCacheHit = FALSE
  /\ scriptsRun = 0
  /\ sigChecks = 0
  /\ sigMisses = 0
  /\ didShortCircuit = FALSE
  /\ didRbfBeforeScript = FALSE

ActSubmitHonest ==
  /\ blockConnected = "none"
  /\ IF inMempool THEN
       /\ UNCHANGED <<inMempool, scriptCache, sigCache, honestEpoch>>
       /\ lastStage' = "dup"
     ELSE
       /\ inMempool' = TRUE
       /\ scriptCache' = scriptCache \cup {"honest"}
       /\ sigCache' = sigCache \cup {"h0", "h1"}
       /\ honestEpoch' = IF IsUnion THEN flagEpoch ELSE "none"
       /\ lastStage' = "accept"
  /\ lastSubmit' = "none"
  /\ UNCHANGED <<blockConnected, scriptDisc, sigDisc, flagEpoch, scriptCacheHit,
                 scriptsRun, sigChecks, sigMisses,
                 didShortCircuit, didRbfBeforeScript>>

ActSubmitFail0 ==
  /\ blockConnected = "none"
  /\ IF inMempool THEN
       /\ UNCHANGED <<sigCache, scriptCache, didShortCircuit>>
       /\ lastStage' = "rbf"
       /\ didRbfBeforeScript' = TRUE
     ELSE
       /\ sigCache' = IF Mut = "no_short_circuit" THEN sigCache \cup {"f0_1"} ELSE sigCache
       /\ scriptCache' = IF Mut = "reject_populates_script_cache" THEN scriptCache \cup {"fail0"} ELSE scriptCache
       /\ lastStage' = "script"
       /\ didShortCircuit' = TRUE
       /\ didRbfBeforeScript' = didRbfBeforeScript
  /\ lastSubmit' = "fail0"
  /\ UNCHANGED <<inMempool, blockConnected, scriptDisc, sigDisc, flagEpoch, honestEpoch,
                 scriptCacheHit, scriptsRun, sigChecks, sigMisses>>

ActSubmitFail1 ==
  /\ blockConnected = "none"
  /\ IF inMempool THEN
       /\ UNCHANGED <<sigCache, scriptCache>>
       /\ lastStage' = "rbf"
       /\ didRbfBeforeScript' = TRUE
     ELSE
       /\ sigCache' = sigCache \cup {"f1_0"}
       /\ scriptCache' = IF Mut = "reject_populates_script_cache" THEN scriptCache \cup {"fail1"} ELSE scriptCache
       /\ lastStage' = "script"
       /\ didRbfBeforeScript' = didRbfBeforeScript
  /\ lastSubmit' = "none"
  /\ UNCHANGED <<inMempool, blockConnected, scriptDisc, sigDisc, flagEpoch, honestEpoch,
                 scriptCacheHit, scriptsRun, sigChecks, sigMisses, didShortCircuit>>

ActSubmitLowFee ==
  /\ blockConnected = "none"
  /\ IF Mut = "lowfee_runs_scripts" THEN
       /\ sigCache' = sigCache \cup {"lf_0"}
       /\ lastStage' = "script"
     ELSE
       /\ sigCache' = sigCache
       /\ lastStage' = "precheck"
  /\ scriptCache' = IF Mut = "reject_populates_script_cache" THEN scriptCache \cup {"lowfee"} ELSE scriptCache
  /\ lastSubmit' = "lowfee"
  /\ UNCHANGED <<inMempool, blockConnected, scriptDisc, sigDisc, flagEpoch, honestEpoch,
                 scriptCacheHit, scriptsRun, sigChecks, sigMisses, didShortCircuit, didRbfBeforeScript>>

ActSubmitRbfLow ==
  /\ blockConnected = "none"
  /\ IF inMempool /\ Mut # "scripts_before_rbf" THEN
       /\ sigCache' = sigCache
       /\ lastStage' = "rbf"
       /\ didRbfBeforeScript' = TRUE
     ELSE
       /\ sigCache' = sigCache \cup {"rbf_0"}
       /\ lastStage' = "script"
       /\ didRbfBeforeScript' = didRbfBeforeScript
  /\ scriptCache' = IF Mut = "reject_populates_script_cache" THEN scriptCache \cup {"rbf_low"} ELSE scriptCache
  /\ lastSubmit' = "rbf_low"
  /\ UNCHANGED <<inMempool, blockConnected, scriptDisc, sigDisc, flagEpoch, honestEpoch,
                 scriptCacheHit, scriptsRun, sigChecks, sigMisses, didShortCircuit>>

ActWipeSigCache ==
  /\ blockConnected = "none"
  /\ sigCache # {}
  /\ sigCache' = {}
  /\ sigDisc' = {}
  /\ lastStage' = "none"
  /\ lastSubmit' = "none"
  /\ UNCHANGED <<inMempool, blockConnected, scriptCache, scriptDisc, flagEpoch, honestEpoch,
                 scriptCacheHit, scriptsRun, sigChecks, sigMisses, didShortCircuit, didRbfBeforeScript>>

ActAdvanceFlagsEpoch ==
  /\ IsUnion
  /\ blockConnected = "none"
  /\ flagEpoch = "pre"
  /\ flagEpoch' = "post"
  /\ lastStage' = "none"
  /\ lastSubmit' = "none"
  /\ UNCHANGED <<inMempool, blockConnected, scriptCache, sigCache, scriptDisc, sigDisc, honestEpoch,
                 scriptCacheHit, scriptsRun, sigChecks, sigMisses, didShortCircuit, didRbfBeforeScript>>

ActConnectBlockHonest ==
  /\ blockConnected = "none"
  /\ LET epochMatch == ~IsUnion \/ Mut = "skip_flags_in_script_cache" \/ honestEpoch = flagEpoch
         hadSc == ("honest" \in scriptCache) /\ epochMatch
         h0In == "h0" \in sigCache
         h1In == "h1" \in sigCache
         scHit == IF Mut = "sigcache_wipe_forces_reexec" THEN hadSc /\ h0In /\ h1In ELSE hadSc
         hits == (IF h0In THEN 1 ELSE 0) + (IF h1In THEN 1 ELSE 0)
         doErase == Mut # "skip_connect_erase_cache"
     IN /\ blockConnected' = "honest"
        /\ inMempool' = FALSE
        /\ scriptCacheHit' = scHit
        /\ IF scHit THEN
             /\ scriptsRun' = 0
             /\ sigChecks' = 0
             /\ sigMisses' = 0
             /\ scriptDisc' = IF doErase THEN scriptDisc \cup {"honest"} ELSE scriptDisc
             /\ sigDisc' = sigDisc
           ELSE
             /\ scriptsRun' = 2
             /\ sigChecks' = 2
             /\ sigMisses' = 2 - hits
             /\ scriptDisc' = scriptDisc
             /\ sigDisc' = IF doErase THEN sigDisc \cup (sigCache \cap {"h0", "h1"}) ELSE sigDisc
  /\ lastStage' = "block"
  /\ lastSubmit' = "none"
  /\ UNCHANGED <<scriptCache, sigCache, flagEpoch, honestEpoch, didShortCircuit, didRbfBeforeScript>>

ActConnectBlockMalleated ==
  /\ blockConnected = "none"
  /\ LET h0In == "h0" \in sigCache
         h1In == "h1" \in sigCache
         hits == (IF h0In THEN 1 ELSE 0) + (IF h1In THEN 1 ELSE 0)
         doErase == Mut # "skip_connect_erase_cache"
     IN /\ blockConnected' = "malleated"
        /\ inMempool' = FALSE
        /\ scriptCacheHit' = FALSE
        /\ scriptsRun' = 2
        /\ sigChecks' = 2
        /\ sigMisses' = 2 - hits
        /\ scriptDisc' = scriptDisc
        /\ sigDisc' = IF doErase THEN sigDisc \cup (sigCache \cap {"h0", "h1"}) ELSE sigDisc
  /\ lastStage' = "block"
  /\ lastSubmit' = "none"
  /\ UNCHANGED <<scriptCache, sigCache, flagEpoch, honestEpoch, didShortCircuit, didRbfBeforeScript>>

Next ==
  \/ ActSubmitHonest
  \/ ActSubmitFail0
  \/ ActSubmitFail1
  \/ ActSubmitLowFee
  \/ ActSubmitRbfLow
  \/ ActWipeSigCache
  \/ ActAdvanceFlagsEpoch
  \/ ActConnectBlockHonest
  \/ ActConnectBlockMalleated

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ inMempool \in BOOLEAN
  /\ blockConnected \in {"none", "honest", "malleated"}
  /\ scriptCache \subseteq TXS
  /\ sigCache \subseteq SIGS
  /\ scriptDisc \subseteq scriptCache
  /\ sigDisc \subseteq sigCache
  /\ flagEpoch \in EPOCHS
  /\ honestEpoch \in EPOCHS \cup {"none"}
  /\ lastStage \in {"none", "accept", "dup", "precheck", "rbf", "script", "block"}
  /\ lastSubmit \in {"none", "fail0", "lowfee", "rbf_low"}
  /\ scriptCacheHit \in BOOLEAN
  /\ scriptsRun \in 0..2
  /\ sigChecks \in 0..2
  /\ sigMisses \in 0..2
  /\ didShortCircuit \in BOOLEAN
  /\ didRbfBeforeScript \in BOOLEAN

OnlyAcceptedInScriptCacheInv ==
  scriptCache \subseteq {"honest"}

ShortCircuitInv ==
  lastSubmit = "fail0" => ("f0_1" \notin sigCache /\ lastStage \in {"script", "rbf"})

RbfBeforeScriptInv ==
  (lastSubmit = "rbf_low" /\ inMempool) => lastStage = "rbf"

LowFeeBeforeScriptInv ==
  lastSubmit = "lowfee" => (lastStage = "precheck" /\ "lf_0" \notin sigCache)

ScriptCacheBeatsSigWipeInv ==
  (blockConnected = "honest" /\ "honest" \in scriptCache /\ (~IsUnion \/ honestEpoch = flagEpoch)) => (scriptCacheHit /\ scriptsRun = 0)

MalleatedMissesScriptCacheInv ==
  blockConnected = "malleated" => (~scriptCacheHit /\ scriptsRun = 2)

ConnectHitMarksDiscardableInv ==
  (blockConnected = "honest" /\ scriptCacheHit) => ("honest" \in scriptDisc)

FlagsEpochSeparatesScriptCacheInv ==
  (IsUnion /\ blockConnected = "honest" /\ honestEpoch = "pre" /\ flagEpoch = "post") => (~scriptCacheHit /\ scriptsRun = 2)

WNoScriptCacheHitAfterSigWipe ==
  ~(blockConnected = "honest" /\ scriptCacheHit /\ "h0" \notin sigCache /\ "h1" \notin sigCache /\ scriptsRun = 0)

WNoMalleatedFullReverify ==
  ~(blockConnected = "malleated" /\ "honest" \in scriptCache /\ ~scriptCacheHit /\ scriptsRun = 2 /\ sigMisses = 2)

WNoShortCircuitVsEagerSigCache ==
  ~("f1_0" \in sigCache /\ "f0_1" \notin sigCache /\ didShortCircuit /\ "fail1" \notin scriptCache)

WNoPipelineOrderGate ==
  ~(didRbfBeforeScript /\ lastStage = "precheck")

====
