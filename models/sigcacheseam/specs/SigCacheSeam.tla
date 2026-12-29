---- MODULE SigCacheSeam ----
EXTENDS Naturals, Integers, FiniteSets

CONSTANTS Mode, Mut

VARIABLES
    tip,
    stdInMp, hisInMp, chInMp,
    scStdPost, scStdPre, scHisPost, scTx2Post, scChPost, scNonDerPre,
    sigStd, sigHis, sigTx2, sigCh, sigNonDer,
    lastRes

vars == <<
    tip,
    stdInMp, hisInMp, chInMp,
    scStdPost, scStdPre, scHisPost, scTx2Post, scChPost, scNonDerPre,
    sigStd, sigHis, sigTx2, sigCh, sigNonDer,
    lastRes
>>

StdConf == tip = "blkStd"

HisConf == tip = "blkHiS"

CoinOuts == {"root", "std_out", "his_out"}
CoinVals == {"v_root", "v_std", "v_his"}

BaseCoinView == [o \in CoinOuts |->
    CASE o = "root"    -> IF StdConf \/ HisConf THEN "empty" ELSE "v_root"
      [] o = "std_out" -> IF StdConf THEN "v_std" ELSE "empty"
      [] OTHER         -> IF HisConf THEN "v_his" ELSE "empty"]

CC == INSTANCE CoinsCache_If WITH
    Outs <- CoinOuts,
    Vals <- CoinVals,
    EmptyCoin <- "empty",
    absView <- BaseCoinView,
    absBase <- BaseCoinView,
    absErr <- "none"

VC == INSTANCE ValidationCache_If WITH
    Txs <- {"std", "his", "tx2", "ch", "nonder"},
    Sigs <- {"std", "his", "tx2", "ch", "nonder"},
    Epochs <- {"pre", "post"},
    absScriptCache <- [k \in {"std", "his", "tx2", "ch", "nonder"} \X {"pre", "post"} |->
        CASE k = <<"std", "post">> -> scStdPost
          [] k = <<"std", "pre">> -> scStdPre
          [] k = <<"his", "post">> -> scHisPost
          [] k = <<"tx2", "post">> -> scTx2Post
          [] k = <<"ch", "post">> -> scChPost
          [] k = <<"nonder", "pre">> -> scNonDerPre
          [] OTHER -> "absent"],
    absSigCache <- [s \in {"std", "his", "tx2", "ch", "nonder"} |->
        CASE s = "std" -> sigStd
          [] s = "his" -> sigHis
          [] s = "tx2" -> sigTx2
          [] s = "ch" -> sigCh
          [] OTHER -> sigNonDer],
    absEpoch <- IF tip \in {"base", "blkPre"} THEN "pre" ELSE "post"

CacheStates == VC!CacheStates
Tips == {"base", "blkStd", "blkHiS", "blkPre", "blkPost"}
Results == {
    "none", "atmp_ok", "test_ok", "pkg_test_ok", "pkg_ok",
    "same_txid_rej", "his_policy_rej", "his_atmp_ok",
    "tbv_std_ok", "tbv_his_ok", "tbv_mall_rej", "tbv_mall_ok", "tbv_bad_cb",
    "conn_std", "conn_his", "inv_resurrect", "inv_drop_his", "inv_resurrect_his",
    "mine_pre", "mine_post", "tbv_nonder_ok", "tbv_nonder_rej"
}

TypeOK ==
    /\ tip \in Tips
    /\ stdInMp \in BOOLEAN
    /\ hisInMp \in BOOLEAN
    /\ chInMp \in BOOLEAN
    /\ scStdPost \in CacheStates
    /\ scStdPre \in CacheStates
    /\ scHisPost \in CacheStates
    /\ scTx2Post \in CacheStates
    /\ scChPost \in CacheStates
    /\ scNonDerPre \in CacheStates
    /\ sigStd \in CacheStates
    /\ sigHis \in CacheStates
    /\ sigTx2 \in CacheStates
    /\ sigCh \in CacheStates
    /\ sigNonDer \in CacheStates
    /\ lastRes \in Results

CacheStore(cur, refresh) == VC!CacheStore(cur, refresh)

CacheConsume(cur, doErase) == VC!CacheConsume(cur, doErase)

CachePresent(cur) == VC!CachePresent(cur)

RefreshOnHit == Mut = "fix_cuckoo_hit_refresh_keep"

Init ==
    /\ tip = "base"
    /\ stdInMp = FALSE
    /\ hisInMp = FALSE
    /\ chInMp = FALSE
    /\ scStdPost = "absent"
    /\ scStdPre = "absent"
    /\ scHisPost = "absent"
    /\ scTx2Post = "absent"
    /\ scChPost = "absent"
    /\ scNonDerPre = "absent"
    /\ sigStd = "absent"
    /\ sigHis = "absent"
    /\ sigTx2 = "absent"
    /\ sigCh = "absent"
    /\ sigNonDer = "absent"
    /\ lastRes = "none"

AtmpStd ==
    /\ Mode \in {"std_par", "std_seq"}
    /\ tip = "base"
    /\ ~stdInMp
    /\ stdInMp' = TRUE
    /\ sigStd' = CacheStore(sigStd, RefreshOnHit)
    /\ scStdPost' = CacheStore(scStdPost, RefreshOnHit)
    /\ lastRes' = "atmp_ok"
    /\ UNCHANGED <<tip, hisInMp, chInMp, scStdPre, scHisPost, scTx2Post, scChPost, scNonDerPre, sigHis, sigTx2, sigCh, sigNonDer>>

TestAcceptStd ==
    /\ Mode \in {"std_par", "std_seq"}
    /\ tip = "base"
    /\ ~stdInMp
    /\ IF Mut = "fix_test_accept_pollutes_cache" THEN
         /\ sigStd' = sigStd
         /\ scStdPost' = scStdPost
       ELSE
         /\ sigStd' = CacheStore(sigStd, RefreshOnHit)
         /\ scStdPost' = CacheStore(scStdPost, RefreshOnHit)
    /\ lastRes' = "test_ok"
    /\ UNCHANGED <<tip, stdInMp, hisInMp, chInMp, scStdPre, scHisPost, scTx2Post, scChPost, scNonDerPre, sigHis, sigTx2, sigCh, sigNonDer>>

TestAcceptPkg ==
    /\ Mode \in {"std_par", "std_seq"}
    /\ tip = "base"
    /\ ~stdInMp
    /\ ~chInMp
    /\ IF Mut = "fix_test_accept_pollutes_cache" THEN
         /\ sigStd' = sigStd
         /\ sigCh' = sigCh
       ELSE
         /\ sigStd' = CacheStore(sigStd, RefreshOnHit)
         /\ sigCh' = CacheStore(sigCh, RefreshOnHit)
    /\ lastRes' = "pkg_test_ok"
    /\ UNCHANGED <<tip, stdInMp, hisInMp, chInMp, scStdPost, scStdPre, scHisPost, scTx2Post, scChPost, scNonDerPre, sigHis, sigTx2, sigNonDer>>

SubmitPkg ==
    /\ Mode \in {"std_par", "std_seq"}
    /\ tip = "base"
    /\ ~stdInMp
    /\ ~chInMp
    /\ stdInMp' = TRUE
    /\ chInMp' = TRUE
    /\ sigStd' = CacheStore(sigStd, RefreshOnHit)
    /\ sigCh' = CacheStore(sigCh, RefreshOnHit)
    /\ scStdPost' = CacheStore(scStdPost, RefreshOnHit)
    /\ scChPost' = CacheStore(scChPost, RefreshOnHit)
    /\ lastRes' = "pkg_ok"
    /\ UNCHANGED <<tip, hisInMp, scStdPre, scHisPost, scTx2Post, scNonDerPre, sigHis, sigTx2, sigNonDer>>

AtmpHiS ==
    /\ Mode \in {"std_par", "std_seq"}
    /\ tip = "base"
    /\ ~hisInMp
    /\ IF stdInMp /\ Mut # "skip_same_txid_diff_witness_reject" THEN
         /\ hisInMp' = hisInMp
         /\ scHisPost' = scHisPost
         /\ lastRes' = "same_txid_rej"
       ELSE IF Mut = "skip_low_s_before_sigcache" /\ CachePresent(sigHis) THEN
         /\ hisInMp' = TRUE
         /\ scHisPost' = CacheStore(scHisPost, FALSE)
         /\ lastRes' = "his_atmp_ok"
       ELSE
         /\ hisInMp' = hisInMp
         /\ scHisPost' = scHisPost
         /\ lastRes' = "his_policy_rej"
    /\ UNCHANGED <<tip, stdInMp, chInMp, scStdPost, scStdPre, scTx2Post, scChPost, scNonDerPre, sigStd, sigHis, sigTx2, sigCh, sigNonDer>>

TbvStd ==
    /\ Mode \in {"std_par", "std_seq"}
    /\ tip = "base"
    /\ IF CachePresent(scStdPost) THEN
         /\ sigStd' = sigStd
         /\ scStdPost' = CacheStore(scStdPost, RefreshOnHit)
       ELSE
         /\ sigStd' = CacheStore(sigStd, RefreshOnHit)
         /\ scStdPost' = IF Mode = "std_seq" \/ Mut = "fix_tbv_parallel_script_cache" THEN "kept" ELSE "absent"
    /\ lastRes' = "tbv_std_ok"
    /\ UNCHANGED <<tip, stdInMp, hisInMp, chInMp, scStdPre, scHisPost, scTx2Post, scChPost, scNonDerPre, sigHis, sigTx2, sigCh, sigNonDer>>

TbvHiS ==
    /\ Mode \in {"std_par", "std_seq"}
    /\ tip = "base"
    /\ IF CachePresent(scHisPost) THEN
         /\ sigHis' = sigHis
         /\ scHisPost' = CacheStore(scHisPost, RefreshOnHit)
       ELSE
         /\ sigHis' = CacheStore(sigHis, RefreshOnHit)
         /\ scHisPost' = IF Mode = "std_seq" \/ Mut = "fix_tbv_parallel_script_cache" THEN "kept" ELSE "absent"
    /\ lastRes' = "tbv_his_ok"
    /\ UNCHANGED <<tip, stdInMp, hisInMp, chInMp, scStdPost, scStdPre, scTx2Post, scChPost, scNonDerPre, sigStd, sigTx2, sigCh, sigNonDer>>

TbvMall ==
    /\ Mode \in {"std_par", "std_seq"}
    /\ tip = "base"
    /\ lastRes' = IF Mut = "skip_wtxid_in_script_cache" /\ CachePresent(scStdPost) THEN "tbv_mall_ok" ELSE "tbv_mall_rej"
    /\ UNCHANGED <<tip, stdInMp, hisInMp, chInMp, scStdPost, scStdPre, scHisPost, scTx2Post, scChPost, scNonDerPre, sigStd, sigHis, sigTx2, sigCh, sigNonDer>>

TbvBadCbWithTx2 ==
    /\ Mode \in {"std_par", "std_seq"}
    /\ tip = "base"
    /\ IF Mut = "fix_tbv_invalid_block_pollutes_cache" THEN
         /\ sigTx2' = sigTx2
         /\ scTx2Post' = scTx2Post
       ELSE IF CachePresent(scTx2Post) THEN
         /\ sigTx2' = sigTx2
         /\ scTx2Post' = CacheStore(scTx2Post, RefreshOnHit)
       ELSE
         /\ sigTx2' = CacheStore(sigTx2, RefreshOnHit)
         /\ scTx2Post' = IF Mode = "std_seq" \/ Mut = "fix_tbv_parallel_script_cache" THEN "kept" ELSE "absent"
    /\ lastRes' = "tbv_bad_cb"
    /\ UNCHANGED <<tip, stdInMp, hisInMp, chInMp, scStdPost, scStdPre, scHisPost, scChPost, scNonDerPre, sigStd, sigHis, sigCh, sigNonDer>>

ConnectBlkStd ==
    /\ Mode \in {"std_par", "std_seq"}
    /\ tip = "base"
    /\ LET doErase == Mut # "skip_connect_erase_cache" IN
       /\ IF CachePresent(scStdPost) THEN
            /\ scStdPost' = CacheConsume(scStdPost, doErase)
            /\ sigStd' = sigStd
          ELSE
            /\ scStdPost' = "absent"
            /\ sigStd' = CacheConsume(sigStd, doErase)
    /\ tip' = "blkStd"
    /\ stdInMp' = FALSE
    /\ hisInMp' = FALSE
    /\ lastRes' = "conn_std"
    /\ UNCHANGED <<chInMp, scStdPre, scHisPost, scTx2Post, scChPost, scNonDerPre, sigHis, sigTx2, sigCh, sigNonDer>>

ConnectBlkHiS ==
    /\ Mode \in {"std_par", "std_seq"}
    /\ tip = "base"
    /\ LET doErase == Mut # "skip_connect_erase_cache" IN
       /\ IF CachePresent(scHisPost) THEN
            /\ scHisPost' = CacheConsume(scHisPost, doErase)
            /\ sigHis' = sigHis
          ELSE
            /\ scHisPost' = "absent"
            /\ sigHis' = CacheConsume(sigHis, doErase)
    /\ tip' = "blkHiS"
    /\ stdInMp' = FALSE
    /\ hisInMp' = FALSE
    /\ lastRes' = "conn_his"
    /\ UNCHANGED <<chInMp, scStdPost, scStdPre, scTx2Post, scChPost, scNonDerPre, sigStd, sigTx2, sigCh, sigNonDer>>

InvalidateTip ==
    /\ Mode \in {"std_par", "std_seq"}
    /\ tip \in {"blkStd", "blkHiS"}
    /\ IF tip = "blkStd" THEN
         /\ tip' = "base"
         /\ stdInMp' = TRUE
         /\ hisInMp' = hisInMp
         /\ chInMp' = chInMp
         /\ sigStd' = CacheStore(sigStd, RefreshOnHit)
         /\ scStdPost' = CacheStore(scStdPost, RefreshOnHit)
         /\ scHisPost' = scHisPost
         /\ lastRes' = "inv_resurrect"
       ELSE IF Mut = "skip_reorg_policy_check" \/ (Mut = "skip_low_s_before_sigcache" /\ CachePresent(sigHis)) THEN
         /\ tip' = "base"
         /\ stdInMp' = stdInMp
         /\ hisInMp' = TRUE
         /\ chInMp' = chInMp
         /\ sigStd' = sigStd
         /\ scStdPost' = scStdPost
         /\ scHisPost' = CacheStore(scHisPost, FALSE)
         /\ lastRes' = "inv_resurrect_his"
       ELSE
         /\ tip' = "base"
         /\ stdInMp' = stdInMp
         /\ hisInMp' = FALSE
         /\ chInMp' = FALSE
         /\ sigStd' = sigStd
         /\ scStdPost' = scStdPost
         /\ scHisPost' = scHisPost
         /\ lastRes' = "inv_drop_his"
    /\ UNCHANGED <<scStdPre, scTx2Post, scChPost, scNonDerPre, sigHis, sigTx2, sigCh, sigNonDer>>

MineEmptyPre ==
    /\ Mode = "flags"
    /\ tip = "base"
    /\ tip' = "blkPre"
    /\ lastRes' = "mine_pre"
    /\ UNCHANGED <<stdInMp, hisInMp, chInMp, scStdPost, scStdPre, scHisPost, scTx2Post, scChPost, scNonDerPre, sigStd, sigHis, sigTx2, sigCh, sigNonDer>>

MineEmptyPost ==
    /\ Mode = "flags"
    /\ tip = "blkPre"
    /\ tip' = "blkPost"
    /\ lastRes' = "mine_post"
    /\ UNCHANGED <<stdInMp, hisInMp, chInMp, scStdPost, scStdPre, scHisPost, scTx2Post, scChPost, scNonDerPre, sigStd, sigHis, sigTx2, sigCh, sigNonDer>>

TbvNonDer ==
    /\ Mode = "flags"
    /\ tip \in {"base", "blkPre"}
    /\ IF tip = "base" THEN
         /\ IF CachePresent(scNonDerPre) THEN
              /\ scNonDerPre' = CacheStore(scNonDerPre, RefreshOnHit)
              /\ sigNonDer' = sigNonDer
            ELSE
              /\ scNonDerPre' = "kept"
              /\ sigNonDer' = CacheStore(sigNonDer, RefreshOnHit)
         /\ lastRes' = "tbv_nonder_ok"
       ELSE IF Mut = "skip_flags_in_script_cache" /\ CachePresent(scNonDerPre) THEN
         /\ scNonDerPre' = scNonDerPre
         /\ sigNonDer' = sigNonDer
         /\ lastRes' = "tbv_nonder_ok"
       ELSE
         /\ scNonDerPre' = scNonDerPre
         /\ sigNonDer' = sigNonDer
         /\ lastRes' = "tbv_nonder_rej"
    /\ UNCHANGED <<tip, stdInMp, hisInMp, chInMp, scStdPost, scStdPre, scHisPost, scTx2Post, scChPost, sigStd, sigHis, sigTx2, sigCh>>

TbvStdFlags ==
    /\ Mode = "flags"
    /\ tip \in {"blkPre", "blkPost"}
    /\ IF CachePresent(scStdPost) THEN
         /\ sigStd' = sigStd
         /\ scStdPost' = CacheStore(scStdPost, RefreshOnHit)
       ELSE
         /\ sigStd' = CacheStore(sigStd, RefreshOnHit)
         /\ scStdPost' = "kept"
    /\ lastRes' = "tbv_std_ok"
    /\ UNCHANGED <<tip, stdInMp, hisInMp, chInMp, scStdPre, scHisPost, scTx2Post, scChPost, scNonDerPre, sigHis, sigTx2, sigCh, sigNonDer>>

AtmpStdFlags ==
    /\ Mode = "flags"
    /\ tip \in {"blkPre", "blkPost"}
    /\ ~stdInMp
    /\ ~hisInMp
    /\ LET polErase == Mut # "fix_policy_erases_script_cache"
           scAfterPol == IF CachePresent(scStdPost) THEN CacheConsume(scStdPost, polErase) ELSE "absent"
           sigAfterPol == IF scStdPost = "absent" THEN CacheStore(sigStd, RefreshOnHit) ELSE sigStd
       IN
       IF tip = "blkPre" /\ Mut # "fix_softfork_boundary_next_flags" THEN
         /\ scStdPost' = scAfterPol
         /\ scStdPre' = CacheStore(scStdPre, RefreshOnHit)
         /\ sigStd' = IF scStdPre = "absent" THEN CacheStore(sigAfterPol, RefreshOnHit) ELSE sigAfterPol
       ELSE
         /\ scStdPost' = CacheStore(scAfterPol, RefreshOnHit)
         /\ scStdPre' = scStdPre
         /\ sigStd' = IF scAfterPol = "absent" THEN CacheStore(sigAfterPol, RefreshOnHit) ELSE sigAfterPol
    /\ stdInMp' = TRUE
    /\ lastRes' = "atmp_ok"
    /\ UNCHANGED <<tip, hisInMp, chInMp, scHisPost, scTx2Post, scChPost, scNonDerPre, sigHis, sigTx2, sigCh, sigNonDer>>

TestAcceptPkgFlags ==
    /\ Mode = "flags"
    /\ tip = "blkPost"
    /\ ~stdInMp
    /\ ~hisInMp
    /\ ~chInMp
    /\ LET polErase == Mut # "fix_policy_erases_script_cache" IN
       /\ IF CachePresent(scStdPost) THEN
            /\ scStdPost' = CacheConsume(scStdPost, polErase)
            /\ sigStd' = sigStd
          ELSE
            /\ scStdPost' = "absent"
            /\ sigStd' = IF Mut = "fix_test_accept_pollutes_cache" THEN sigStd ELSE CacheStore(sigStd, RefreshOnHit)
       /\ sigCh' = IF Mut = "fix_test_accept_pollutes_cache" THEN sigCh ELSE CacheStore(sigCh, RefreshOnHit)
    /\ lastRes' = "pkg_test_ok"
    /\ UNCHANGED <<tip, stdInMp, hisInMp, chInMp, scStdPre, scHisPost, scTx2Post, scChPost, scNonDerPre, sigHis, sigTx2, sigNonDer>>

AtmpHiSFlags ==
    /\ Mode = "flags"
    /\ tip = "blkPost"
    /\ ~hisInMp
    /\ IF stdInMp /\ Mut # "skip_same_txid_diff_witness_reject" THEN
         /\ hisInMp' = hisInMp
         /\ scHisPost' = scHisPost
         /\ sigHis' = sigHis
         /\ lastRes' = "same_txid_rej"
       ELSE
         /\ LET polErase == Mut # "fix_policy_erases_script_cache"
                scAfterPol == IF CachePresent(scHisPost) THEN CacheConsume(scHisPost, polErase) ELSE "absent"
                sigAfterPol == IF scHisPost = "absent" THEN CacheStore(sigHis, RefreshOnHit) ELSE sigHis
            IN
            /\ scHisPost' = CacheStore(scAfterPol, RefreshOnHit)
            /\ sigHis' = sigAfterPol
         /\ hisInMp' = TRUE
         /\ lastRes' = "his_atmp_ok"
    /\ UNCHANGED <<tip, stdInMp, chInMp, scStdPost, scStdPre, scTx2Post, scChPost, scNonDerPre, sigStd, sigTx2, sigCh, sigNonDer>>

Next ==
    \/ AtmpStd
    \/ TestAcceptStd
    \/ TestAcceptPkg
    \/ SubmitPkg
    \/ AtmpHiS
    \/ TbvStd
    \/ TbvHiS
    \/ TbvMall
    \/ TbvBadCbWithTx2
    \/ ConnectBlkStd
    \/ ConnectBlkHiS
    \/ InvalidateTip
    \/ MineEmptyPre
    \/ MineEmptyPost
    \/ TbvNonDer
    \/ TbvStdFlags
    \/ AtmpStdFlags
    \/ TestAcceptPkgFlags
    \/ AtmpHiSFlags

Spec == Init /\ [][Next]_vars

HighSBlockedByPolicyEvenIfSigCached ==
    Mode \in {"std_par", "std_seq"} => ~(lastRes = "his_atmp_ok" \/ hisInMp)

ReorgResurrectEnforcesPolicy ==
    Mode \in {"std_par", "std_seq"} => ~(lastRes = "inv_resurrect_his")

WitnessMalleationNoCacheBypass ==
    ~(lastRes = "tbv_mall_ok")

SoftforkFlagKeyPreventsPreActivationBypass ==
    ~(tip = "blkPre" /\ lastRes = "tbv_nonder_ok")

ConnectBlockMarksCacheDiscardable ==
    ~(tip = "blkStd" /\ scStdPost = "kept")

SameTxidDiffWitnessMempoolReject ==
    ~(stdInMp /\ hisInMp)

ConfAndMempoolDisjoint ==
    /\ ((stdInMp \/ hisInMp) => CC!ViewAt(FALSE, "empty", BaseCoinView["root"]) # "empty")
    /\ ~(StdConf /\ HisConf)

TbvPopulatesScriptCache ==
    ~(lastRes = "tbv_std_ok" /\ scStdPost = "absent")

MempoolTxCacheNotDiscardable ==
    ~(stdInMp /\ scStdPost = "disc")

PolicyCheckNeverMarksDiscardable ==
    Mode = "flags" => ~(lastRes \in {"pkg_test_ok", "atmp_ok"} /\ scStdPost = "disc")

DryRunNoCachePollution ==
    [][/\ lastRes' = "test_ok" => scStdPost' = scStdPost /\ sigStd' = sigStd
       /\ lastRes' = "pkg_test_ok" => sigCh' = sigCh /\ scChPost' = scChPost]_vars

InvalidBlockNoCachePollution ==
    ~(lastRes = "tbv_bad_cb" /\ (CachePresent(scTx2Post) \/ sigTx2 # "absent"))

MempoolCachesNextBlockFlags ==
    Mode = "flags" => ~(tip = "blkPre" /\ stdInMp /\ (scStdPost = "absent" \/ scStdPre # "absent"))

WNoParallelTbvMiss == ~(Mode = "std_par" /\ lastRes = "tbv_std_ok" /\ sigStd = "kept" /\ scStdPost = "absent")
WNoReorgDiscardable == ~(stdInMp /\ scStdPost = "disc")
WNoPolicyMarksDisc == ~(Mode = "flags" /\ lastRes = "pkg_test_ok" /\ scStdPost = "disc")
WNoDryRunPollute == ~(lastRes = "test_ok" /\ scStdPost = "kept" /\ sigStd = "kept")
WNoBadCbPollute == ~(lastRes = "tbv_bad_cb" /\ scTx2Post = "kept" /\ sigTx2 = "kept")
WNoBoundaryStaleFlags == ~(Mode = "flags" /\ tip = "blkPre" /\ stdInMp /\ scStdPre = "kept" /\ scStdPost = "absent")
WNoNonDerCachedRej == ~(Mode = "flags" /\ tip = "blkPre" /\ scNonDerPre = "kept" /\ sigNonDer = "kept" /\ lastRes = "tbv_nonder_rej")
WNoPkgSubmitted == ~(stdInMp /\ chInMp /\ scChPost = "kept" /\ sigCh = "kept")
WNoHiSCachedRej == ~(scHisPost = "kept" /\ sigHis = "kept" /\ lastRes = "his_policy_rej")

====
