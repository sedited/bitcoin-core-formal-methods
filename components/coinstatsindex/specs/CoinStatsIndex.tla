---- MODULE CoinStatsIndex ----
EXTENDS Naturals, Integers, FiniteSets, BlockTree, Util

CONSTANTS
    BaseHeight,
    Subsidy,
    NumCoins,
    CoinCount,
    CoinAmt,
    CoinBogo,
    CoinIsCb,
    CoinSpendable,
    BlkCreated,
    BlkSpent,
    IsBip30,
    MaxRestarts,
    Mut

VARIABLES
    chainBlocks,
    chainTip,
    flushedTip,
    initialized,
    initFailed,
    revertFailed,
    synced,
    bestBlock,
    dbBestBlock,
    pruneLock,
    restarts,
    muhash,
    currentBlockHash,
    txoutCount,
    bogoSize,
    totalAmount,
    totalSubsidy,
    prevoutSpent,
    newOutputsExCb,
    coinbaseAmt,
    unspGenesis,
    unspBip30,
    unspScripts,
    unspUnclaimed,
    heightIdx,
    hashIdx,
    dbMuHash

vars == <<chainBlocks, chainTip, flushedTip, initialized, initFailed, revertFailed,
          synced, bestBlock, dbBestBlock, pruneLock, restarts, muhash,
          currentBlockHash, txoutCount, bogoSize, totalAmount, totalSubsidy,
          prevoutSpent, newOutputsExCb, coinbaseAmt, unspGenesis, unspBip30,
          unspScripts, unspUnclaimed, heightIdx, hashIdx, dbMuHash>>

Blocks == 0..(N - 1)
MaxH == MaxOf({Height[b] : b \in Blocks})
Heights == 0..MaxH
CoinIds == 0..(NumCoins - 1)

StateRec(mh, ch, tc, bs, ta, ts, ps, ne, cb, ug, ub, us, uu, hi, hx, dm, rf) ==
    [mh |-> mh, ch |-> ch, tc |-> tc, bs |-> bs, ta |-> ta, ts |-> ts,
     ps |-> ps, ne |-> ne, cb |-> cb, ug |-> ug, ub |-> ub, us |-> us,
     uu |-> uu, hi |-> hi, hx |-> hx, dm |-> dm, rf |-> rf]

EmptyHi == [h \in Heights |-> NoBlock]

ZeroStats ==
    StateRec({}, NoBlock, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, EmptyHi, {}, {}, FALSE)

CurState ==
    StateRec(muhash, currentBlockHash, txoutCount, bogoSize, totalAmount, totalSubsidy,
             prevoutSpent, newOutputsExCb, coinbaseAmt, unspGenesis, unspBip30,
             unspScripts, unspUnclaimed, heightIdx, hashIdx, dbMuHash, revertFailed)

BlkSub(b) == IF b = 0 THEN (BaseHeight + 1) * Subsidy ELSE Subsidy

AppendOneMode(st, b, incUnsp, skipUncl, writeDbMh) ==
    IF st.rf THEN st
    ELSE IF b > 0 /\ st.ch /= Par[b] THEN [st EXCEPT !.rf = TRUE]
    ELSE LET dSub == BlkSub(b)
             newTs == st.ts + dSub
             dGen == IF b = 0 THEN Subsidy ELSE 0
             newUg == st.ug + dGen
             dBip30 == IF b > 0 /\ IsBip30[b] THEN Subsidy ELSE 0
             newUb == st.ub + dBip30
             rawOuts == IF b > 0 /\ IsBip30[b]
                        THEN {c \in BlkCreated[b] : ~CoinIsCb[c]}
                        ELSE BlkCreated[b]
             addC == IF incUnsp THEN rawOuts ELSE {c \in rawOuts : CoinSpendable[c]}
             unspC == IF incUnsp THEN {} ELSE {c \in rawOuts : ~CoinSpendable[c]}
             spC == BlkSpent[b]
             netAdd == addC \ spC
             netSp == spC \ addC
             newMh == (st.mh \cup netAdd) \ netSp
             newUs == st.us + SumOf(unspC, CoinAmt)
             newCb == st.cb + SumOf({c \in addC : CoinIsCb[c]}, CoinAmt)
             newNe == st.ne + SumOf({c \in addC : ~CoinIsCb[c]}, CoinAmt)
             newPs == st.ps + SumOf(spC, CoinAmt)
             newTc == st.tc + SumOf(addC, CoinCount) - SumOf(spC, CoinCount)
             newBs == st.bs + SumOf(addC, CoinBogo) - SumOf(spC, CoinBogo)
             newTa == st.ta + SumOf(addC, CoinAmt) - SumOf(spC, CoinAmt)
             tempUnsp == newUg + newUb + newUs + st.uu
             unclaimed == IF skipUncl THEN 0
                          ELSE (newPs + newTs) - (newNe + newCb + tempUnsp)
             newUu == st.uu + unclaimed
             newHi == [st.hi EXCEPT ![Height[b]] = b]
             newDm == IF writeDbMh THEN newMh ELSE st.dm
         IN StateRec(newMh, b, newTc, newBs, newTa, newTs, newPs, newNe, newCb,
                     newUg, newUb, newUs, newUu, newHi, st.hx, newDm, FALSE)

RECURSIVE AppendSetMode(_, _, _, _, _)
AppendSetMode(st, S, incUnsp, skipUncl, writeDbMh) ==
    IF S = {} \/ st.rf THEN st
    ELSE LET lo == CHOOSE b \in S : \A c \in S : Height[b] <= Height[c]
         IN AppendSetMode(AppendOneMode(st, lo, incUnsp, skipUncl, writeDbMh),
                          S \ {lo}, incUnsp, skipUncl, writeDbMh)

ModelStatsTab ==
    [b \in Blocks |-> AppendSetMode(ZeroStats, AOS[b],
                                    Mut = "include_unspendable",
                                    Mut = "skip_unclaimed_reward", FALSE)]

GroundStatsTab ==
    [b \in Blocks |-> AppendSetMode(ZeroStats, AOS[b], FALSE, FALSE, FALSE)]

RevertOne(st, r) ==
    IF st.rf THEN st
    ELSE IF st.hi[Height[r]] = NoBlock THEN [st EXCEPT !.rf = TRUE]
    ELSE LET hx1 == IF Mut = "no_rewind_hash_idx" THEN st.hx
                    ELSE st.hx \cup {st.hi[Height[r]]}
             prevB == Par[r]
             prevHi == st.hi[Height[r] - 1]
             prevReadOk == IF prevHi = NoBlock THEN FALSE
                           ELSE IF prevHi = prevB THEN TRUE
                           ELSE Mut = "fix_revert_hash_read" /\ prevB \in hx1
         IN IF ~prevReadOk THEN [st EXCEPT !.hx = hx1, !.rf = TRUE]
            ELSE LET prevEntry == ModelStatsTab[prevB]
                     rawOuts == IF IsBip30[r]
                                THEN {c \in BlkCreated[r] : ~CoinIsCb[c]}
                                ELSE BlkCreated[r]
                     addC == IF Mut = "include_unspendable" THEN rawOuts
                             ELSE {c \in rawOuts : CoinSpendable[c]}
                     spC == BlkSpent[r]
                     netAdd == addC \ spC
                     netSp == spC \ addC
                     rbMh == IF Mut = "no_revert_muhash" THEN st.mh
                             ELSE (st.mh \ netAdd) \cup netSp
                 IN IF rbMh /= prevEntry.mh
                    THEN [st EXCEPT !.mh = rbMh, !.hx = hx1, !.rf = TRUE]
                    ELSE StateRec(rbMh, prevB, prevEntry.tc, prevEntry.bs, prevEntry.ta,
                                  prevEntry.ts, prevEntry.ps, prevEntry.ne, prevEntry.cb,
                                  prevEntry.ug, prevEntry.ub, prevEntry.us, prevEntry.uu,
                                  st.hi, hx1, st.dm, FALSE)

RECURSIVE RevertSet(_, _)
RevertSet(st, S) ==
    IF S = {} \/ st.rf THEN st
    ELSE LET hiB == CHOOSE b \in S : \A c \in S : Height[b] >= Height[c]
         IN RevertSet(RevertOne(st, hiB), S \ {hiB})

CanLookupOne(b) ==
    /\ heightIdx[Height[b]] /= NoBlock
    /\ (heightIdx[Height[b]] = b \/ b \in hashIdx)

AssignState(st) ==
    /\ muhash' = st.mh
    /\ currentBlockHash' = st.ch
    /\ txoutCount' = st.tc
    /\ bogoSize' = st.bs
    /\ totalAmount' = st.ta
    /\ totalSubsidy' = st.ts
    /\ prevoutSpent' = st.ps
    /\ newOutputsExCb' = st.ne
    /\ coinbaseAmt' = st.cb
    /\ unspGenesis' = st.ug
    /\ unspBip30' = st.ub
    /\ unspScripts' = st.us
    /\ unspUnclaimed' = st.uu
    /\ heightIdx' = st.hi
    /\ hashIdx' = st.hx
    /\ dbMuHash' = st.dm
    /\ revertFailed' = st.rf

Init ==
    /\ chainBlocks = {0}
    /\ chainTip = 0
    /\ flushedTip = NoBlock
    /\ initialized = FALSE
    /\ initFailed = FALSE
    /\ revertFailed = FALSE
    /\ synced = FALSE
    /\ bestBlock = NoBlock
    /\ dbBestBlock = NoBlock
    /\ pruneLock = 0
    /\ restarts = 0
    /\ muhash = {}
    /\ currentBlockHash = NoBlock
    /\ txoutCount = 0
    /\ bogoSize = 0
    /\ totalAmount = 0
    /\ totalSubsidy = 0
    /\ prevoutSpent = 0
    /\ newOutputsExCb = 0
    /\ coinbaseAmt = 0
    /\ unspGenesis = 0
    /\ unspBip30 = 0
    /\ unspScripts = 0
    /\ unspUnclaimed = 0
    /\ heightIdx = EmptyHi
    /\ hashIdx = {}
    /\ dbMuHash = {}

TypeOK ==
    /\ chainBlocks \subseteq Blocks
    /\ chainTip \in chainBlocks
    /\ flushedTip \in chainBlocks \cup {NoBlock}
    /\ initialized \in BOOLEAN
    /\ initFailed \in BOOLEAN
    /\ revertFailed \in BOOLEAN
    /\ synced \in BOOLEAN
    /\ bestBlock \in Blocks \cup {NoBlock}
    /\ dbBestBlock \in Blocks \cup {NoBlock}
    /\ pruneLock \in Nat
    /\ restarts \in 0..MaxRestarts
    /\ muhash \subseteq CoinIds
    /\ currentBlockHash \in Blocks \cup {NoBlock}
    /\ txoutCount \in Nat
    /\ bogoSize \in Nat
    /\ totalAmount \in Nat
    /\ totalSubsidy \in Nat
    /\ prevoutSpent \in Nat
    /\ newOutputsExCb \in Nat
    /\ coinbaseAmt \in Nat
    /\ unspGenesis \in Nat
    /\ unspBip30 \in Nat
    /\ unspScripts \in Nat
    /\ unspUnclaimed \in Nat
    /\ heightIdx \in [Heights -> Blocks \cup {NoBlock}]
    /\ hashIdx \subseteq Blocks
    /\ dbMuHash \subseteq CoinIds

InitIndex ==
    /\ ~initialized
    /\ ~initFailed
    /\ ~revertFailed
    /\ Mut /= "stall_init"
    /\ initialized' = TRUE
    /\ synced' = FALSE
    /\ bestBlock' = NoBlock
    /\ pruneLock' = 0
    /\ UNCHANGED <<chainBlocks, chainTip, flushedTip, initFailed, revertFailed,
                   dbBestBlock, restarts, muhash, currentBlockHash,
                   txoutCount, bogoSize, totalAmount, totalSubsidy, prevoutSpent,
                   newOutputsExCb, coinbaseAmt, unspGenesis, unspBip30, unspScripts,
                   unspUnclaimed, heightIdx, hashIdx, dbMuHash>>

SyncIndex ==
    /\ initialized
    /\ ~initFailed
    /\ ~revertFailed
    /\ ~synced
    /\ Mut /= "stall_sync"
    /\ ~(Mut = "stall_resync" /\ restarts > 0)
    /\ LET removed == IF bestBlock = NoBlock THEN {}
                      ELSE AOS[bestBlock] \ AOS[Fork(bestBlock, chainTip)]
           added == IF bestBlock = NoBlock THEN AOS[chainTip]
                    ELSE AOS[chainTip] \ AOS[Fork(bestBlock, chainTip)]
           afterRev == RevertSet(CurState, removed)
       IN IF afterRev.rf THEN
              /\ AssignState(afterRev)
              /\ UNCHANGED <<bestBlock, dbBestBlock, pruneLock, synced>>
          ELSE LET afterApp == AppendSetMode(afterRev, added,
                                             Mut = "include_unspendable",
                                             Mut = "skip_unclaimed_reward",
                                             Mut = "commit_muhash_on_append")
               IN IF afterApp.rf THEN
                      /\ AssignState(afterApp)
                      /\ UNCHANGED <<bestBlock, dbBestBlock, pruneLock, synced>>
                  ELSE LET willCommit == (flushedTip /= NoBlock /\ chainTip \in AOS[flushedTip])
                                         \/ (Mut = "commit_without_flush")
                           finalSt == IF willCommit THEN [afterApp EXCEPT !.dm = afterApp.mh]
                                      ELSE afterApp
                       IN /\ AssignState(finalSt)
                          /\ bestBlock' = chainTip
                          /\ pruneLock' = IF Mut = "stale_prune_lock" THEN pruneLock
                                          ELSE BaseHeight + Height[chainTip]
                          /\ dbBestBlock' = IF willCommit THEN chainTip ELSE dbBestBlock
                          /\ synced' = TRUE
    /\ UNCHANGED <<chainBlocks, chainTip, flushedTip, initialized, initFailed, restarts>>

ConnectBlock(b) ==
    /\ ~revertFailed
    /\ b \in Blocks \ chainBlocks
    /\ Par[b] \in chainBlocks
    /\ chainBlocks' = chainBlocks \cup {b}
    /\ IF CW[b] > CW[chainTip] THEN
           /\ chainTip' = b
           /\ LET discLock == IF initialized /\ Mut /= "stale_prune_lock"
                              THEN Min(pruneLock, BaseHeight + Height[Fork(chainTip, b)])
                              ELSE pruneLock
              IN IF initialized /\ ~initFailed /\ ~revertFailed /\ synced THEN
                     LET removed == IF bestBlock = NoBlock THEN {}
                                    ELSE AOS[bestBlock] \ AOS[Fork(bestBlock, b)]
                         added == IF bestBlock = NoBlock THEN AOS[b]
                                  ELSE AOS[b] \ AOS[Fork(bestBlock, b)]
                         afterRev == RevertSet(CurState, removed)
                     IN IF afterRev.rf THEN
                            /\ AssignState(afterRev)
                            /\ pruneLock' = discLock
                            /\ UNCHANGED <<bestBlock, dbBestBlock>>
                        ELSE LET afterApp == AppendSetMode(afterRev, added,
                                                           Mut = "include_unspendable",
                                                           Mut = "skip_unclaimed_reward",
                                                           Mut = "commit_muhash_on_append")
                             IN IF afterApp.rf THEN
                                    /\ AssignState(afterApp)
                                    /\ pruneLock' = discLock
                                    /\ UNCHANGED <<bestBlock, dbBestBlock>>
                                ELSE LET willCommit == Mut = "commit_without_flush"
                                         finalSt == IF willCommit THEN [afterApp EXCEPT !.dm = afterApp.mh]
                                                    ELSE afterApp
                                     IN /\ AssignState(finalSt)
                                        /\ bestBlock' = b
                                        /\ pruneLock' = IF Mut = "stale_prune_lock" THEN pruneLock
                                                        ELSE BaseHeight + Height[b]
                                        /\ dbBestBlock' = IF willCommit THEN b ELSE dbBestBlock
                 ELSE
                     /\ pruneLock' = discLock
                     /\ UNCHANGED <<bestBlock, dbBestBlock, revertFailed, muhash,
                                    currentBlockHash, txoutCount, bogoSize, totalAmount,
                                    totalSubsidy, prevoutSpent, newOutputsExCb, coinbaseAmt,
                                    unspGenesis, unspBip30, unspScripts, unspUnclaimed,
                                    heightIdx, hashIdx, dbMuHash>>
       ELSE
           UNCHANGED <<chainTip, bestBlock, dbBestBlock, pruneLock, revertFailed, muhash,
                       currentBlockHash, txoutCount, bogoSize, totalAmount,
                       totalSubsidy, prevoutSpent, newOutputsExCb, coinbaseAmt,
                       unspGenesis, unspBip30, unspScripts, unspUnclaimed,
                       heightIdx, hashIdx, dbMuHash>>
    /\ UNCHANGED <<flushedTip, initialized, initFailed, synced, restarts>>

FlushChainState ==
    /\ ~revertFailed
    /\ (flushedTip /= chainTip
        \/ (initialized /\ ~initFailed /\ ~revertFailed /\ synced /\ bestBlock /= NoBlock
            /\ bestBlock \in AOS[chainTip] /\ (dbBestBlock /= bestBlock \/ dbMuHash /= muhash)))
    /\ flushedTip' = chainTip
    /\ IF initialized /\ ~initFailed /\ ~revertFailed /\ synced /\ bestBlock /= NoBlock /\ bestBlock \in AOS[chainTip] THEN
           /\ dbBestBlock' = bestBlock
           /\ dbMuHash' = muhash
       ELSE
           UNCHANGED <<dbBestBlock, dbMuHash>>
    /\ UNCHANGED <<chainBlocks, chainTip, initialized, initFailed, revertFailed, synced,
                   bestBlock, pruneLock, restarts, muhash, currentBlockHash,
                   txoutCount, bogoSize, totalAmount, totalSubsidy, prevoutSpent,
                   newOutputsExCb, coinbaseAmt, unspGenesis, unspBip30, unspScripts,
                   unspUnclaimed, heightIdx, hashIdx>>

RestartIndex ==
    /\ initialized
    /\ ~initFailed
    /\ ~revertFailed
    /\ restarts < MaxRestarts
    /\ restarts' = restarts + 1
    /\ IF dbBestBlock = NoBlock THEN
           /\ bestBlock' = NoBlock
           /\ pruneLock' = IF Mut = "stale_prune_lock" THEN pruneLock ELSE 0
           /\ muhash' = dbMuHash
           /\ currentBlockHash' = NoBlock
           /\ txoutCount' = 0
           /\ bogoSize' = 0
           /\ totalAmount' = 0
           /\ totalSubsidy' = 0
           /\ prevoutSpent' = 0
           /\ newOutputsExCb' = 0
           /\ coinbaseAmt' = 0
           /\ unspGenesis' = 0
           /\ unspBip30' = 0
           /\ unspScripts' = 0
           /\ unspUnclaimed' = 0
           /\ synced' = FALSE
           /\ initFailed' = FALSE
           /\ initialized' = TRUE
       ELSE
           LET found == /\ heightIdx[Height[dbBestBlock]] /= NoBlock
                        /\ (heightIdx[Height[dbBestBlock]] = dbBestBlock
                            \/ (Mut /= "init_no_hash_fallback" /\ dbBestBlock \in hashIdx))
               entry == ModelStatsTab[dbBestBlock]
               initOk == found /\ entry.mh = dbMuHash
           IN /\ bestBlock' = dbBestBlock
              /\ pruneLock' = IF Mut = "stale_prune_lock" THEN pruneLock
                              ELSE BaseHeight + Height[dbBestBlock]
              /\ muhash' = dbMuHash
              /\ IF initOk THEN
                     /\ initFailed' = FALSE
                     /\ initialized' = TRUE
                     /\ synced' = (dbBestBlock = chainTip)
                     /\ currentBlockHash' = dbBestBlock
                     /\ txoutCount' = entry.tc
                     /\ bogoSize' = entry.bs
                     /\ totalAmount' = entry.ta
                     /\ totalSubsidy' = entry.ts
                     /\ prevoutSpent' = entry.ps
                     /\ newOutputsExCb' = entry.ne
                     /\ coinbaseAmt' = entry.cb
                     /\ unspGenesis' = entry.ug
                     /\ unspBip30' = entry.ub
                     /\ unspScripts' = entry.us
                     /\ unspUnclaimed' = entry.uu
                 ELSE
                     /\ initFailed' = TRUE
                     /\ initialized' = FALSE
                     /\ synced' = FALSE
                     /\ currentBlockHash' = NoBlock
                     /\ txoutCount' = 0
                     /\ bogoSize' = 0
                     /\ totalAmount' = 0
                     /\ totalSubsidy' = 0
                     /\ prevoutSpent' = 0
                     /\ newOutputsExCb' = 0
                     /\ coinbaseAmt' = 0
                     /\ unspGenesis' = 0
                     /\ unspBip30' = 0
                     /\ unspScripts' = 0
                     /\ unspUnclaimed' = 0
    /\ UNCHANGED <<chainBlocks, chainTip, flushedTip, revertFailed, dbBestBlock,
                   heightIdx, hashIdx, dbMuHash>>

Next ==
    \/ InitIndex
    \/ SyncIndex
    \/ \E b \in Blocks : ConnectBlock(b)
    \/ FlushChainState
    \/ RestartIndex

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(InitIndex)
    /\ WF_vars(SyncIndex)

AccountingConservation ==
    (initialized /\ ~initFailed /\ ~revertFailed) =>
        /\ totalAmount + unspGenesis + unspBip30 + unspScripts + unspUnclaimed = totalSubsidy
        /\ totalAmount + prevoutSpent = coinbaseAmt + newOutputsExCb

MuHashMatchesUtxo ==
    (initialized /\ ~initFailed /\ ~revertFailed) =>
        muhash = IF bestBlock = NoBlock THEN {} ELSE GroundStatsTab[bestBlock].mh

StatsMatchGroundTruth ==
    (initialized /\ ~initFailed /\ ~revertFailed) =>
        LET g == IF bestBlock = NoBlock THEN ZeroStats ELSE GroundStatsTab[bestBlock]
        IN /\ txoutCount = g.tc
           /\ bogoSize = g.bs
           /\ totalAmount = g.ta
           /\ totalSubsidy = g.ts
           /\ prevoutSpent = g.ps
           /\ newOutputsExCb = g.ne
           /\ coinbaseAmt = g.cb
           /\ unspGenesis = g.ug
           /\ unspBip30 = g.ub
           /\ unspScripts = g.us
           /\ unspUnclaimed = g.uu

DbMuHashMatchesDbBest ==
    dbMuHash = IF dbBestBlock = NoBlock THEN {} ELSE ModelStatsTab[dbBestBlock].mh

RevertAssertNeverFails ==
    ~revertFailed

RestartNeverCorrupts ==
    ~initFailed

CurrentHashMatchesBest ==
    (initialized /\ ~initFailed /\ ~revertFailed) => (currentBlockHash = bestBlock)

PruneLockMatchesBest ==
    initialized =>
        LET exp == IF bestBlock = NoBlock THEN 0 ELSE BaseHeight + Height[bestBlock]
        IN IF synced /\ ~initFailed /\ ~revertFailed THEN pruneLock = exp
           ELSE pruneLock <= exp

CommittedWithinFlushedHeight ==
    dbBestBlock /= NoBlock => (flushedTip /= NoBlock /\ Height[dbBestBlock] <= Height[flushedTip])

ReorgedStatsRemainLookupable ==
    /\ \A b \in hashIdx : heightIdx[Height[b]] /= NoBlock /\ CanLookupOne(b)
    /\ (restarts = 0 /\ ~revertFailed /\ bestBlock /= NoBlock) =>
           \A b \in Blocks : (heightIdx[Height[b]] = b \/ b \in hashIdx) => CanLookupOne(b)

ActiveChainIndexedWhenSynced ==
    (initialized /\ ~initFailed /\ ~revertFailed /\ synced) =>
        /\ bestBlock = chainTip
        /\ \A a \in AOS[chainTip] :
            /\ CanLookupOne(a)
            /\ (restarts = 0) => (heightIdx[Height[a]] = a)

UnsyncedMatchesDbBest ==
    (~initialized \/ ~synced) => (bestBlock = dbBestBlock)

WNoReorgHashIdx ==
    hashIdx = {}

WNoRestartResync ==
    ~(restarts >= 1 /\ synced /\ bestBlock = chainTip /\ Height[chainTip] >= 2)

WNoUnspendable ==
    unspScripts = 0

WNoUnclaimedReward ==
    unspUnclaimed = 0

WNoUndoSpendRevert ==
    \A b \in hashIdx : BlkSpent[b] = {}

MaxHashIdxEntries == Cardinality(hashIdx)
MaxUtxoSetSize == Cardinality(muhash)

StartupCompletes ==
    (~initialized /\ ~initFailed /\ ~revertFailed) ~> (initialized \/ initFailed \/ revertFailed)

IndexEventuallySynced ==
    []<>(synced /\ bestBlock = chainTip /\ currentBlockHash = chainTip)

UnsyncedCatchesUp ==
    (initialized /\ ~initFailed /\ ~revertFailed /\ ~synced) ~>
        ((synced /\ bestBlock = chainTip /\ currentBlockHash = chainTip) \/ initFailed \/ revertFailed)

====
