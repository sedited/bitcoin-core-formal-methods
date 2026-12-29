---- MODULE BlockFilterIndex ----
EXTENDS Naturals, Integers, FiniteSets, BlockTree, Util

CONSTANTS MaxRestarts, Mut

VARIABLES
    chainBlocks,
    chainTip,
    flushedTip,
    initialized,
    initFailed,
    synced,
    bestBlock,
    dbBestBlock,
    pruneLock,
    heightIdx,
    hashIdx,
    flatWritten,
    nextPos,
    dbPos,
    lastHeader,
    headersCache,
    lookupFilter,
    lookupHeader,
    lookupRange0,
    lookupRange1,
    restarts,
    committed

vars == <<chainBlocks, chainTip, flushedTip, initialized, initFailed, synced,
          bestBlock, dbBestBlock, pruneLock, heightIdx, hashIdx, flatWritten,
          nextPos, dbPos, lastHeader, headersCache, lookupFilter, lookupHeader,
          lookupRange0, lookupRange1, restarts, committed>>

Blocks == 0..(N - 1)
MaxH == MaxOf({Height[b] : b \in Blocks})
Heights == 0..MaxH
MaxPos == 2 * N + 2

IsCheckpoint(b) == Height[b] = 0

CanLookupOneAt(hi, hx, b) ==
    /\ hi[Height[b]] /= NoBlock
    /\ (hi[Height[b]] = b \/ (Mut /= "lookup_no_hash_fallback" /\ b \in hx))

CanLookupOne(b) ==
    CanLookupOneAt(heightIdx, hashIdx, b)

LookupMap(hi, hx, fw) ==
    [b \in Blocks |-> CanLookupOneAt(hi, hx, b) /\ b \in fw]

CanLookupFilter(b) ==
    CanLookupOne(b) /\ b \in flatWritten

CanLookupHeader(b) ==
    (IsCheckpoint(b) /\ b \in headersCache) \/ CanLookupOne(b)

CanLookupRangeAt(hi, hx, fw, startH, stopB) ==
    /\ 0 <= startH
    /\ startH <= Height[stopB]
    /\ \A h \in startH..Height[stopB] : hi[h] /= NoBlock
    /\ \A a \in AOS[stopB] : Height[a] >= startH => (CanLookupOneAt(hi, hx, a) /\ a \in fw)

CanLookupRange(startH, stopB) ==
    CanLookupRangeAt(heightIdx, hashIdx, flatWritten, startH, stopB)

HeaderMap(hi, hx, hc) ==
    [b \in Blocks |-> (IsCheckpoint(b) /\ b \in hc) \/ CanLookupOneAt(hi, hx, b)]

RangeMap(hi, hx, fw, startH) ==
    [b \in Blocks |-> CanLookupRangeAt(hi, hx, fw, startH, b)]

Init ==
    /\ chainBlocks = {0}
    /\ chainTip = 0
    /\ flushedTip = NoBlock
    /\ initialized = FALSE
    /\ initFailed = FALSE
    /\ synced = FALSE
    /\ bestBlock = NoBlock
    /\ dbBestBlock = NoBlock
    /\ pruneLock = 0
    /\ heightIdx = [h \in Heights |-> NoBlock]
    /\ hashIdx = {}
    /\ flatWritten = {}
    /\ nextPos = 0
    /\ dbPos = 0
    /\ lastHeader = NoBlock
    /\ headersCache = {}
    /\ lookupFilter = [b \in Blocks |-> FALSE]
    /\ lookupHeader = [b \in Blocks |-> FALSE]
    /\ lookupRange0 = [b \in Blocks |-> FALSE]
    /\ lookupRange1 = [b \in Blocks |-> FALSE]
    /\ restarts = 0
    /\ committed = {}

TypeOK ==
    /\ chainBlocks \subseteq Blocks
    /\ chainTip \in chainBlocks
    /\ flushedTip \in chainBlocks \cup {NoBlock}
    /\ initialized \in BOOLEAN
    /\ initFailed \in BOOLEAN
    /\ synced \in BOOLEAN
    /\ bestBlock \in Blocks \cup {NoBlock}
    /\ dbBestBlock \in Blocks \cup {NoBlock}
    /\ pruneLock \in Heights
    /\ heightIdx \in [Heights -> Blocks \cup {NoBlock}]
    /\ hashIdx \subseteq Blocks
    /\ flatWritten \subseteq Blocks
    /\ nextPos \in 0..MaxPos
    /\ dbPos \in 0..MaxPos
    /\ lastHeader \in Blocks \cup {NoBlock}
    /\ headersCache \subseteq Blocks
    /\ lookupFilter \in [Blocks -> BOOLEAN]
    /\ lookupHeader \in [Blocks -> BOOLEAN]
    /\ lookupRange0 \in [Blocks -> BOOLEAN]
    /\ lookupRange1 \in [Blocks -> BOOLEAN]
    /\ restarts \in 0..MaxRestarts
    /\ committed \subseteq Blocks

InitIndex ==
    /\ ~initialized
    /\ ~initFailed
    /\ Mut /= "stall_init"
    /\ initialized' = TRUE
    /\ synced' = IF Mut = "init_always_synced" THEN TRUE ELSE FALSE
    /\ bestBlock' = NoBlock
    /\ pruneLock' = 0
    /\ lastHeader' = NoBlock
    /\ UNCHANGED <<chainBlocks, chainTip, flushedTip, initFailed, dbBestBlock,
                   heightIdx, hashIdx, flatWritten, nextPos, dbPos, headersCache, lookupFilter, lookupHeader, lookupRange0, lookupRange1, restarts, committed>>

SyncIndex ==
    /\ initialized
    /\ ~initFailed
    /\ ~synced
    /\ Mut /= "stall_sync"
    /\ ~(Mut = "stall_resync" /\ restarts > 0)
    /\ LET removed == IF bestBlock = NoBlock THEN {}
                      ELSE AOS[bestBlock] \ AOS[Fork(bestBlock, chainTip)]
           added == IF bestBlock = NoBlock THEN AOS[chainTip]
                    ELSE AOS[chainTip] \ AOS[Fork(bestBlock, chainTip)]
           rewHash == IF Mut = "no_rewind_hash_idx" THEN {}
                      ELSE {heightIdx[Height[r]] : r \in removed} \ {NoBlock}
           afterRewPos == IF removed /= {} /\ Mut /= "rewind_no_persist_pos" THEN nextPos ELSE dbPos
           newNextPos == nextPos + Cardinality(added)
           willCommit == (flushedTip /= NoBlock /\ chainTip \in AOS[flushedTip]) \/ (Mut = "commit_without_flush_check")
           newHx == hashIdx \cup rewHash
           newHi == [h \in Heights |->
                        IF \E a \in added : Height[a] = h
                        THEN CHOOSE a \in added : Height[a] = h
                        ELSE heightIdx[h]]
           newFw == flatWritten \cup added
       IN /\ hashIdx' = newHx
          /\ heightIdx' = newHi
          /\ flatWritten' = newFw
          /\ lookupFilter' = LookupMap(newHi, newHx, newFw)
          /\ lookupHeader' = HeaderMap(newHi, newHx, headersCache)
          /\ lookupRange0' = RangeMap(newHi, newHx, newFw, 0)
          /\ lookupRange1' = RangeMap(newHi, newHx, newFw, 1)
          /\ nextPos' = newNextPos
          /\ bestBlock' = chainTip
          /\ lastHeader' = chainTip
          /\ pruneLock' = IF Mut = "prune_lock_stale" THEN pruneLock ELSE Height[chainTip]
          /\ dbBestBlock' = IF willCommit THEN chainTip ELSE dbBestBlock
          /\ committed' = IF willCommit THEN committed \cup AOS[chainTip] ELSE committed
          /\ dbPos' = IF willCommit THEN newNextPos ELSE afterRewPos
          /\ synced' = TRUE
    /\ UNCHANGED <<chainBlocks, chainTip, flushedTip, initialized, initFailed, headersCache, restarts>>

ConnectBlock(b) ==
    /\ b \in Blocks \ chainBlocks
    /\ Par[b] \in chainBlocks
    /\ chainBlocks' = chainBlocks \cup {b}
    /\ IF CW[b] > CW[chainTip] THEN
           /\ chainTip' = b
           /\ IF initialized /\ ~initFailed /\ (synced \/ Mut = "block_connected_before_sync") THEN
                  LET removed == IF bestBlock = NoBlock THEN {}
                                 ELSE AOS[bestBlock] \ AOS[Fork(bestBlock, b)]
                      added == IF bestBlock = NoBlock THEN AOS[b]
                               ELSE AOS[b] \ AOS[Fork(bestBlock, b)]
                      rewHash == IF Mut = "no_rewind_hash_idx" THEN {}
                                 ELSE {heightIdx[Height[r]] : r \in removed} \ {NoBlock}
                      newNextPos == nextPos + Cardinality(added)
                      newHx == hashIdx \cup rewHash
                      newHi == [h \in Heights |->
                                   IF \E a \in added : Height[a] = h
                                   THEN CHOOSE a \in added : Height[a] = h
                                   ELSE heightIdx[h]]
                      newFw == flatWritten \cup added
                  IN /\ hashIdx' = newHx
                     /\ heightIdx' = newHi
                     /\ flatWritten' = newFw
                     /\ lookupFilter' = LookupMap(newHi, newHx, newFw)
                     /\ lookupHeader' = HeaderMap(newHi, newHx, headersCache)
                     /\ lookupRange0' = RangeMap(newHi, newHx, newFw, 0)
                     /\ lookupRange1' = RangeMap(newHi, newHx, newFw, 1)
                     /\ nextPos' = newNextPos
                     /\ dbPos' = IF Mut = "commit_without_flush_check" THEN newNextPos
                                 ELSE IF removed /= {} /\ Mut /= "rewind_no_persist_pos" THEN nextPos
                                 ELSE dbPos
                     /\ bestBlock' = b
                     /\ lastHeader' = b
                     /\ pruneLock' = IF Mut = "prune_lock_stale" THEN pruneLock ELSE Height[b]
                     /\ dbBestBlock' = IF Mut = "commit_without_flush_check" THEN b ELSE dbBestBlock
                     /\ committed' = IF Mut = "commit_without_flush_check" THEN committed \cup AOS[b] ELSE committed
              ELSE
                  UNCHANGED <<bestBlock, dbBestBlock, committed, pruneLock, heightIdx, hashIdx,
                              flatWritten, lookupFilter, lookupHeader, lookupRange0, lookupRange1, nextPos, dbPos, lastHeader>>
       ELSE
           UNCHANGED <<chainTip, bestBlock, dbBestBlock, committed, pruneLock, heightIdx, hashIdx,
                       flatWritten, lookupFilter, lookupHeader, lookupRange0, lookupRange1, nextPos, dbPos, lastHeader>>
    /\ UNCHANGED <<flushedTip, initialized, initFailed, synced, headersCache, restarts>>

FlushChainState ==
    /\ (flushedTip /= chainTip
        \/ (initialized /\ ~initFailed /\ synced /\ bestBlock /= NoBlock
            /\ bestBlock \in AOS[chainTip] /\ (dbBestBlock /= bestBlock \/ dbPos /= nextPos)))
    /\ flushedTip' = chainTip
    /\ IF initialized /\ ~initFailed /\ synced /\ bestBlock /= NoBlock /\ bestBlock \in AOS[chainTip] THEN
           /\ dbBestBlock' = bestBlock
           /\ committed' = committed \cup AOS[bestBlock]
           /\ dbPos' = nextPos
       ELSE
           UNCHANGED <<dbBestBlock, committed, dbPos>>
    /\ UNCHANGED <<chainBlocks, chainTip, initialized, initFailed, synced, bestBlock,
                   pruneLock, heightIdx, hashIdx, flatWritten, lookupFilter, lookupHeader, lookupRange0, lookupRange1, nextPos, lastHeader,
                   headersCache, restarts>>

LookupHeaderCheckpoint ==
    /\ initialized
    /\ ~initFailed
    /\ 0 \notin headersCache
    /\ heightIdx[0] = 0
    /\ headersCache' = headersCache \cup {0}
    /\ lookupHeader' = HeaderMap(heightIdx, hashIdx, headersCache \cup {0})
    /\ UNCHANGED <<chainBlocks, chainTip, flushedTip, initialized, initFailed, synced,
                   bestBlock, dbBestBlock, committed, pruneLock, heightIdx, hashIdx, flatWritten,
                   lookupFilter, lookupRange0, lookupRange1, nextPos, dbPos, lastHeader, restarts>>

RestartIndex ==
    /\ initialized
    /\ ~initFailed
    /\ restarts < MaxRestarts
    /\ restarts' = restarts + 1
    /\ headersCache' = {}
    /\ lookupHeader' = HeaderMap(heightIdx, hashIdx, {})
    /\ IF dbBestBlock = NoBlock THEN
           /\ bestBlock' = NoBlock
           /\ pruneLock' = 0
           /\ nextPos' = dbPos
           /\ lastHeader' = NoBlock
           /\ synced' = FALSE
           /\ initFailed' = FALSE
           /\ initialized' = TRUE
       ELSE
           LET initOk == (heightIdx[Height[dbBestBlock]] = dbBestBlock)
                         \/ (Mut = "fix_custom_init_lookup_one" /\ dbBestBlock \in hashIdx)
           IN /\ bestBlock' = dbBestBlock
              /\ pruneLock' = Height[dbBestBlock]
              /\ nextPos' = dbPos
              /\ IF initOk THEN
                     /\ initFailed' = FALSE
                     /\ initialized' = TRUE
                     /\ lastHeader' = dbBestBlock
                     /\ synced' = (dbBestBlock = chainTip)
                 ELSE
                     /\ initFailed' = TRUE
                     /\ initialized' = FALSE
                     /\ lastHeader' = NoBlock
                     /\ synced' = FALSE
    /\ UNCHANGED <<chainBlocks, chainTip, flushedTip, dbBestBlock, committed, heightIdx, hashIdx, flatWritten, lookupFilter, lookupRange0, lookupRange1, dbPos>>

Next ==
    \/ InitIndex
    \/ SyncIndex
    \/ \E b \in Blocks : ConnectBlock(b)
    \/ FlushChainState
    \/ LookupHeaderCheckpoint
    \/ RestartIndex

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(InitIndex)
    /\ WF_vars(SyncIndex)

ActiveChainIndexedWhenSynced ==
    (initialized /\ ~initFailed /\ synced) =>
        /\ bestBlock = chainTip
        /\ \A a \in AOS[chainTip] :
            /\ heightIdx[Height[a]] = a
            /\ CanLookupFilter(a)
            /\ CanLookupHeader(a)
            /\ CanLookupRange(0, a)

ReorgedBlocksRemainLookupable ==
    /\ \A b \in Blocks : lookupFilter[b] = CanLookupFilter(b)
    /\ \A b \in Blocks : lookupHeader[b] = CanLookupHeader(b)
    /\ \A b \in Blocks : lookupRange0[b] = CanLookupRange(0, b) /\ lookupRange1[b] = CanLookupRange(1, b)
    /\ \A b \in hashIdx :
        /\ b \in flatWritten
        /\ heightIdx[Height[b]] /= NoBlock => (CanLookupFilter(b) /\ CanLookupHeader(b))
    /\ \A b \in committed : CanLookupFilter(b) /\ CanLookupHeader(b)

WrittenFiltersRemainLookupable ==
    \A b \in flatWritten : CanLookupFilter(b) /\ CanLookupHeader(b)

CommittedWithinFlushedHeight ==
    dbBestBlock /= NoBlock => (flushedTip /= NoBlock /\ Height[dbBestBlock] <= Height[flushedTip])

DbPosBoundedByNextPos ==
    dbPos <= nextPos

PruneLockMatchesBestBlock ==
    initialized => (pruneLock = IF bestBlock = NoBlock THEN 0 ELSE Height[bestBlock])

LastHeaderMatchesBestBlock ==
    initialized => (lastHeader = bestBlock)

UnsyncedMatchesDbBest ==
    (~initialized \/ ~synced) => (bestBlock = dbBestBlock)

CheckpointsCacheValid ==
    /\ \A b \in headersCache : IsCheckpoint(b) /\ b \in flatWritten
    /\ \A b \in Blocks : CanLookupHeader(b) <=> CanLookupOne(b)

DbPosProtectsHashIdx ==
    hashIdx /= {} => dbPos >= MaxOf({Height[b] : b \in hashIdx}) + 1

RestartNeverCorrupts ==
    ~initFailed

WNoReorgHashIdx ==
    hashIdx = {}

WNoCheckpointCached ==
    headersCache = {}

WNoRestartResync ==
    ~(restarts >= 1 /\ synced /\ bestBlock = chainTip /\ Height[chainTip] >= 2)

WNoSecondCrash ==
    ~(restarts >= 2 /\ ~synced /\ dbBestBlock /= NoBlock /\ bestBlock /= chainTip)

WNoReturnReorg ==
    ~({2, 3, 4} \subseteq hashIdx /\ synced /\ bestBlock = 6)

MaxHashIdxEntries == Cardinality(hashIdx)
MaxFlatFilters == Cardinality(flatWritten)
MaxFlatFilePos == nextPos

StartupCompletes ==
    (~initialized /\ ~initFailed) ~> (initialized \/ initFailed)

IndexEventuallySynced ==
    []<>(synced /\ bestBlock = chainTip)

IndexSyncsOrFails ==
    []<>((synced /\ bestBlock = chainTip) \/ initFailed)

UnsyncedCatchesUp ==
    (initialized /\ ~initFailed /\ ~synced) ~> ((synced /\ bestBlock = chainTip) \/ initFailed)

====
