---- MODULE TxoSpenderIndex ----
EXTENDS Naturals, Integers, FiniteSets, BlockTree

CONSTANTS MaxRestarts, CollideHash, Mut

VARIABLES
    chainBlocks,
    chainTip,
    flushedTip,
    initialized,
    synced,
    bestBlock,
    dbBestBlock,
    spenderEntries,
    lookupSpender,
    restarts

vars == <<chainBlocks, chainTip, flushedTip, initialized, synced,
          bestBlock, dbBestBlock, spenderEntries, lookupSpender, restarts>>

Blocks == 0..(N - 1)
CBNull == 0
Outpoints == 1..6
AllOutpoints == 0..6
TxIdxs == 0..2
NoSpender == [blk |-> NoBlock, tx |-> -1]
SpenderResults == [blk : Blocks, tx : TxIdxs] \cup {NoSpender}
AllEntries == [h : AllOutpoints, blk : Blocks, tx : TxIdxs]

NonCbTxs(b) ==
    IF b = 1 THEN {1, 2}
    ELSE IF b \in {2, 3, 4, 5} THEN {1}
    ELSE {}

IndexedTxs(b) ==
    IF Mut = "index_coinbase_input" THEN {0} \cup NonCbTxs(b)
    ELSE NonCbTxs(b)

TxInputs(b, t) ==
    IF t = 0 THEN {CBNull}
    ELSE IF b = 1 /\ t = 1 THEN {1, 2}
    ELSE IF b = 1 /\ t = 2 THEN {5}
    ELSE IF b = 2 /\ t = 1 THEN {3, 4}
    ELSE IF b = 3 /\ t = 1 THEN {4}
    ELSE IF b = 4 /\ t = 1 THEN {6}
    ELSE IF b = 5 /\ t = 1 THEN {6}
    ELSE {}

HashOf(u) ==
    IF CollideHash /\ u = 3 THEN 1 ELSE u

EntriesOfBlock(b) ==
    UNION {{[h |-> HashOf(u), blk |-> b, tx |-> t] : u \in TxInputs(b, t)} : t \in IndexedTxs(b)}

EntryLt(a, b) ==
    a.blk < b.blk \/ (a.blk = b.blk /\ a.tx < b.tx)

FindSpenderAt(entries, tip, u) ==
    LET pref == {e \in entries : e.h = HashOf(u)}
        cand == IF Mut = "fix_active_chain_check"
                THEN {e \in pref : e.blk \in AOS[tip]}
                ELSE pref
        matched == IF Mut = "no_prevout_verify"
                   THEN cand
                   ELSE {e \in cand : u \in TxInputs(e.blk, e.tx)}
    IN IF matched = {} THEN NoSpender
       ELSE LET best == CHOOSE x \in matched : \A y \in matched : x = y \/ EntryLt(x, y)
            IN [blk |-> best.blk, tx |-> best.tx]

FindSpender(u) ==
    FindSpenderAt(spenderEntries, chainTip, u)

LookupMap(entries, tip) ==
    [u \in AllOutpoints |-> FindSpenderAt(entries, tip, u)]

ActiveSpentOutpoints(tip) ==
    UNION {UNION {TxInputs(b, t) : t \in NonCbTxs(b)} : b \in AOS[tip]}

Init ==
    /\ chainBlocks = {0}
    /\ chainTip = 0
    /\ flushedTip = 0
    /\ initialized = FALSE
    /\ synced = FALSE
    /\ bestBlock = NoBlock
    /\ dbBestBlock = NoBlock
    /\ spenderEntries = {}
    /\ lookupSpender = [u \in AllOutpoints |-> NoSpender]
    /\ restarts = 0

TypeOK ==
    /\ chainBlocks \subseteq Blocks
    /\ chainTip \in chainBlocks
    /\ flushedTip \in chainBlocks \cup {NoBlock}
    /\ initialized \in BOOLEAN
    /\ synced \in BOOLEAN
    /\ bestBlock \in Blocks \cup {NoBlock}
    /\ dbBestBlock \in Blocks \cup {NoBlock}
    /\ spenderEntries \subseteq AllEntries
    /\ lookupSpender \in [AllOutpoints -> SpenderResults]
    /\ restarts \in 0..MaxRestarts

InitIndex ==
    /\ ~initialized
    /\ Mut /= "stall_init"
    /\ initialized' = TRUE
    /\ synced' = FALSE
    /\ bestBlock' = NoBlock
    /\ UNCHANGED <<chainBlocks, chainTip, flushedTip, dbBestBlock,
                   spenderEntries, lookupSpender, restarts>>

SyncIndex ==
    /\ initialized
    /\ ~synced
    /\ Mut /= "stall_sync"
    /\ LET removed == IF bestBlock = NoBlock THEN {}
                      ELSE AOS[bestBlock] \ AOS[Fork(bestBlock, chainTip)]
           added == IF bestBlock = NoBlock THEN AOS[chainTip]
                    ELSE AOS[chainTip] \ AOS[Fork(bestBlock, chainTip)]
           afterRem == IF Mut = "no_custom_remove" THEN spenderEntries
                       ELSE spenderEntries \ UNION {EntriesOfBlock(r) : r \in removed}
           newEntries == afterRem \cup UNION {EntriesOfBlock(a) : a \in added}
           willCommit == (flushedTip /= NoBlock /\ chainTip \in AOS[flushedTip]) \/ (Mut = "commit_without_flush")
       IN /\ spenderEntries' = newEntries
          /\ lookupSpender' = LookupMap(newEntries, chainTip)
          /\ bestBlock' = chainTip
          /\ dbBestBlock' = IF willCommit THEN chainTip ELSE dbBestBlock
          /\ synced' = TRUE
    /\ UNCHANGED <<chainBlocks, chainTip, flushedTip, initialized, restarts>>

ConnectBlock(b) ==
    /\ b \in Blocks \ chainBlocks
    /\ Par[b] \in chainBlocks
    /\ chainBlocks' = chainBlocks \cup {b}
    /\ IF CW[b] > CW[chainTip] THEN
           /\ chainTip' = b
           /\ IF initialized /\ synced THEN
                  LET removed == IF bestBlock = NoBlock THEN {}
                                 ELSE AOS[bestBlock] \ AOS[Fork(bestBlock, b)]
                      added == IF bestBlock = NoBlock THEN AOS[b]
                               ELSE AOS[b] \ AOS[Fork(bestBlock, b)]
                      afterRem == IF Mut = "no_custom_remove" THEN spenderEntries
                                  ELSE spenderEntries \ UNION {EntriesOfBlock(r) : r \in removed}
                      newEntries == afterRem \cup UNION {EntriesOfBlock(a) : a \in added}
                  IN /\ spenderEntries' = newEntries
                     /\ lookupSpender' = LookupMap(newEntries, b)
                     /\ bestBlock' = b
                     /\ dbBestBlock' = IF Mut = "commit_without_flush" THEN b ELSE dbBestBlock
              ELSE
                  /\ lookupSpender' = LookupMap(spenderEntries, b)
                  /\ UNCHANGED <<bestBlock, dbBestBlock, spenderEntries>>
       ELSE
           UNCHANGED <<chainTip, bestBlock, dbBestBlock, spenderEntries, lookupSpender>>
    /\ UNCHANGED <<flushedTip, initialized, synced, restarts>>

FlushChainState ==
    /\ (flushedTip /= chainTip
        \/ (initialized /\ synced /\ bestBlock /= NoBlock
            /\ bestBlock \in AOS[chainTip] /\ dbBestBlock /= bestBlock))
    /\ flushedTip' = chainTip
    /\ IF initialized /\ synced /\ bestBlock /= NoBlock /\ bestBlock \in AOS[chainTip] THEN
           dbBestBlock' = bestBlock
       ELSE
           UNCHANGED dbBestBlock
    /\ UNCHANGED <<chainBlocks, chainTip, initialized, synced, bestBlock,
                   spenderEntries, lookupSpender, restarts>>

RestartIndex ==
    /\ initialized
    /\ restarts < MaxRestarts
    /\ restarts' = restarts + 1
    /\ bestBlock' = dbBestBlock
    /\ synced' = (dbBestBlock = chainTip)
    /\ initialized' = TRUE
    /\ UNCHANGED <<chainBlocks, chainTip, flushedTip, dbBestBlock,
                   spenderEntries, lookupSpender>>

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

ActiveSpendsFound ==
    (initialized /\ synced) =>
        \A b \in AOS[chainTip] :
            \A t \in NonCbTxs(b) :
                \A u \in TxInputs(b, t) :
                    lookupSpender[u] /= NoSpender

ActiveSpenderMatchesChain ==
    (initialized /\ synced) =>
        \A b \in AOS[chainTip] :
            \A t \in NonCbTxs(b) :
                \A u \in TxInputs(b, t) :
                    lookupSpender[u] = [blk |-> b, tx |-> t]

UnspentNeverHasSpender ==
    (initialized /\ synced) =>
        \A u \in Outpoints :
            u \notin ActiveSpentOutpoints(chainTip) => lookupSpender[u] = NoSpender

CoinbaseNeverIndexed ==
    /\ ~\E e \in spenderEntries : e.tx = 0
    /\ lookupSpender[CBNull] = NoSpender

HashCollisionSound ==
    /\ \A u \in AllOutpoints : lookupSpender[u] = FindSpender(u)
    /\ \A u \in Outpoints :
        lookupSpender[u] /= NoSpender => u \in TxInputs(lookupSpender[u].blk, lookupSpender[u].tx)

CleanReorgNoOrphans ==
    (restarts = 0 /\ initialized /\ synced) =>
        \A e \in spenderEntries : e.blk \in AOS[chainTip]

MultiInputAndIntraBlockSound ==
    (initialized /\ synced /\ 1 \in AOS[chainTip]) =>
        /\ lookupSpender[1] = [blk |-> 1, tx |-> 1]
        /\ lookupSpender[2] = [blk |-> 1, tx |-> 1]
        /\ lookupSpender[5] = [blk |-> 1, tx |-> 2]

CommittedWithinFlushedHeight ==
    dbBestBlock /= NoBlock => (flushedTip /= NoBlock /\ Height[dbBestBlock] <= Height[flushedTip])

UnsyncedMatchesDbBest ==
    (~initialized \/ ~synced) => (bestBlock = dbBestBlock)

WNoReorgErase ==
    ~(dbBestBlock = 2 /\ chainTip = 4 /\ synced /\ bestBlock = 4 /\ lookupSpender[3] = NoSpender)

WNoHashCollisionSkip ==
    ~(initialized /\ synced
      /\ \E e \in spenderEntries :
             e.h = HashOf(3)
             /\ 3 \notin TxInputs(e.blk, e.tx)
             /\ lookupSpender[3] /= NoSpender
             /\ EntryLt(e, lookupSpender[3]))

WNoIntraBlockSpend ==
    ~(initialized /\ synced
      /\ lookupSpender[5] = [blk |-> 1, tx |-> 2]
      /\ lookupSpender[1] = [blk |-> 1, tx |-> 1]
      /\ lookupSpender[2] = [blk |-> 1, tx |-> 1])

WNoRestartResync ==
    ~(restarts >= 1 /\ synced /\ bestBlock = chainTip /\ Height[chainTip] >= 2)

WNoStaleSpenderLeak ==
    ~(initialized /\ synced /\ chainTip = 4
      /\ lookupSpender[3] = [blk |-> 2, tx |-> 1]
      /\ lookupSpender[4] = [blk |-> 2, tx |-> 1])

MaxSpenderEntries == Cardinality(spenderEntries)

StartupCompletes ==
    (~initialized) ~> initialized

IndexEventuallySynced ==
    []<>(synced /\ bestBlock = chainTip)

UnsyncedCatchesUp ==
    (initialized /\ ~synced) ~> (synced /\ bestBlock = chainTip)

====
