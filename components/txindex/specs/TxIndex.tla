---- MODULE TxIndex ----
EXTENDS Naturals, Integers, FiniteSets, BlockTree, Util

CONSTANTS MaxRestarts, Mut, BlockTxs, TxPrefix, LegacyTip

VARIABLES
    chainBlocks,
    chainTip,
    flushedTip,
    haveData,
    initialized,
    synced,
    bestBlock,
    restarts,
    dbBestV2,
    dbBestLegacy,
    hasLegacy,
    nextBlockSeq,
    blockHashToSeq,
    blockSeqToHash,
    hashedEntries,
    legacyEntries,
    txLookup,
    corruptErr

vars == <<chainBlocks, chainTip, flushedTip, haveData, initialized, synced,
          bestBlock, restarts, dbBestV2, dbBestLegacy, hasLegacy, nextBlockSeq,
          blockHashToSeq, blockSeqToHash, hashedEntries, legacyEntries, txLookup, corruptErr>>

Blocks == 0..(N - 1)
Txs == UNION {BlockTxs[b] : b \in Blocks}
Prefixes == {TxPrefix[t] : t \in Txs}
NoSeq == -1
NoTx == -1
MaxSeq == 2 * N + 2
SeqDom == 0..(MaxSeq - 1)
EntrySet == [prefix : Prefixes, seq : SeqDom, tx : Txs]

EffectiveDbBest ==
    IF dbBestV2 /= NoBlock THEN dbBestV2 ELSE dbBestLegacy

ReadDbBest ==
    IF Mut = "read_legacy_best_first" THEN
        IF dbBestLegacy /= NoBlock THEN dbBestLegacy ELSE dbBestV2
    ELSE
        EffectiveDbBest

EligibleBlocks(B) ==
    IF Mut = "index_genesis" THEN B ELSE {b \in B : Height[b] > 0}

ToAppend(B, h2s) ==
    IF Mut = "no_idempotency_guard"
    THEN EligibleBlocks(B)
    ELSE {b \in EligibleBlocks(B) : h2s[b] = NoSeq}

AssignedSeq(b, app, nSeq) ==
    nSeq + Cardinality({c \in app : Height[c] < Height[b]})

LookupCorrupt(s2h, ents, tip, hd) ==
    \E e \in ents :
        \/ e.seq \notin SeqDom
        \/ s2h[e.seq] = NoBlock
        \/ (s2h[e.seq] \in AOS[tip] /\ s2h[e.seq] \notin hd)

ValidCandidatesAt(t, cb, tip, hd, s2h, ents) ==
    {e \in ents :
        /\ e.prefix = TxPrefix[t]
        /\ s2h[e.seq] /= NoBlock
        /\ LET blk == s2h[e.seq]
           IN /\ blk \in cb
              /\ (blk \in hd \/ blk \in AOS[tip])}

ValidCandidates(t) ==
    ValidCandidatesAt(t, chainBlocks, chainTip, haveData, blockSeqToHash, hashedEntries)

MatchingCandidatesAt(t, cb, tip, hd, s2h, ents) ==
    {e \in ValidCandidatesAt(t, cb, tip, hd, s2h, ents) :
        /\ s2h[e.seq] \in hd
        /\ (Mut = "no_txid_verify" \/ e.tx = t)}

MatchingCandidates(t) ==
    MatchingCandidatesAt(t, chainBlocks, chainTip, haveData, blockSeqToHash, hashedEntries)

BetterCandAt(e1, e2, tip, s2h) ==
    IF Mut = "no_active_sort" THEN
        (e1.seq < e2.seq) \/ (e1.seq = e2.seq /\ e1.tx <= e2.tx)
    ELSE
        LET a1 == s2h[e1.seq] \in AOS[tip]
            a2 == s2h[e2.seq] \in AOS[tip]
        IN \/ (a1 /\ ~a2)
           \/ (a1 = a2 /\ e1.seq > e2.seq)
           \/ (a1 = a2 /\ e1.seq = e2.seq /\ e1.tx <= e2.tx)

BestV2CandAt(t, cb, tip, hd, s2h, ents) ==
    LET mc == MatchingCandidatesAt(t, cb, tip, hd, s2h, ents)
    IN CHOOSE e \in mc :
        \A o \in mc : BetterCandAt(e, o, tip, s2h)

BestV2Cand(t) ==
    BestV2CandAt(t, chainBlocks, chainTip, haveData, blockSeqToHash, hashedEntries)

LegacyBlockAt(t, hasLeg, legEnts) ==
    IF hasLeg /\ Mut /= "no_legacy_fallback"
    THEN legEnts[t]
    ELSE NoBlock

FindTxAt(t, cb, tip, hd, s2h, ents, hasLeg, legEnts) ==
    LET mc == MatchingCandidatesAt(t, cb, tip, hd, s2h, ents)
        lb == LegacyBlockAt(t, hasLeg, legEnts)
    IN IF mc /= {} THEN
           LET best == BestV2CandAt(t, cb, tip, hd, s2h, ents)
               bblk == s2h[best.seq]
           IN IF Mut = "fix_active_legacy_precedence"
                 /\ bblk \notin AOS[tip]
                 /\ lb /= NoBlock
                 /\ lb \in AOS[tip]
              THEN lb
              ELSE bblk
       ELSE lb

FindTx(t) ==
    FindTxAt(t, chainBlocks, chainTip, haveData, blockSeqToHash, hashedEntries, hasLegacy, legacyEntries)

FindTxMap(cb, tip, hd, s2h, ents, hasLeg, legEnts) ==
    [t \in Txs |-> FindTxAt(t, cb, tip, hd, s2h, ents, hasLeg, legEnts)]

FindTxId(t) ==
    LET mc == MatchingCandidates(t)
        lb == LegacyBlockAt(t, hasLegacy, legacyEntries)
    IN IF mc /= {} THEN
           LET best == BestV2Cand(t)
               bblk == blockSeqToHash[best.seq]
           IN IF Mut = "fix_active_legacy_precedence"
                 /\ bblk \notin AOS[chainTip]
                 /\ lb /= NoBlock
                 /\ lb \in AOS[chainTip]
              THEN t
              ELSE best.tx
       ELSE IF lb /= NoBlock THEN t ELSE NoTx

InitLegacyMap ==
    [t \in Txs |->
        IF LegacyTip /= NoBlock /\ \E b \in AOS[LegacyTip] : Height[b] > 0 /\ t \in BlockTxs[b]
        THEN CHOOSE b \in AOS[LegacyTip] : Height[b] > 0 /\ t \in BlockTxs[b]
        ELSE NoBlock]

Init ==
    LET initCb == IF LegacyTip = NoBlock THEN {0} ELSE AOS[LegacyTip]
        initTip == IF LegacyTip = NoBlock THEN 0 ELSE LegacyTip
        initS2H == [s \in SeqDom |-> NoBlock]
        initHasLeg == (LegacyTip /= NoBlock)
        initLeg == InitLegacyMap
    IN /\ chainBlocks = initCb
       /\ chainTip = initTip
       /\ flushedTip = LegacyTip
       /\ haveData = initCb
       /\ initialized = FALSE
       /\ synced = FALSE
       /\ bestBlock = NoBlock
       /\ restarts = 0
       /\ dbBestV2 = NoBlock
       /\ dbBestLegacy = LegacyTip
       /\ hasLegacy = initHasLeg
       /\ nextBlockSeq = 0
       /\ blockHashToSeq = [b \in Blocks |-> NoSeq]
       /\ blockSeqToHash = initS2H
       /\ hashedEntries = {}
       /\ legacyEntries = initLeg
       /\ txLookup = FindTxMap(initCb, initTip, initCb, initS2H, {}, initHasLeg, initLeg)
       /\ corruptErr = FALSE

TypeOK ==
    /\ chainBlocks \subseteq Blocks
    /\ chainTip \in chainBlocks
    /\ flushedTip \in chainBlocks \cup {NoBlock}
    /\ haveData \subseteq chainBlocks
    /\ initialized \in BOOLEAN
    /\ synced \in BOOLEAN
    /\ bestBlock \in Blocks \cup {NoBlock}
    /\ restarts \in 0..MaxRestarts
    /\ dbBestV2 \in Blocks \cup {NoBlock}
    /\ dbBestLegacy \in Blocks \cup {NoBlock}
    /\ hasLegacy \in BOOLEAN
    /\ nextBlockSeq \in 0..MaxSeq
    /\ blockHashToSeq \in [Blocks -> SeqDom \cup {NoSeq}]
    /\ blockSeqToHash \in [SeqDom -> Blocks \cup {NoBlock}]
    /\ hashedEntries \subseteq EntrySet
    /\ legacyEntries \in [Txs -> Blocks \cup {NoBlock}]
    /\ txLookup \in [Txs -> Blocks \cup {NoBlock}]
    /\ corruptErr \in BOOLEAN

InitIndex ==
    /\ ~initialized
    /\ ~corruptErr
    /\ initialized' = TRUE
    /\ bestBlock' = ReadDbBest
    /\ synced' = (ReadDbBest = chainTip)
    /\ UNCHANGED <<chainBlocks, chainTip, flushedTip, haveData, restarts,
                   dbBestV2, dbBestLegacy, hasLegacy, nextBlockSeq,
                   blockHashToSeq, blockSeqToHash, hashedEntries, legacyEntries, txLookup, corruptErr>>

SyncIndex ==
    /\ initialized
    /\ ~corruptErr
    /\ ~synced
    /\ Mut /= "stall_sync"
    /\ ~(Mut = "stall_legacy_sync" /\ hasLegacy)
    /\ LET added == IF bestBlock = NoBlock THEN AOS[chainTip]
                    ELSE AOS[chainTip] \ AOS[Fork(bestBlock, chainTip)]
           app == ToAppend(added, blockHashToSeq)
           newNextSeq == nextBlockSeq + Cardinality(app)
           newH2S == [b \in Blocks |->
                         IF b \in app THEN AssignedSeq(b, app, nextBlockSeq)
                         ELSE blockHashToSeq[b]]
           newS2H == [s \in SeqDom |->
                         IF \E b \in app : AssignedSeq(b, app, nextBlockSeq) = s
                         THEN CHOOSE b \in app : AssignedSeq(b, app, nextBlockSeq) = s
                         ELSE blockSeqToHash[s]]
           newEnts == hashedEntries \cup
                      UNION {{[prefix |-> TxPrefix[t],
                               seq |-> AssignedSeq(b, app, nextBlockSeq),
                               tx |-> t] : t \in BlockTxs[b]} : b \in app}
           willCommit == (flushedTip /= NoBlock /\ chainTip \in AOS[flushedTip])
                         \/ (Mut = "commit_without_flush")
       IN /\ nextBlockSeq' = newNextSeq
          /\ blockHashToSeq' = newH2S
          /\ blockSeqToHash' = newS2H
          /\ hashedEntries' = newEnts
          /\ txLookup' = FindTxMap(chainBlocks, chainTip, haveData, newS2H, newEnts, hasLegacy, legacyEntries)
          /\ bestBlock' = chainTip
          /\ dbBestV2' = IF willCommit THEN chainTip ELSE dbBestV2
          /\ synced' = TRUE
          /\ corruptErr' = corruptErr \/ LookupCorrupt(newS2H, newEnts, chainTip, haveData)
    /\ UNCHANGED <<chainBlocks, chainTip, flushedTip, haveData, initialized,
                   restarts, dbBestLegacy, hasLegacy, legacyEntries>>

ConnectBlock(b) ==
    /\ b \in Blocks \ chainBlocks
    /\ Par[b] \in chainBlocks
    /\ LET newCb == chainBlocks \cup {b}
           newHd == haveData \cup {b}
       IN /\ chainBlocks' = newCb
          /\ haveData' = newHd
          /\ IF CW[b] > CW[chainTip] /\ AOS[Par[b]] \subseteq haveData THEN
                 /\ chainTip' = b
                 /\ IF initialized /\ ~corruptErr /\ synced THEN
                        LET added == IF bestBlock = NoBlock THEN AOS[b]
                                     ELSE AOS[b] \ AOS[Fork(bestBlock, b)]
                            app == ToAppend(added, blockHashToSeq)
                            newNextSeq == nextBlockSeq + Cardinality(app)
                            newH2S == [x \in Blocks |->
                                          IF x \in app THEN AssignedSeq(x, app, nextBlockSeq)
                                          ELSE blockHashToSeq[x]]
                            newS2H == [s \in SeqDom |->
                                          IF \E x \in app : AssignedSeq(x, app, nextBlockSeq) = s
                                          THEN CHOOSE x \in app : AssignedSeq(x, app, nextBlockSeq) = s
                                          ELSE blockSeqToHash[s]]
                            newEnts == hashedEntries \cup
                                       UNION {{[prefix |-> TxPrefix[t],
                                                seq |-> AssignedSeq(x, app, nextBlockSeq),
                                                tx |-> t] : t \in BlockTxs[x]} : x \in app}
                        IN /\ nextBlockSeq' = newNextSeq
                           /\ blockHashToSeq' = newH2S
                           /\ blockSeqToHash' = newS2H
                           /\ hashedEntries' = newEnts
                           /\ txLookup' = FindTxMap(newCb, b, newHd, newS2H, newEnts, hasLegacy, legacyEntries)
                           /\ bestBlock' = b
                           /\ dbBestV2' = IF Mut = "commit_without_flush" THEN b ELSE dbBestV2
                           /\ corruptErr' = corruptErr \/ LookupCorrupt(newS2H, newEnts, b, newHd)
                    ELSE
                        /\ txLookup' = FindTxMap(newCb, b, newHd, blockSeqToHash, hashedEntries, hasLegacy, legacyEntries)
                        /\ corruptErr' = corruptErr \/ LookupCorrupt(blockSeqToHash, hashedEntries, b, newHd)
                        /\ UNCHANGED <<bestBlock, dbBestV2, nextBlockSeq, blockHashToSeq,
                                       blockSeqToHash, hashedEntries>>
             ELSE
                 /\ txLookup' = FindTxMap(newCb, chainTip, newHd, blockSeqToHash, hashedEntries, hasLegacy, legacyEntries)
                 /\ UNCHANGED <<chainTip, bestBlock, dbBestV2, nextBlockSeq, blockHashToSeq,
                                blockSeqToHash, hashedEntries, corruptErr>>
    /\ UNCHANGED <<flushedTip, initialized, synced, restarts, dbBestLegacy, hasLegacy, legacyEntries>>

FlushChainState ==
    /\ (flushedTip /= chainTip
        \/ (initialized /\ ~corruptErr /\ synced /\ bestBlock /= NoBlock
            /\ bestBlock \in AOS[chainTip] /\ dbBestV2 /= bestBlock))
    /\ flushedTip' = chainTip
    /\ IF initialized /\ ~corruptErr /\ synced /\ bestBlock /= NoBlock
          /\ (bestBlock \in AOS[chainTip] \/ Mut = "commit_without_flush")
       THEN dbBestV2' = bestBlock
       ELSE UNCHANGED dbBestV2
    /\ UNCHANGED <<chainBlocks, chainTip, haveData, initialized, synced, bestBlock,
                   restarts, dbBestLegacy, hasLegacy, nextBlockSeq, blockHashToSeq,
                   blockSeqToHash, hashedEntries, legacyEntries, txLookup, corruptErr>>

RestartIndex ==
    /\ initialized
    /\ ~corruptErr
    /\ restarts < MaxRestarts
    /\ restarts' = restarts + 1
    /\ bestBlock' = ReadDbBest
    /\ synced' = (ReadDbBest = chainTip)
    /\ UNCHANGED <<chainBlocks, chainTip, flushedTip, haveData, initialized,
                   dbBestV2, dbBestLegacy, hasLegacy, nextBlockSeq,
                   blockHashToSeq, blockSeqToHash, hashedEntries, legacyEntries, txLookup, corruptErr>>

DropInactiveBlockData(b) ==
    /\ b \in haveData
    /\ b \notin AOS[chainTip]
    /\ \A t \in Txs : legacyEntries[t] /= b
    /\ LET newHd == haveData \ {b}
       IN /\ haveData' = newHd
          /\ txLookup' = FindTxMap(chainBlocks, chainTip, newHd, blockSeqToHash, hashedEntries, hasLegacy, legacyEntries)
          /\ corruptErr' = corruptErr \/ LookupCorrupt(blockSeqToHash, hashedEntries, chainTip, newHd)
    /\ UNCHANGED <<chainBlocks, chainTip, flushedTip, initialized, synced, bestBlock,
                   restarts, dbBestV2, dbBestLegacy, hasLegacy, nextBlockSeq,
                   blockHashToSeq, blockSeqToHash, hashedEntries, legacyEntries>>

Next ==
    \/ InitIndex
    \/ SyncIndex
    \/ \E b \in Blocks : ConnectBlock(b)
    \/ FlushChainState
    \/ RestartIndex
    \/ \E b \in Blocks : DropInactiveBlockData(b)

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(InitIndex)
    /\ WF_vars(SyncIndex)

SeqHashBijection ==
    /\ \A s \in SeqDom : (s < nextBlockSeq) <=> (blockSeqToHash[s] /= NoBlock)
    /\ \A b \in Blocks :
        blockHashToSeq[b] /= NoSeq =>
            /\ blockHashToSeq[b] < nextBlockSeq
            /\ blockSeqToHash[blockHashToSeq[b]] = b
    /\ \A s \in SeqDom :
        blockSeqToHash[s] /= NoBlock => blockHashToSeq[blockSeqToHash[s]] = s

ActiveTxsFoundInActive ==
    /\ \A t \in Txs : txLookup[t] = FindTx(t)
    /\ (initialized /\ synced) =>
           /\ bestBlock = chainTip
           /\ \A a \in AOS[chainTip] :
               Height[a] > 0 =>
                   \A t \in BlockTxs[a] : FindTx(t) = a

GenesisNeverIndexed ==
    /\ blockHashToSeq[0] = NoSeq
    /\ \A s \in SeqDom : blockSeqToHash[s] /= 0
    /\ \A t \in BlockTxs[0] : FindTx(t) = NoBlock

PrefixCollisionSound ==
    \A t \in Txs : FindTx(t) /= NoBlock => FindTxId(t) = t

IdempotentReappend ==
    /\ \A e \in hashedEntries :
        /\ e.seq < nextBlockSeq
        /\ blockSeqToHash[e.seq] /= NoBlock
        /\ blockHashToSeq[blockSeqToHash[e.seq]] = e.seq
    /\ Cardinality({b \in Blocks : blockHashToSeq[b] /= NoSeq}) = nextBlockSeq

LegacyUpgradePreservesLookup ==
    hasLegacy =>
        \A t \in Txs :
            legacyEntries[t] /= NoBlock => FindTx(t) /= NoBlock

StaleInactiveBlockSafe ==
    /\ ~corruptErr
    /\ \A t \in Txs :
        FindTx(t) /= NoBlock =>
            /\ FindTx(t) \in chainBlocks
            /\ FindTx(t) \in haveData

CommittedWithinFlushedHeight ==
    EffectiveDbBest /= NoBlock =>
        (flushedTip /= NoBlock /\ Height[EffectiveDbBest] <= Height[flushedTip])

UnsyncedMatchesDbBest ==
    /\ (~initialized => bestBlock = NoBlock)
    /\ ((initialized /\ ~synced) => bestBlock = EffectiveDbBest)

WNoDuplicateTxReorg ==
    ~\E t \in Txs :
        /\ Cardinality(MatchingCandidates(t)) >= 2
        /\ FindTx(t) \in AOS[chainTip]

WNoPrefixCollisionResolved ==
    ~\E t \in Txs :
        /\ \E e1, e2 \in ValidCandidates(t) :
            /\ e1.tx = t
            /\ e2.tx /= t
            /\ e2.seq > e1.seq
        /\ FindTx(t) /= NoBlock
        /\ FindTxId(t) = t

WNoLegacyFallback ==
    ~(initialized /\ hasLegacy /\ \E t \in Txs :
        MatchingCandidates(t) = {} /\ FindTx(t) /= NoBlock /\ FindTx(t) = legacyEntries[t])

WNoStaleV2BeatsActiveLegacy ==
    ~(initialized /\ synced /\ \E a \in AOS[chainTip] :
        Height[a] > 0 /\ \E t \in BlockTxs[a] :
            /\ legacyEntries[t] = a
            /\ FindTx(t) /= NoBlock
            /\ FindTx(t) \notin AOS[chainTip])

MaxBlockSeq == nextBlockSeq
MaxHashedEntries == Cardinality(hashedEntries)

StartupCompletes ==
    (~initialized /\ ~corruptErr) ~> (initialized \/ corruptErr)

IndexEventuallySynced ==
    []<>(synced /\ bestBlock = chainTip)

UnsyncedCatchesUp ==
    (initialized /\ ~corruptErr /\ ~synced) ~> ((synced /\ bestBlock = chainTip) \/ corruptErr)

PostLegacyIndexedV2 ==
    []<>(synced /\ ((Height[chainTip] > 0 /\ (LegacyTip = NoBlock \/ chainTip \notin AOS[LegacyTip])) => blockHashToSeq[chainTip] /= NoSeq))

====
