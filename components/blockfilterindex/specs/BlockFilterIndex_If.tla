---- MODULE BlockFilterIndex_If ----
EXTENDS Naturals, Integers, FiniteSets, BlockTree

VARIABLES
    absChainTip,
    absFlushedTip,
    absSynced,
    absBestBlock,
    absCommittedBlock,
    absIndexedBlocks

absVars == <<absChainTip, absFlushedTip, absSynced, absBestBlock, absCommittedBlock, absIndexedBlocks>>

AbsBlocks == 0..(N - 1)

FilterPruneFloor(b) == IF b = NoBlock THEN 0 ELSE Height[b]

CanCommitIndex(best, flushed) == best /= NoBlock /\ flushed /= NoBlock /\ best \in AOS[flushed]

IsActiveChainCovered(tip, indexed) == AOS[tip] \subseteq indexed

AbsInit ==
    /\ absChainTip = 0
    /\ absFlushedTip = NoBlock
    /\ absSynced = FALSE
    /\ absBestBlock = NoBlock
    /\ absCommittedBlock = NoBlock
    /\ absIndexedBlocks = {}

AbsTypeOK ==
    /\ absChainTip \in AbsBlocks
    /\ absFlushedTip \in AbsBlocks \cup {NoBlock}
    /\ absSynced \in BOOLEAN
    /\ absBestBlock \in AbsBlocks \cup {NoBlock}
    /\ absCommittedBlock \in AbsBlocks \cup {NoBlock}
    /\ absIndexedBlocks \subseteq AbsBlocks

AbsSyncedCoversChain ==
    absSynced => (absBestBlock = absChainTip /\ IsActiveChainCovered(absChainTip, absIndexedBlocks))

AbsCommittedHeightBounded ==
    absCommittedBlock /= NoBlock => (absFlushedTip /= NoBlock /\ Height[absCommittedBlock] <= Height[absFlushedTip])

AbsSync ==
    /\ ~absSynced
    /\ absBestBlock' = absChainTip
    /\ absIndexedBlocks' \in SUBSET AbsBlocks
    /\ AOS[absChainTip] \subseteq absIndexedBlocks'
    /\ absCommittedBlock' = IF CanCommitIndex(absChainTip, absFlushedTip)
                            THEN absChainTip ELSE absCommittedBlock
    /\ absSynced' = TRUE
    /\ UNCHANGED <<absChainTip, absFlushedTip>>

AbsAdvanceChain ==
    /\ \E b \in AbsBlocks :
        /\ CW[b] > CW[absChainTip]
        /\ absChainTip' = b
        /\ IF absSynced THEN
               /\ absBestBlock' = b
               /\ absIndexedBlocks' = absIndexedBlocks \cup AOS[b]
           ELSE
               UNCHANGED <<absBestBlock, absIndexedBlocks>>
    /\ UNCHANGED <<absFlushedTip, absSynced, absCommittedBlock>>

AbsFlush ==
    /\ absFlushedTip' = absChainTip
    /\ IF absSynced /\ CanCommitIndex(absBestBlock, absChainTip) THEN
           absCommittedBlock' = absBestBlock
       ELSE
           UNCHANGED absCommittedBlock
    /\ UNCHANGED <<absChainTip, absSynced, absBestBlock, absIndexedBlocks>>

AbsRestart ==
    /\ absBestBlock' = absCommittedBlock
    /\ absSynced' \in {FALSE, absCommittedBlock = absChainTip}
    /\ UNCHANGED <<absChainTip, absFlushedTip, absCommittedBlock, absIndexedBlocks>>

AbsNext ==
    \/ AbsSync
    \/ AbsAdvanceChain
    \/ AbsFlush
    \/ AbsRestart

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
