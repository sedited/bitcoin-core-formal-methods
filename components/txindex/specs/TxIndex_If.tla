---- MODULE TxIndex_If ----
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

TxIndexAllowPrune == FALSE

CanCommitTxIndex(best, flushed) == best /= NoBlock /\ flushed /= NoBlock /\ best \in AOS[flushed]

IsActiveNonGenesisCovered(tip, indexed) == {a \in AOS[tip] : Height[a] > 0} \subseteq indexed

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

AbsSyncedCoversNonGenesis ==
    absSynced => (absBestBlock = absChainTip /\ IsActiveNonGenesisCovered(absChainTip, absIndexedBlocks))

AbsGenesisExcluded ==
    0 \notin absIndexedBlocks

AbsCommittedHeightBounded ==
    absCommittedBlock /= NoBlock => (absFlushedTip /= NoBlock /\ Height[absCommittedBlock] <= Height[absFlushedTip])

AbsSync ==
    /\ ~absSynced
    /\ absBestBlock' = absChainTip
    /\ absIndexedBlocks' = absIndexedBlocks \cup {a \in AOS[absChainTip] : Height[a] > 0}
    /\ absCommittedBlock' = IF CanCommitTxIndex(absChainTip, absFlushedTip)
                            THEN absChainTip ELSE absCommittedBlock
    /\ absSynced' = TRUE
    /\ UNCHANGED <<absChainTip, absFlushedTip>>

AbsAdvanceChain ==
    /\ \E b \in AbsBlocks :
        /\ CW[b] > CW[absChainTip]
        /\ absChainTip' = b
        /\ IF absSynced THEN
               /\ absBestBlock' = b
               /\ absIndexedBlocks' = absIndexedBlocks \cup {a \in AOS[b] : Height[a] > 0}
           ELSE
               UNCHANGED <<absBestBlock, absIndexedBlocks>>
    /\ UNCHANGED <<absFlushedTip, absSynced, absCommittedBlock>>

AbsFlush ==
    /\ absFlushedTip' = absChainTip
    /\ IF absSynced /\ CanCommitTxIndex(absBestBlock, absChainTip) THEN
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
