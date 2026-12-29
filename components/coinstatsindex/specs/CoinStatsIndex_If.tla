---- MODULE CoinStatsIndex_If ----
EXTENDS Naturals, Integers, FiniteSets, BlockTree

CONSTANTS BaseHeight, NumCoins

VARIABLES
    absChainTip,
    absFlushedTip,
    absSynced,
    absBestBlock,
    absCommittedBlock,
    absIndexedBlocks,
    absMuHash,
    absTotalAmount,
    absTotalUnspendables,
    absTotalSubsidy

absVars == <<absChainTip, absFlushedTip, absSynced, absBestBlock, absCommittedBlock,
             absIndexedBlocks, absMuHash, absTotalAmount, absTotalUnspendables,
             absTotalSubsidy>>

AbsBlocks == 0..(N - 1)
AbsCoins == 0..(NumCoins - 1)

StatsPruneFloor(b) == IF b = NoBlock THEN 0 ELSE BaseHeight + Height[b]

CanCommitStats(best, flushed) == best /= NoBlock /\ flushed /= NoBlock /\ best \in AOS[flushed]

IsActiveChainStatsCovered(tip, indexed) == AOS[tip] \subseteq indexed

AbsInit ==
    /\ absChainTip = 0
    /\ absFlushedTip = NoBlock
    /\ absSynced = FALSE
    /\ absBestBlock = NoBlock
    /\ absCommittedBlock = NoBlock
    /\ absIndexedBlocks = {}
    /\ absMuHash = {}
    /\ absTotalAmount = 0
    /\ absTotalUnspendables = 0
    /\ absTotalSubsidy = 0

AbsTypeOK ==
    /\ absChainTip \in AbsBlocks
    /\ absFlushedTip \in AbsBlocks \cup {NoBlock}
    /\ absSynced \in BOOLEAN
    /\ absBestBlock \in AbsBlocks \cup {NoBlock}
    /\ absCommittedBlock \in AbsBlocks \cup {NoBlock}
    /\ absIndexedBlocks \subseteq AbsBlocks
    /\ absMuHash \subseteq AbsCoins
    /\ absTotalAmount \in Nat
    /\ absTotalUnspendables \in Nat
    /\ absTotalSubsidy \in Nat

AbsSyncedCoversChain ==
    absSynced => (absBestBlock = absChainTip /\ IsActiveChainStatsCovered(absChainTip, absIndexedBlocks))

AbsCommittedHeightBounded ==
    absCommittedBlock /= NoBlock => (absFlushedTip /= NoBlock /\ Height[absCommittedBlock] <= Height[absFlushedTip])

AbsConservation ==
    absTotalAmount + absTotalUnspendables = absTotalSubsidy

AbsSync ==
    /\ ~absSynced
    /\ absBestBlock' = absChainTip
    /\ absIndexedBlocks' \in SUBSET AbsBlocks
    /\ AOS[absChainTip] \subseteq absIndexedBlocks'
    /\ absCommittedBlock' = IF CanCommitStats(absChainTip, absFlushedTip)
                            THEN absChainTip ELSE absCommittedBlock
    /\ absMuHash' \subseteq AbsCoins
    /\ absTotalAmount' \in Nat
    /\ absTotalUnspendables' \in Nat
    /\ absTotalSubsidy' \in Nat
    /\ absTotalAmount' + absTotalUnspendables' = absTotalSubsidy'
    /\ absSynced' = TRUE
    /\ UNCHANGED <<absChainTip, absFlushedTip>>

AbsAdvanceChain ==
    /\ \E b \in AbsBlocks :
        /\ CW[b] > CW[absChainTip]
        /\ absChainTip' = b
        /\ IF absSynced THEN
               /\ absBestBlock' = b
               /\ absIndexedBlocks' = absIndexedBlocks \cup AOS[b]
               /\ absMuHash' \subseteq AbsCoins
               /\ absTotalAmount' \in Nat
               /\ absTotalUnspendables' \in Nat
               /\ absTotalSubsidy' \in Nat
               /\ absTotalAmount' + absTotalUnspendables' = absTotalSubsidy'
           ELSE
               UNCHANGED <<absBestBlock, absIndexedBlocks, absMuHash,
                           absTotalAmount, absTotalUnspendables, absTotalSubsidy>>
    /\ UNCHANGED <<absFlushedTip, absSynced, absCommittedBlock>>

AbsFlush ==
    /\ absFlushedTip' = absChainTip
    /\ IF absSynced /\ CanCommitStats(absBestBlock, absChainTip) THEN
           absCommittedBlock' = absBestBlock
       ELSE
           UNCHANGED absCommittedBlock
    /\ UNCHANGED <<absChainTip, absSynced, absBestBlock, absIndexedBlocks,
                   absMuHash, absTotalAmount, absTotalUnspendables, absTotalSubsidy>>

AbsRestart ==
    /\ absBestBlock' = absCommittedBlock
    /\ absSynced' \in {FALSE, absCommittedBlock = absChainTip}
    /\ absMuHash' \subseteq AbsCoins
    /\ absTotalAmount' \in Nat
    /\ absTotalUnspendables' \in Nat
    /\ absTotalSubsidy' \in Nat
    /\ absTotalAmount' + absTotalUnspendables' = absTotalSubsidy'
    /\ UNCHANGED <<absChainTip, absFlushedTip, absCommittedBlock, absIndexedBlocks>>

AbsNext ==
    \/ AbsSync
    \/ AbsAdvanceChain
    \/ AbsFlush
    \/ AbsRestart

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
