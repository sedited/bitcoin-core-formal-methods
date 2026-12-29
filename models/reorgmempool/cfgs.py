import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'ComponentInvs',
    'ClusterSizeBound',
    'NoConflictingConfirmAndMempool',
    'ChildrenRequireP',
    'MempoolMaturityAndFinality',
    'OrphanConsistency',
    'ConflictOrphanEvictedByBlock',
    'ReorgReinsertsZeroFeeP',
    'NoSibEvictAfterTrucViolation',
    'NoMempoolCycleOrDanglingDep',
    'ReorgPreservesValidBelowLimit',
    'ReorgFeeratePreserved',
    'BackToBackReorgNoStaleChild',
]

SIB_FIRST = ['NoSibEvictAfterTrucViolation'] + [i for i in SAFE if i != 'NoSibEvictAfterTrucViolation']
TRIM_FIRST = ['ReorgPreservesValidBelowLimit'] + [i for i in SAFE if i != 'ReorgPreservesValidBelowLimit']

SAFE_VS = SAFE + [
    'SignalFifoOrder',
    'SignalQueueBound',
    'UpdatedTipMatchesOnConnect',
    'InvalidateNoUpdatedTip',
    'EventualOrphanWorkSetOnDrain',
]

def cfg(with_maturity=False, with_async=False, with_lt_child=False, mut='none', invs=SAFE, props=(), live=False):
    return dict(
        defs=dict(
            WithMaturity='TRUE' if with_maturity else 'FALSE',
            WithAsyncSignals='TRUE' if with_async else 'FALSE',
            WithLtChild='TRUE' if with_lt_child else 'FALSE',
            Mut='"%s"' % mut,
        ),
        invs=invs,
        props=list(props),
        live=live,
    )

CFGS = {
    'reorg_reinsert': cfg(with_maturity=False, props=['ComponentSteps']),
    'reorg_maturity_locktime': cfg(with_maturity=True, props=['ComponentSteps']),
    'reorg_async_signals': cfg(with_maturity=True, with_async=True, invs=SAFE_VS, props=['ComponentSteps']),
    'reorg_trim_nonfinal': cfg(with_maturity=False, with_lt_child=True, props=['ComponentSteps']),
    'trim_before_reorg_mut': cfg(with_maturity=False, with_lt_child=True, mut='trim_before_reorg', invs=TRIM_FIRST),
    'conflict_not_evicted': cfg(with_maturity=False, mut='skip_conflict_evict'),
    'block_txs_kept': cfg(with_maturity=False, mut='skip_erase_for_block'),
    'reorg_txs_dropped': cfg(with_maturity=False, mut='skip_reorg_reinsert'),
    'cluster_not_trimmed': cfg(with_maturity=False, mut='skip_cluster_trim'),
    'sibling_after_reorg': cfg(with_maturity=False, mut='allow_sib_after_reorg', invs=SIB_FIRST),
    'immature_coinbase_kept': cfg(with_maturity=True, mut='skip_coinbase_maturity'),
    'locktime_not_rechecked': cfg(with_maturity=True, mut='skip_locktime_reorg'),
    'signals_misordered': cfg(with_maturity=False, with_async=True, mut='wrong_signal_order', invs=SAFE_VS),
    'reorg_truc_violation': cfg(with_maturity=False, invs=['WNoReorgTrucViolation']),
    'parent_child_package': cfg(with_maturity=False, invs=['WNo1p1cPkg']),
    'sibling_rejected_reorg': cfg(with_maturity=False, invs=['WNoPostReorgSibReject']),
    'recons_sibling_evicted': cfg(with_maturity=False, invs=['WNoOrphanReconsSibEvict']),
    'recons_truc_erased': cfg(with_maturity=False, invs=['WNoOrphanReconsTrucErase']),
    'orphan_recons_missed': cfg(with_maturity=False, invs=['WNoOrphanReconsMiss']),
    'maturity_survives_fork': cfg(with_maturity=True, invs=['WNoMaturitySurvivesFork']),
    'async_signal_lag': cfg(with_maturity=False, with_async=True, invs=['WNoVsAsyncLag']),
    'invalidate_stale_tip': cfg(with_maturity=False, with_async=True, invs=['WNoInvalWithoutUpdatedTip']),
    'reorg_reinsert_core': cfg(with_maturity=False, invs=[]),
    'maturity_locktime_core': cfg(with_maturity=True, invs=[]),
    'conflict_evict_core': cfg(with_maturity=False, mut='skip_conflict_evict', invs=[]),
    'block_txs_core': cfg(with_maturity=False, mut='skip_erase_for_block', invs=[]),
    'reorg_txs_core': cfg(with_maturity=False, mut='skip_reorg_reinsert', invs=[]),
    'cluster_trim_core': cfg(with_maturity=False, mut='skip_cluster_trim', invs=[]),
    'sibling_reorg_core': cfg(with_maturity=False, mut='allow_sib_after_reorg', invs=[]),
    'immature_coinbase_core': cfg(with_maturity=True, mut='skip_coinbase_maturity', invs=[]),
    'locktime_reorg_core': cfg(with_maturity=True, mut='skip_locktime_reorg', invs=[]),
    'trim_nonfinal_core': cfg(with_maturity=False, with_lt_child=True, invs=[]),
    'reorg_signals_live': cfg(with_maturity=False, with_async=True, invs=SAFE_VS, live=True,
                              props=['OrphanWorksetDrains', 'BlockEvictsConflictOrphan', 'ReorgTipAnnounced']),
    'block_orphan_unpurged': cfg(with_maturity=False, with_async=True, mut='skip_erase_for_block', invs=[], live=True,
                                 props=['BlockEvictsConflictOrphan']),
    'reorg_tip_unannounced': cfg(with_maturity=False, with_async=True, mut='skip_updated_tip', invs=[], live=True,
                                 props=['ReorgTipAnnounced']),
}

cfgmeta.run(D, CFGS, mod='ReorgMempool')
