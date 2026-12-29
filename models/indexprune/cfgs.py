import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'ComponentInvs',
    'PruneRespectsAllIndexLocks',
    'PruneRespectsKeepDepth',
    'PruneCompatibleOnlyInPruneMode',
    'IndexReadsNeverPruned',
    'ActiveChainCoveredWhenSynced',
    'CommittedWithinFlushedChain',
    'CoinStatsMatchesActiveBest',
    'SpenderMatchesActiveBest',
    'VsSerialAndBounded',
]

def cfg(
    prune=True,
    base_h=300,
    ckpt=False,
    reorg=True,
    restart=False,
    mut='none',
    fix=None,
    invs=None,
    live=False,
    props=(),
    link=False,
    spec=None,
):
    if invs is None:
        invs = [] if link else SAFE
    return dict(
        mod='IndexPruneLink' if link else 'IndexPrune',
        spec=spec or ('LinkSpec' if link else ('LiveSpec' if live else 'Spec')),
        defs=dict(
            PruneMode='TRUE' if prune else 'FALSE',
            BaseHeight=str(base_h),
            InitBfiCkpt='TRUE' if ckpt else 'FALSE',
            AllowReorg='TRUE' if reorg else 'FALSE',
            AllowRestart='TRUE' if restart else 'FALSE',
            Mut='"%s"' % (fix or mut),
        ),
        invs=['TypeOK'] + list(invs),
        props=list(props),
        fix=fix,
    )

CFGS = {
    'prune_locks_safe': cfg(prune=True, base_h=300, ckpt=False, reorg=True, restart=False),
    'prune_buffer_safe': cfg(prune=True, base_h=300, ckpt=True, reorg=True, restart=False),
    'all_indexes_safe': cfg(prune=False, base_h=100, ckpt=False, reorg=True, restart=False),
    'restart_fixed_prune': cfg(prune=True, base_h=300, ckpt=False, reorg=True, restart=True, fix='fix_lock_and_backlog'),
    'restart_fixed_all': cfg(prune=False, base_h=100, ckpt=False, reorg=True, restart=True, fix='fix_lock_and_backlog'),
    'uncommitted_lock_bug': cfg(prune=True, base_h=300, ckpt=False, reorg=False, restart=True, invs=['IndexReadsNeverPruned']),
    'stale_rewind_restart': cfg(prune=False, base_h=100, ckpt=False, reorg=True, restart=True, invs=['ComponentInvs']),
    'prune_locks_live': cfg(
        prune=True, base_h=300, ckpt=False, reorg=True, restart=False, live=True,
        props=['AllEnabledEventuallySynced', 'IndexesCatchUpToTip', 'PrunableFilesEventuallyPruned'],
    ),
    'prune_buffer_live': cfg(
        prune=True, base_h=300, ckpt=True, reorg=True, restart=False, live=True,
        props=['AllEnabledEventuallySynced', 'IndexesCatchUpToTip', 'PrunableFilesEventuallyPruned'],
    ),
    'all_indexes_live': cfg(
        prune=False, base_h=100, ckpt=False, reorg=True, restart=False, live=True,
        props=['AllEnabledEventuallySynced', 'IndexesCatchUpToTip'],
    ),
    'stall_bfi_sync': cfg(
        prune=True, base_h=300, ckpt=False, reorg=False, restart=False, mut='stall_bfi_sync', live=True,
        props=['AllEnabledEventuallySynced', 'PrunableFilesEventuallyPruned'],
    ),
    'stall_vs_dispatch': cfg(
        prune=True, base_h=300, ckpt=False, reorg=True, restart=False, mut='stall_vs_dispatch', live=True,
        invs=['PruneRespectsAllIndexLocks', 'PruneRespectsKeepDepth', 'PruneCompatibleOnlyInPruneMode', 'IndexReadsNeverPruned'],
        props=['IndexesCatchUpToTip'],
    ),
    'max_prune_lock': cfg(prune=True, base_h=300, ckpt=False, reorg=False, restart=False, mut='max_prune_lock'),
    'no_lock_buffer': cfg(prune=True, base_h=300, ckpt=True, reorg=False, restart=False, mut='no_lock_buffer'),
    'no_keep_depth': cfg(prune=True, base_h=300, ckpt=False, reorg=False, restart=False, mut='no_keep_depth'),
    'txi_in_prune': cfg(prune=True, base_h=300, ckpt=False, reorg=False, restart=False, mut='allow_txindex_in_prune'),
    'no_rewind_reorg': cfg(prune=False, base_h=100, ckpt=False, reorg=True, restart=False, mut='no_rewind_on_reorg'),
    'no_flush_guard': cfg(prune=True, base_h=300, ckpt=False, reorg=True, restart=False, mut='no_flush_guard'),
    'reach_prune_both': cfg(prune=True, base_h=300, ckpt=False, reorg=False, restart=False, invs=['WNoBothFilesPruned']),
    'reach_buf_protect': cfg(prune=True, base_h=300, ckpt=True, reorg=False, restart=False, invs=['WNoBufferProtectedFile1']),
    'reach_reorg_all': cfg(prune=False, base_h=100, ckpt=False, reorg=True, restart=False, invs=['WNoReorgAllFourSynced']),
    'reach_restart_rec': cfg(prune=True, base_h=300, ckpt=False, reorg=True, restart=True, invs=['WNoRestartRecovery']),
    'prune_locks_core': cfg(prune=True, base_h=300, ckpt=False, reorg=False, restart=True, link=True),
    'prune_buffer_core': cfg(prune=True, base_h=300, ckpt=True, reorg=False, restart=True, link=True),
    'prune_reorg_core': cfg(prune=True, base_h=300, ckpt=False, reorg=True, restart=False, link=True, spec='LinkReorgSpec'),
    'all_indexes_core': cfg(prune=False, base_h=100, ckpt=False, reorg=True, restart=False, link=True, spec='LinkReorgSpec'),
    'max_lock_core': cfg(prune=True, base_h=300, ckpt=False, reorg=False, restart=False, mut='max_prune_lock', link=True),
    'no_lock_buf_core': cfg(prune=True, base_h=300, ckpt=True, reorg=False, restart=False, mut='no_lock_buffer', link=True),
    'no_keep_dep_core': cfg(prune=True, base_h=300, ckpt=False, reorg=False, restart=False, mut='no_keep_depth', link=True),
    'txi_in_prune_core': cfg(prune=True, base_h=300, ckpt=False, reorg=False, restart=False, mut='allow_txindex_in_prune', link=True),
    'no_rewind_core': cfg(prune=False, base_h=100, ckpt=False, reorg=True, restart=False, mut='no_rewind_on_reorg', link=True, spec='LinkReorgSpec'),
    'no_flush_grd_core': cfg(prune=True, base_h=300, ckpt=False, reorg=False, restart=False, mut='no_flush_guard', link=True),
    'committed_lock_core': cfg(prune=True, base_h=300, ckpt=False, reorg=False, restart=True, mut='fix_committed_prune_lock', link=True),
}

FIX = {n: c['fix'] for n, c in CFGS.items() if c['fix']}
cfgmeta.run(D, CFGS, type_inv=None, kind={
    'reach_prune_both': 'reach',
    'reach_buf_protect': 'reach',
    'reach_reorg_all': 'reach',
    'reach_restart_rec': 'reach',
    'committed_lock_core': 'fix_cal',
}, fix=FIX, mut=dict.fromkeys(FIX, ''))
