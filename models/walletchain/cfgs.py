import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'ComponentInvs',
    'WalletMatchesChainWhenSynced',
    'NoStaleConfirmedBalanceAfterReorg',
    'ConflictedConsistentWhenSynced',
    'ReloadPreservesConfirmedState',
    'MempoolChainConsistent',
]

PAR_4 = '[b \\in 0..3 |-> IF b = 2 THEN 1 ELSE 0]'
W_4 = '[b \\in 0..3 |-> 1]'

PAR_5 = '[b \\in 0..4 |-> CASE b = 2 -> 1 [] b = 4 -> 3 [] OTHER -> 0]'
W_5 = '[b \\in 0..4 |-> 1]'

def cfg(n=5, max_q=3, with_mp=False, with_reload=False, with_flush=False,
        allow_async=True, mut='none', invs=SAFE, props=(), live=False, link=False):
    defs = dict(
        N=str(n),
        Par=PAR_5 if n == 5 else PAR_4,
        W=W_5 if n == 5 else W_4,
        MaxQueue=str(max_q),
        WithMempool='TRUE' if with_mp else 'FALSE',
        WithReload='TRUE' if with_reload else 'FALSE',
        WithFlush='TRUE' if with_flush else 'FALSE',
        AllowAsync='TRUE' if allow_async else 'FALSE',
        Mut='"%s"' % mut,
    )
    return dict(
        mod='WalletChainLink' if link else 'WalletChain',
        spec='LinkSpec' if link else ('LiveSpec' if live else 'Spec'),
        defs=defs,
        invs=list(invs),
        props=list(props),
        type_ok='LinkTypeOK' if link else 'TypeOK',
    )

CFGS = {
    'reorg_async': cfg(
        n=5, max_q=4, with_mp=False, with_reload=True, with_flush=True,
        allow_async=True, props=['ComponentSteps'],
    ),
    'mempool_async': cfg(
        n=4, max_q=4, with_mp=True, with_reload=True, with_flush=False,
        allow_async=True, props=['ComponentSteps'],
    ),
    'full_sync': cfg(
        n=5, max_q=0, with_mp=True, with_reload=True, with_flush=True,
        allow_async=False, props=['ComponentSteps'],
    ),
    'async_live': cfg(
        n=5, max_q=3, with_mp=False, with_reload=True, with_flush=True,
        allow_async=True, live=True,
        props=['QueueEventuallyDrains', 'WalletEventuallyMatchesChain', 'LagEventuallyResolved'],
    ),
    'mempool_live': cfg(
        n=4, max_q=3, with_mp=True, with_reload=False, with_flush=False,
        allow_async=True, live=True,
        props=['QueueEventuallyDrains', 'WalletEventuallyMatchesChain', 'LagEventuallyResolved'],
    ),
    'unmarked_conflict': cfg(
        n=4, max_q=0, with_mp=True, with_reload=False, with_flush=False,
        allow_async=False, mut='no_mark_conflicted',
    ),
    'stale_conflict': cfg(
        n=4, max_q=0, with_mp=True, with_reload=False, with_flush=False,
        allow_async=False, mut='no_unconflict_disc',
    ),
    'reload_no_rescan': cfg(
        n=5, max_q=3, with_mp=False, with_reload=True, with_flush=False,
        allow_async=True, mut='reload_skip_rescan',
    ),
    'crash_stale_best': cfg(
        n=4, max_q=3, with_mp=False, with_reload=True, with_flush=False,
        allow_async=True, mut='crash_no_write_best',
    ),
    'dropped_blk_sig': cfg(
        n=4, max_q=3, with_mp=False, with_reload=False, with_flush=False,
        allow_async=True, mut='drop_block_signal',
    ),
    'dropped_sig_live': cfg(
        n=4, max_q=2, with_mp=False, with_reload=False, with_flush=False,
        allow_async=True, mut='drop_block_signal', invs=[], live=True,
        props=['WalletEventuallyMatchesChain'],
    ),
    'stalled_drain_live': cfg(
        n=4, max_q=2, with_mp=False, with_reload=False, with_flush=False,
        allow_async=True, mut='stall_drain', invs=[], live=True,
        props=['QueueEventuallyDrains'],
    ),
    'witness_async_lag': cfg(
        n=4, max_q=3, with_mp=False, with_reload=False, with_flush=False,
        allow_async=True, invs=['WNoAsyncLag'],
    ),
    'witness_fork_reorg': cfg(
        n=5, max_q=3, with_mp=False, with_reload=False, with_flush=False,
        allow_async=True, invs=['WNoReorgForkSwitch'],
    ),
    'witness_disk_lag': cfg(
        n=5, max_q=0, with_mp=False, with_reload=True, with_flush=False,
        allow_async=False, invs=['WNoEmptyBlockDiskLag'],
    ),
    'witness_reload_sync': cfg(
        n=5, max_q=3, with_mp=False, with_reload=True, with_flush=False,
        allow_async=True, invs=['WNoReloadMidLag'],
    ),
    'witness_dbl_count': cfg(
        n=4, max_q=3, with_mp=True, with_reload=False, with_flush=False,
        allow_async=True, invs=['WNoTransientDoubleCount'],
    ),
    'reorg_async_core': cfg(
        n=5, max_q=0, with_mp=False, with_reload=True, with_flush=True,
        allow_async=True, invs=[], link=True,
    ),
    'mempool_sync_core': cfg(
        n=4, max_q=0, with_mp=True, with_reload=True, with_flush=False,
        allow_async=False, invs=[], link=True,
    ),
    'mempool_async_core': cfg(
        n=4, max_q=1, with_mp=True, with_reload=False, with_flush=False,
        allow_async=True, invs=[], link=True,
    ),
    'no_conflict_core': cfg(
        n=4, max_q=0, with_mp=True, with_reload=False, with_flush=False,
        allow_async=False, mut='no_mark_conflicted', invs=[], link=True,
    ),
    'no_unconf_core': cfg(
        n=4, max_q=0, with_mp=True, with_reload=False, with_flush=False,
        allow_async=False, mut='no_unconflict_disc', invs=[], link=True,
    ),
    'no_refresh_mp_core': cfg(
        n=4, max_q=1, with_mp=True, with_reload=False, with_flush=False,
        allow_async=True, mut='skip_refresh_mp', invs=[], link=True,
    ),
    'no_reload_drn_core': cfg(
        n=4, max_q=0, with_mp=False, with_reload=True, with_flush=False,
        allow_async=True, mut='reload_skip_drain', invs=[], link=True,
    ),
    'no_rescan_core': cfg(
        n=5, max_q=0, with_mp=False, with_reload=True, with_flush=False,
        allow_async=True, mut='reload_skip_rescan', invs=[], link=True,
    ),
    'blk_sync_all_core': cfg(
        n=4, max_q=1, with_mp=True, with_reload=False, with_flush=False,
        allow_async=True, mut='block_sync_always', invs=[], link=True,
    ),
}

cfgmeta.run(D, CFGS)
