import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'AccountingConservation',
    'MuHashMatchesUtxo',
    'StatsMatchGroundTruth',
    'DbMuHashMatchesDbBest',
    'RevertAssertNeverFails',
    'RestartNeverCorrupts',
    'CurrentHashMatchesBest',
    'PruneLockMatchesBest',
    'CommittedWithinFlushedHeight',
    'ReorgedStatsRemainLookupable',
    'ActiveChainIndexedWhenSynced',
    'UnsyncedMatchesDbBest',
]


def tla_fn(vals):
    return '(' + ' @@ '.join('%d :> %s' % (i, v) for i, v in enumerate(vals)) + ')'


def tla_bool_fn(vals):
    return tla_fn(['TRUE' if v else 'FALSE' for v in vals])


def tla_set_fn(sets):
    return tla_fn(['{' + ', '.join(str(x) for x in s) + '}' for s in sets])


PAR_5 = tla_fn([0, 0, 1, 1, 3])
W_5 = tla_fn([1, 1, 1, 1, 1])

PAR_6 = tla_fn([0, 0, 1, 0, 3, 4])
W_6 = tla_fn([1, 1, 1, 1, 1, 1])

PAR_7 = tla_fn([0, 0, 1, 1, 3, 2, 5])
W_7 = tla_fn([1, 1, 1, 1, 1, 1, 1])

COINS_N5_GENESIS = dict(
    base_height=0,
    coins=[
        (1, 45, 51, True, True),
        (1, 3, 52, True, False),
        (1, 50, 53, True, True),
        (1, 48, 51, True, True),
        (1, 40, 51, True, True),
        (1, 10, 52, True, False),
    ],
    created=[[], [0, 1], [2], [3], [4, 5]],
    spent=[[], [], [], [], []],
)

COINS_N5_SPEND = dict(
    base_height=100,
    coins=[
        (98, 4900, 4998, True, True),
        (1, 50, 51, True, True),
        (1, 50, 51, True, True),
        (1, 40, 53, False, True),
        (1, 5, 52, False, False),
        (1, 52, 51, True, True),
        (1, 1, 52, True, False),
        (1, 85, 51, False, True),
        (1, 55, 51, True, True),
        (1, 36, 53, False, True),
        (1, 54, 51, True, True),
        (1, 80, 51, False, True),
        (1, 3, 52, False, False),
        (1, 52, 51, True, True),
    ],
    created=[[0, 1, 2], [3, 4, 5, 6], [7, 8], [9, 10], [11, 12, 13]],
    spent=[[], [1], [2, 3], [3], [2, 9]],
)

COINS_N6_DEEP = dict(
    base_height=0,
    coins=[
        (1, 45, 51, True, True),
        (1, 3, 52, True, False),
        (1, 50, 53, True, True),
        (1, 48, 51, True, True),
        (1, 40, 51, True, True),
        (1, 10, 52, True, False),
        (1, 49, 51, True, True),
    ],
    created=[[], [0, 1], [2], [3], [4, 5], [6]],
    spent=[[], [], [], [], [], []],
)

COINS_N7_SPEND = dict(
    base_height=0,
    coins=[
        (1, 45, 51, True, True),
        (1, 3, 52, True, False),
        (1, 40, 53, False, True),
        (1, 2, 52, False, False),
        (1, 52, 51, True, True),
        (1, 42, 51, False, True),
        (1, 53, 51, True, True),
        (1, 40, 53, False, True),
        (1, 52, 51, True, True),
        (1, 38, 51, False, True),
        (1, 52, 51, True, True),
        (1, 36, 53, False, True),
        (1, 51, 51, True, True),
    ],
    created=[[], [0, 1], [2, 3, 4], [5, 6], [7, 8], [9, 10], [11, 12]],
    spent=[[], [], [0], [0], [5], [2], [9]],
)


def cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, bip30=(), max_restarts=1,
        mut='none', invs=SAFE, mod='CoinStatsIndex', props=(), spec='Spec'):
    coins = scene['coins']
    defs = dict(
        N=n,
        Par=par,
        W=w,
        BaseHeight=scene['base_height'],
        Subsidy=50,
        NumCoins=len(coins),
        CoinCount=tla_fn([c[0] for c in coins]),
        CoinAmt=tla_fn([c[1] for c in coins]),
        CoinBogo=tla_fn([c[2] for c in coins]),
        CoinIsCb=tla_bool_fn([c[3] for c in coins]),
        CoinSpendable=tla_bool_fn([c[4] for c in coins]),
        BlkCreated=tla_set_fn(scene['created']),
        BlkSpent=tla_set_fn(scene['spent']),
        IsBip30=tla_bool_fn([i in bip30 for i in range(n)]),
        MaxRestarts=max_restarts,
        Mut='"%s"' % mut,
    )
    return dict(mod=mod, spec=spec, defs=defs, invs=list(invs), props=list(props))


CFGS = {
    'fork_n5': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_SPEND, max_restarts=1),
    'fork_n7': cfg(n=7, par=PAR_7, w=W_7, scene=COINS_N7_SPEND, max_restarts=0),
    'bip30_unspendable': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, bip30=(2,), max_restarts=1),
    'restart_revert_fail': cfg(n=6, par=PAR_6, w=W_6, scene=COINS_N6_DEEP, max_restarts=1,
                               invs=['RevertAssertNeverFails']),
    'restart_revert_fixed': cfg(n=6, par=PAR_6, w=W_6, scene=COINS_N6_DEEP, max_restarts=1,
                                mut='fix_revert_hash_read'),
    'refines_reference': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=1,
                             invs=['RefTypeOK', 'RefSyncedCoversChain', 'RefCommittedHeightBounded',
                                   'RefConservation', 'RefHelpers'],
                             mod='CoinStatsIndexRef', props=['RefSpec']),
    'muhash_on_append': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=1,
                            mut='commit_muhash_on_append'),
    'init_no_fallback': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=1,
                            mut='init_no_hash_fallback'),
    'unrewound_hash_idx': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=1,
                              mut='no_rewind_hash_idx'),
    'unreverted_muhash': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_SPEND, max_restarts=0,
                             mut='no_revert_muhash'),
    'indexes_unspendable': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0,
                               mut='include_unspendable'),
    'skips_unclaimed': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0,
                           mut='skip_unclaimed_reward'),
    'unflushed_commit': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0,
                            mut='commit_without_flush'),
    'stale_prune_lock': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0,
                            mut='stale_prune_lock'),
    'reorg_hash_index': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0,
                            invs=['WNoReorgHashIdx']),
    'restart_resync': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=1,
                          invs=['WNoRestartResync']),
    'reverts_undo_spend': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_SPEND, max_restarts=0,
                              invs=['WNoUndoSpendRevert']),
    'tracks_unclaimed': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0,
                            invs=['WNoUnclaimedReward']),
    'tracks_unspendable': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0,
                              invs=['WNoUnspendable']),
    'fork_n5_core': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=1, invs=[]),
    'fork_no_restart': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0, invs=[]),
    'spend_reorg_core': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_SPEND, max_restarts=1, invs=[]),
    'deep_reorg_core': cfg(n=6, par=PAR_6, w=W_6, scene=COINS_N6_DEEP, max_restarts=1, invs=[]),
    'deep_reorg_fixed_core': cfg(n=6, par=PAR_6, w=W_6, scene=COINS_N6_DEEP, max_restarts=1,
                                 mut='fix_revert_hash_read', invs=[]),
    'muhash_on_append_core': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0,
                                 mut='commit_muhash_on_append', invs=[]),
    'init_no_fallback_core': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=1,
                                 mut='init_no_hash_fallback', invs=[]),
    'unrewound_hash_idx_core': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0,
                                   mut='no_rewind_hash_idx', invs=[]),
    'unreverted_muhash_core': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0,
                                  mut='no_revert_muhash', invs=[]),
    'indexes_unspendable_core': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0,
                                    mut='include_unspendable', invs=[]),
    'skips_unclaimed_core': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0,
                                mut='skip_unclaimed_reward', invs=[]),
    'unflushed_commit_core': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0,
                                 mut='commit_without_flush', invs=[]),
    'stale_prune_lock_core': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0,
                                 mut='stale_prune_lock', invs=[]),
    'live_sync_n5': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=1, spec='LiveSpec',
                        props=['StartupCompletes', 'IndexEventuallySynced', 'UnsyncedCatchesUp']),
    'live_spend_n5': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_SPEND, max_restarts=1, spec='LiveSpec',
                         props=['StartupCompletes', 'IndexEventuallySynced', 'UnsyncedCatchesUp']),
    'stall_init_live': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0,
                           mut='stall_init', spec='LiveSpec',
                           props=['StartupCompletes', 'IndexEventuallySynced']),
    'stall_sync_live': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=0,
                           mut='stall_sync', spec='LiveSpec',
                           props=['IndexEventuallySynced', 'UnsyncedCatchesUp']),
    'stall_resync_live': cfg(n=5, par=PAR_5, w=W_5, scene=COINS_N5_GENESIS, max_restarts=1,
                             mut='stall_resync', spec='LiveSpec',
                             props=['IndexEventuallySynced', 'UnsyncedCatchesUp']),
}

MAX = {
    'fork_n7': 'MaxHashIdxEntries,MaxUtxoSetSize',
}

if sys.argv[1:2] == ['--max']:
    print(MAX[sys.argv[2]])
    sys.exit(0)
LINK = cfgmeta.link_rows(D)


def emit(name, c):
    is_link = name in LINK
    extra = ()
    if is_link:
        acts = ['InitIndex', 'SyncIndex', 'FlushChainState', 'RestartIndex']
        defs = ['ConnectBlock_%d == TRUE /\\ ConnectBlock(%d)' % (b, b) for b in range(1, c['defs']['N'])]
        acts.extend('ConnectBlock_%d' % b for b in range(1, c['defs']['N']))
        extra = cfgmeta.link_tla(acts, defs)
    cfgmeta.emit_mc(D, name, c['mod'], c['defs'], 'LinkSpec' if is_link else c['spec'], c['invs'], c.get('props', ()), extra, tlc=True)


FIX = {n: c['defs']['Mut'].strip('"') for n, c in CFGS.items()
       if n not in LINK and c['defs']['Mut'].startswith('"fix_')}
cfgmeta.run(D, CFGS, emit, kind={'deep_reorg_fixed_core': 'fix_cal'}, fix=FIX, mut={n: '' for n in FIX})
