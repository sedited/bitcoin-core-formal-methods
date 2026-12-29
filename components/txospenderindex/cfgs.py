import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'ActiveSpendsFound',
    'ActiveSpenderMatchesChain',
    'UnspentNeverHasSpender',
    'CoinbaseNeverIndexed',
    'HashCollisionSound',
    'CleanReorgNoOrphans',
    'MultiInputAndIntraBlockSound',
    'CommittedWithinFlushedHeight',
    'UnsyncedMatchesDbBest',
]

PAR_5 = '(0 :> 0 @@ 1 :> 0 @@ 2 :> 1 @@ 3 :> 1 @@ 4 :> 3)'
W_5 = '(0 :> 1 @@ 1 :> 1 @@ 2 :> 1 @@ 3 :> 1 @@ 4 :> 1)'

PAR_7 = '(0 :> 0 @@ 1 :> 0 @@ 2 :> 1 @@ 3 :> 1 @@ 4 :> 3 @@ 5 :> 2 @@ 6 :> 5)'
W_7 = '(0 :> 1 @@ 1 :> 1 @@ 2 :> 1 @@ 3 :> 1 @@ 4 :> 1 @@ 5 :> 1 @@ 6 :> 1)'


def cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, collide_hash=False, mut='none', invs=SAFE, mod='TxoSpenderIndex', props=(), spec='Spec'):
    defs = dict(
        N=n,
        Par=par,
        W=w,
        MaxRestarts=max_restarts,
        CollideHash='TRUE' if collide_hash else 'FALSE',
        Mut='"%s"' % mut,
    )
    return dict(mod=mod, spec=spec, defs=defs, invs=list(invs), props=list(props))


CFGS = {
    'fork_n5_norestart': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0),
    'fork_n7_norestart': cfg(n=7, par=PAR_7, w=W_7, max_restarts=0),
    'fork_n5_fixed': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1, mut='fix_active_chain_check'),
    'hash_collision': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, collide_hash=True),
    'restart_stale_spender': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1, invs=['UnspentNeverHasSpender']),
    'unremoved_on_reorg': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='no_custom_remove'),
    'indexes_coinbase': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='index_coinbase_input'),
    'unverified_prevout': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, collide_hash=True, mut='no_prevout_verify'),
    'unflushed_commit': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='commit_without_flush'),
    'reorg_erases_spend': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, invs=['WNoReorgErase']),
    'collision_skipped': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, collide_hash=True, invs=['WNoHashCollisionSkip']),
    'intra_block_spend': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, invs=['WNoIntraBlockSpend']),
    'restart_resync': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1, invs=['WNoRestartResync']),
    'stale_spender_witness': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1, invs=['WNoStaleSpenderLeak']),
    'fork_n5_core': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1, invs=[]),
    'fork_no_restart': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, invs=[]),
    'unremoved_on_reorg_core': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='no_custom_remove', invs=[]),
    'indexes_coinbase_core': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='index_coinbase_input', invs=[]),
    'unflushed_commit_core': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='commit_without_flush', invs=[]),
    'restart_fixed_core': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1, mut='fix_active_chain_check', invs=[]),
    'refines_reference': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1,
                             invs=['RefTypeOK', 'RefSyncedCoversChain', 'RefCommittedHeightBounded', 'RefHelpers'],
                             mod='TxoSpenderIndexRef', props=['RefSpec']),
    'live_sync_n5': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, spec='LiveSpec',
                        props=['StartupCompletes', 'IndexEventuallySynced', 'UnsyncedCatchesUp']),
    'live_sync_fixed': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1, mut='fix_active_chain_check', spec='LiveSpec',
                           props=['StartupCompletes', 'IndexEventuallySynced', 'UnsyncedCatchesUp']),
    'stall_init_live': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='stall_init', spec='LiveSpec',
                           props=['StartupCompletes', 'IndexEventuallySynced']),
    'stall_sync_live': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='stall_sync', spec='LiveSpec',
                           props=['IndexEventuallySynced', 'UnsyncedCatchesUp']),
}

MAX = {
    'fork_n7_norestart': 'MaxSpenderEntries',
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


FIX = {n: c['defs']['Mut'].strip('"') for n, c in CFGS.items() if n not in LINK and c['defs']['Mut'].startswith('"fix_')}
cfgmeta.run(D, CFGS, emit, kind={'restart_fixed_core': 'fix_cal'}, fix=FIX, mut={n: '' for n in FIX})
