import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'ActiveChainIndexedWhenSynced',
    'ReorgedBlocksRemainLookupable',
    'CommittedWithinFlushedHeight',
    'DbPosBoundedByNextPos',
    'PruneLockMatchesBestBlock',
    'LastHeaderMatchesBestBlock',
    'UnsyncedMatchesDbBest',
    'CheckpointsCacheValid',
    'DbPosProtectsHashIdx',
]

PAR_5 = '(0 :> 0 @@ 1 :> 0 @@ 2 :> 1 @@ 3 :> 1 @@ 4 :> 3)'
W_5 = '(0 :> 1 @@ 1 :> 1 @@ 2 :> 1 @@ 3 :> 1 @@ 4 :> 1)'

PAR_7 = '(0 :> 0 @@ 1 :> 0 @@ 2 :> 1 @@ 3 :> 1 @@ 4 :> 3 @@ 5 :> 2 @@ 6 :> 5)'
W_7 = '(0 :> 1 @@ 1 :> 1 @@ 2 :> 1 @@ 3 :> 1 @@ 4 :> 1 @@ 5 :> 1 @@ 6 :> 1)'


def cfg(n=5, par=PAR_5, w=W_5, max_restarts=1, mut='none', invs=SAFE, mod='BlockFilterIndex', props=(), spec='Spec'):
    defs = dict(
        N=n,
        Par=par,
        W=w,
        MaxRestarts=max_restarts,
        Mut='"%s"' % mut,
    )
    return dict(mod=mod, spec=spec, defs=defs, invs=list(invs), props=list(props))


CFGS = {
    'fork_n5': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1),
    'two_restarts': cfg(n=5, par=PAR_5, w=W_5, max_restarts=2),
    'fork_n7': cfg(n=7, par=PAR_7, w=W_7, max_restarts=1),
    'restart_lookup': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1, mut='fix_custom_init_lookup_one',
                         invs=SAFE + ['RestartNeverCorrupts']),
    'always_synced': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='init_always_synced'),
    'unrewound_index': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='no_rewind_hash_idx'),
    'unflushed_commit': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='commit_without_flush_check'),
    'unpersisted_rewind': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='rewind_no_persist_pos'),
    'stale_lock': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='prune_lock_stale'),
    'presync_connected': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='block_connected_before_sync'),
    'no_fallback': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='lookup_no_hash_fallback'),
    'restart_after_reorg': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1, invs=['RestartNeverCorrupts']),
    'uncommitted_lost_resync': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1, invs=['WrittenFiltersRemainLookupable']),
    'reorg_hash_index': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, invs=['WNoReorgHashIdx']),
    'checkpoint_cached': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, invs=['WNoCheckpointCached']),
    'restart_resync': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1, invs=['WNoRestartResync']),
    'second_crash': cfg(n=5, par=PAR_5, w=W_5, max_restarts=2, invs=['WNoSecondCrash']),
    'return_reorg': cfg(n=7, par=PAR_7, w=W_7, max_restarts=0, invs=['WNoReturnReorg']),
    'fork_n5_core': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1, invs=[]),
    'fork_no_restart': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, invs=[]),
    'always_synced_core': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='init_always_synced', invs=[]),
    'unrewound_index_core': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='no_rewind_hash_idx', invs=[]),
    'unflushed_commit_core': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='commit_without_flush_check', invs=[]),
    'unpersisted_rewind_core': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='rewind_no_persist_pos', invs=[]),
    'stale_lock_core': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='prune_lock_stale', invs=[]),
    'presync_connected_core': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='block_connected_before_sync', invs=[]),
    'no_fallback_core': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='lookup_no_hash_fallback', invs=[]),
    'restart_lookup_core': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1, mut='fix_custom_init_lookup_one', invs=[]),
    'refines_reference': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1,
                                     invs=['RefTypeOK', 'RefSyncedCoversChain', 'RefCommittedHeightBounded', 'RefHelpers'],
                                     mod='BlockFilterIndexRef', props=['RefSpec']),
    'live_sync_n5': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, spec='LiveSpec',
                        props=['StartupCompletes', 'IndexEventuallySynced', 'UnsyncedCatchesUp']),
    'live_restart_n5': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1, spec='LiveSpec',
                           props=['StartupCompletes', 'IndexSyncsOrFails', 'UnsyncedCatchesUp']),
    'stall_init_live': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='stall_init', spec='LiveSpec',
                           props=['StartupCompletes', 'IndexEventuallySynced']),
    'stall_sync_live': cfg(n=5, par=PAR_5, w=W_5, max_restarts=0, mut='stall_sync', spec='LiveSpec',
                           props=['IndexEventuallySynced', 'UnsyncedCatchesUp']),
    'stall_resync_live': cfg(n=5, par=PAR_5, w=W_5, max_restarts=1, mut='stall_resync', spec='LiveSpec',
                             props=['IndexSyncsOrFails', 'UnsyncedCatchesUp']),
}

MAX = {
    'fork_n7': 'MaxHashIdxEntries,MaxFlatFilters,MaxFlatFilePos',
}

if sys.argv[1:2] == ['--max']:
    print(MAX[sys.argv[2]])
    sys.exit(0)
LINK = cfgmeta.link_rows(D)


def emit(name, c):
    is_link = name in LINK
    extra = ()
    if is_link:
        acts = ['InitIndex', 'SyncIndex', 'FlushChainState', 'LookupHeaderCheckpoint', 'RestartIndex']
        defs = ['ConnectBlock_%d == TRUE /\\ ConnectBlock(%d)' % (b, b) for b in range(1, c['defs']['N'])]
        acts.extend('ConnectBlock_%d' % b for b in range(1, c['defs']['N']))
        extra = cfgmeta.link_tla(acts, defs)
    cfgmeta.emit_mc(D, name, c['mod'], c['defs'], 'LinkSpec' if is_link else c['spec'], c['invs'], c.get('props', ()), extra, tlc=True)


FIX = {n: c['defs']['Mut'].strip('"') for n, c in CFGS.items() if n not in LINK and c['defs']['Mut'].startswith('"fix_')}
cfgmeta.run(D, CFGS, emit, kind={'restart_lookup_core': 'fix_cal'}, fix=FIX, mut={n: '' for n in FIX})
