import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'SeqHashBijection',
    'ActiveTxsFoundInActive',
    'GenesisNeverIndexed',
    'PrefixCollisionSound',
    'IdempotentReappend',
    'LegacyUpgradePreservesLookup',
    'StaleInactiveBlockSafe',
    'CommittedWithinFlushedHeight',
    'UnsyncedMatchesDbBest',
]

PAR_5 = '(0 :> 0 @@ 1 :> 0 @@ 2 :> 1 @@ 3 :> 1 @@ 4 :> 3)'
W_5 = '(0 :> 1 @@ 1 :> 1 @@ 2 :> 1 @@ 3 :> 1 @@ 4 :> 1)'
TXS_5 = '(0 :> {0} @@ 1 :> {1, 5} @@ 2 :> {2, 6} @@ 3 :> {3, 6} @@ 4 :> {4, 7})'
TXP_5 = '[t \\in 0..7 |-> t]'
TXP_5_COLL = '[t \\in 0..7 |-> IF t = 2 THEN 1 ELSE t]'

PAR_6 = '(0 :> 0 @@ 1 :> 0 @@ 2 :> 0 @@ 3 :> 2 @@ 4 :> 1 @@ 5 :> 4)'
W_6 = '(0 :> 1 @@ 1 :> 1 @@ 2 :> 1 @@ 3 :> 1 @@ 4 :> 1 @@ 5 :> 1)'
TXS_6 = '(0 :> {0} @@ 1 :> {1, 6} @@ 2 :> {2, 6} @@ 3 :> {3} @@ 4 :> {4} @@ 5 :> {5, 7})'
TXP_6 = '[t \\in 0..7 |-> t]'

PAR_7 = '(0 :> 0 @@ 1 :> 0 @@ 2 :> 1 @@ 3 :> 1 @@ 4 :> 3 @@ 5 :> 2 @@ 6 :> 5)'
W_7 = '(0 :> 1 @@ 1 :> 1 @@ 2 :> 1 @@ 3 :> 1 @@ 4 :> 1 @@ 5 :> 1 @@ 6 :> 1)'
TXS_7 = '(0 :> {0} @@ 1 :> {1} @@ 2 :> {2, 7} @@ 3 :> {3, 7} @@ 4 :> {4} @@ 5 :> {5} @@ 6 :> {6})'
TXP_7 = '[t \\in 0..7 |-> t]'


def cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5, legacy_tip=-1, max_restarts=1, mut='none', invs=SAFE, mod='TxIndex', props=(), spec='Spec'):
    defs = dict(
        N=n,
        Par=par,
        W=w,
        BlockTxs=txs,
        TxPrefix=txp,
        LegacyTip=legacy_tip,
        MaxRestarts=max_restarts,
        Mut='"%s"' % mut,
    )
    return dict(mod=mod, spec=spec, defs=defs, invs=list(invs), props=list(props))


CFGS = {
    'fork_n5': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5, max_restarts=1),
    'fork_n7': cfg(n=7, par=PAR_7, w=W_7, txs=TXS_7, txp=TXP_7, max_restarts=1),
    'legacy_upgrade': cfg(n=6, par=PAR_6, w=W_6, txs=TXS_6, txp=TXP_6, legacy_tip=1, max_restarts=1),
    'prefix_collision': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5_COLL, max_restarts=0),
    'refines_reference': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5, max_restarts=1,
                             invs=['RefTypeOK', 'RefSyncedCoversNonGenesis', 'RefGenesisExcluded', 'RefCommittedHeightBounded', 'RefHelpers'],
                             mod='TxIndexRef', props=['RefSpec']),
    'legacy_precedence_fixed': cfg(n=6, par=PAR_6, w=W_6, txs=TXS_6, txp=TXP_6, legacy_tip=1, max_restarts=1,
                                   mut='fix_active_legacy_precedence', invs=SAFE),
    'unsorted_candidates': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5, max_restarts=0, mut='no_active_sort'),
    'non_idempotent_write': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5, max_restarts=1, mut='no_idempotency_guard'),
    'indexes_genesis': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5, max_restarts=0, mut='index_genesis'),
    'unverified_txid': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5_COLL, max_restarts=0, mut='no_txid_verify'),
    'no_legacy_fallback': cfg(n=6, par=PAR_6, w=W_6, txs=TXS_6, txp=TXP_6, legacy_tip=1, max_restarts=0, mut='no_legacy_fallback'),
    'legacy_locator_first': cfg(n=6, par=PAR_6, w=W_6, txs=TXS_6, txp=TXP_6, legacy_tip=1, max_restarts=1, mut='read_legacy_best_first'),
    'unflushed_commit': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5, max_restarts=0, mut='commit_without_flush'),
    'duplicate_tx_reorg': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5, max_restarts=0, invs=['WNoDuplicateTxReorg']),
    'collision_resolved': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5_COLL, max_restarts=0, invs=['WNoPrefixCollisionResolved']),
    'legacy_fallback_hit': cfg(n=6, par=PAR_6, w=W_6, txs=TXS_6, txp=TXP_6, legacy_tip=1, max_restarts=0, invs=['WNoLegacyFallback']),
    'stale_v2_over_legacy': cfg(n=6, par=PAR_6, w=W_6, txs=TXS_6, txp=TXP_6, legacy_tip=1, max_restarts=1, invs=['WNoStaleV2BeatsActiveLegacy']),
    'fork_n5_core': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5, max_restarts=1, invs=[]),
    'legacy_upgrade_core': cfg(n=6, par=PAR_6, w=W_6, txs=TXS_6, txp=TXP_6, legacy_tip=1, max_restarts=1, invs=[]),
    'unsorted_candidates_core': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5, max_restarts=0, mut='no_active_sort', invs=[]),
    'non_idempotent_core': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5, max_restarts=1, mut='no_idempotency_guard', invs=[]),
    'indexes_genesis_core': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5, max_restarts=0, mut='index_genesis', invs=[]),
    'no_legacy_fb_core': cfg(n=6, par=PAR_6, w=W_6, txs=TXS_6, txp=TXP_6, legacy_tip=1, max_restarts=0, mut='no_legacy_fallback', invs=[]),
    'legacy_locator_core': cfg(n=6, par=PAR_6, w=W_6, txs=TXS_6, txp=TXP_6, legacy_tip=1, max_restarts=1, mut='read_legacy_best_first', invs=[]),
    'unflushed_commit_core': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5, max_restarts=0, mut='commit_without_flush', invs=[]),
    'legacy_prec_fixed_core': cfg(n=6, par=PAR_6, w=W_6, txs=TXS_6, txp=TXP_6, legacy_tip=1, max_restarts=1, mut='fix_active_legacy_precedence', invs=[]),
    'live_sync_n5': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5, max_restarts=1, spec='LiveSpec',
                        props=['StartupCompletes', 'IndexEventuallySynced', 'UnsyncedCatchesUp', 'PostLegacyIndexedV2']),
    'live_legacy_upgrade': cfg(n=6, par=PAR_6, w=W_6, txs=TXS_6, txp=TXP_6, legacy_tip=1, max_restarts=1, invs=[], spec='LiveSpec',
                               props=['StartupCompletes', 'IndexEventuallySynced', 'UnsyncedCatchesUp', 'PostLegacyIndexedV2']),
    'stall_sync_live': cfg(n=5, par=PAR_5, w=W_5, txs=TXS_5, txp=TXP_5, max_restarts=0, mut='stall_sync', spec='LiveSpec',
                           props=['IndexEventuallySynced', 'UnsyncedCatchesUp']),
    'stall_legacy_live': cfg(n=6, par=PAR_6, w=W_6, txs=TXS_6, txp=TXP_6, legacy_tip=1, max_restarts=1, mut='stall_legacy_sync', spec='LiveSpec',
                             props=['IndexEventuallySynced', 'PostLegacyIndexedV2']),
}

MAX = {
    'fork_n7': 'MaxBlockSeq,MaxHashedEntries',
}

if sys.argv[1:2] == ['--max']:
    print(MAX[sys.argv[2]])
    sys.exit(0)
LINK = cfgmeta.link_rows(D)


def emit(name, c):
    is_link = name in LINK
    extra = ()
    if is_link:
        n = c['defs']['N']
        acts = ['InitIndex', 'SyncIndex', 'FlushChainState', 'RestartIndex']
        defs = ['ConnectBlock_%d == TRUE /\\ ConnectBlock(%d)' % (b, b) for b in range(1, n)]
        acts.extend('ConnectBlock_%d' % b for b in range(1, n))
        defs.extend('DropInactiveBlockData_%d == TRUE /\\ DropInactiveBlockData(%d)' % (b, b) for b in range(1, n))
        acts.extend('DropInactiveBlockData_%d' % b for b in range(1, n))
        extra = cfgmeta.link_tla(acts, defs)
    cfgmeta.emit_mc(D, name, c['mod'], c['defs'], 'LinkSpec' if is_link else c['spec'], c['invs'], c.get('props', ()), extra, tlc=True)


FIX = {n: c['defs']['Mut'].strip('"') for n, c in CFGS.items() if n not in LINK and c['defs']['Mut'].startswith('"fix_')}
cfgmeta.run(D, CFGS, emit, kind={'legacy_prec_fixed_core': 'fix_cal'}, fix=FIX, mut={n: '' for n in FIX})
