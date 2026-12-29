import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = ['IndexedMatchesBest', 'DbIndexedMatchesDbBest', 'CommitGuard', 'DbNotWithoutFlush', 'SyncedHasBest']
VS_SAFE = SAFE + ['VsSerialExec', 'VsQueueBounded', 'IndexedOnlyValidated', 'DbOnlyValidated', 'BarrierSynced']
EMPTY_SAFE = ['IndexedMatchesBest', 'DbIndexedMatchesDbBest', 'CommitGuard', 'DbNotWithoutFlush', 'VsSerialExec', 'VsQueueBounded', 'IndexedOnlyValidated', 'DbOnlyValidated', 'BarrierSynced']


def tup(xs):
    return '<<' + ', '.join(str(x) for x in xs) + '>>'


def cfg(parent, init_tip=2, init_flushed=-1, mut='none', mode='all', invs=SAFE, live=False, props=()):
    defs = dict(
        MaxB=len(parent),
        Parent=tup(parent),
        InitTip=init_tip,
        InitFlushed=init_flushed,
        Mut='"%s"' % mut,
        Mode='"%s"' % mode,
    )
    return dict(defs=defs, invs=invs, live=live, props=list(props))


CFGS = {
    'linear_chain_sync': cfg([0, 1, 2], init_tip=1, init_flushed=-1, mode='linear'),
    'fork_reorg_sync': cfg([0, 1, 1, 3], init_tip=2, init_flushed=-1),
    'restart_after_flush': cfg([0, 1, 1, 3], init_tip=2, init_flushed=1),
    'async_validation_signals': cfg([0, 1, 1, 3], init_tip=1, init_flushed=-1, mode='vs_async', invs=VS_SAFE),
    'flush_before_connected': cfg([0, 1, 1, 3], init_tip=1, init_flushed=-1, mode='vs_flush_before_bc', invs=VS_SAFE),
    'sync_barrier_async': cfg([0, 1, 1, 3], init_tip=1, init_flushed=1, mode='vs_barrier', invs=VS_SAFE),
    'commit_without_guard': cfg([0, 1, 2], init_tip=1, init_flushed=-1, mut='no_flush_guard'),
    'reorg_without_rewind': cfg([0, 1, 1, 3], init_tip=2, init_flushed=-1, mut='no_rewind'),
    'unvalidated_role_signal': cfg([0, 1, 2], init_tip=1, init_flushed=-1, mut='no_role_validated_guard', mode='vs_async', invs=VS_SAFE),
    'sync_skips_barrier': cfg([0, 1, 2], init_tip=1, init_flushed=1, mut='skip_barrier', mode='vs_barrier', invs=VS_SAFE),
    'becomes_synced': cfg([0, 1, 2], init_tip=1, init_flushed=-1, invs=['WNoSynced']),
    'follows_reorg': cfg([0, 1, 1, 3], init_tip=2, init_flushed=-1, invs=['WNoReorg']),
    'commits_best_block': cfg([0, 1, 2], init_tip=1, init_flushed=-1, invs=['WNoCommit']),
    'restarts_from_disk': cfg([0, 1, 2], init_tip=1, init_flushed=1, invs=['WNoRestart']),
    'flush_overtakes_block': cfg([0, 1, 2], init_tip=1, init_flushed=-1, mode='vs_flush_before_bc', invs=['WNoFlushBeforeBc']),
    'linear_sync_core': cfg([0, 1, 2], init_tip=1, init_flushed=-1, mode='linear', invs=[]),
    'fork_reorg_core': cfg([0, 1, 1, 3], init_tip=2, init_flushed=-1, invs=[]),
    'after_flush_core': cfg([0, 1, 1], init_tip=1, init_flushed=1, invs=[]),
    'rewinds_stale_flush': cfg([0, 1, 1], init_tip=2, init_flushed=2, invs=[]),
    'without_guard_core': cfg([0, 1, 2], init_tip=1, init_flushed=-1, mut='no_flush_guard', invs=[]),
    'without_rewind_core': cfg([0, 1, 1, 3], init_tip=2, init_flushed=-1, mut='no_rewind', invs=[]),
    'ignores_sync_gate': cfg([0, 1, 2], init_tip=1, init_flushed=1, mut='no_sync_gate', invs=[]),
    'not_extending_best': cfg([0, 1, 1, 3], init_tip=2, init_flushed=-1, mut='no_ancestor_check', invs=[]),
    'synced_not_set': cfg([0, 1, 2], init_tip=1, init_flushed=1, mut='wrong_init_synced', invs=[]),
    'stale_backlog_barrier': cfg([0, 1, 1, 3], init_tip=1, init_flushed=-1, mode='vs_backlog', invs=VS_SAFE + ['BarrierPreventsStaleRewind']),
    'stale_backlog_witness': cfg([0, 1, 1, 3], init_tip=1, init_flushed=-1, mode='vs_backlog', invs=['WNoStaleBacklogRewind']),
    'backlog_barrier_fixed': cfg([0, 1, 1, 3], init_tip=1, init_flushed=-1, mut='fix_barrier_drains_on_handoff', mode='vs_backlog', invs=VS_SAFE + ['BarrierPreventsStaleRewind', 'BarrierDrainsQueue']),
    'unread_at_same_tip': cfg([0, 1, 1, 3], init_tip=1, init_flushed=1, mode='vs_barrier', invs=['WNoUnreadAtSameTip']),
    'unread_barrier_backlog': cfg([0, 1, 1, 3], init_tip=1, init_flushed=-1, mode='vs_backlog', invs=['WNoUnreadBacklogAtBarrier']),
    'empty_chain_barrier': cfg([0, 1], init_tip=-1, init_flushed=-1, mode='vs_empty', invs=EMPTY_SAFE + ['BarrierNullSafe']),
    'empty_barrier_witness': cfg([0, 1], init_tip=-1, init_flushed=-1, mode='vs_empty', invs=['WNoEmptyChainBarrier']),
    'empty_barrier_fixed': cfg([0, 1], init_tip=-1, init_flushed=-1, mut='fix_barrier_null_check', mode='vs_empty', invs=EMPTY_SAFE + ['BarrierNullSafe']),
    'mid_sync_interrupt': cfg([0, 1, 2], init_tip=3, init_flushed=1, mode='vs_interrupt', invs=SAFE + ['InterruptedNotSynced']),
    'snapshot_restart': cfg([0, 1, 1], init_tip=1, init_flushed=1, mode='vs_restart', invs=VS_SAFE + ['ActiveIndexRegistered']),
    'missing_locator_init': cfg([0, 1], init_tip=1, init_flushed=-1, mode='vs_locator', invs=['IndexedMatchesBest', 'CommitGuard', 'DbNotWithoutFlush', 'MissingLocatorNotSynced', 'FatalErrPreservesBest']),
    'prune_lock_ordering': cfg([0, 1, 1], init_tip=1, init_flushed=1, mode='vs_prune', invs=VS_SAFE + ['PruneLockMatchesBest', 'PruneLockVisibleAtBarrier']),
    'stale_backlog_core': cfg([0, 1, 1], init_tip=1, init_flushed=-1, mode='vs_backlog', invs=[]),
    'interrupt_sync_core': cfg([0, 1, 2], init_tip=3, init_flushed=1, mode='vs_interrupt', invs=[]),
    'snapshot_restart_core': cfg([0, 1, 1], init_tip=1, init_flushed=1, mode='vs_restart', invs=[]),
    'barrier_drain_core': cfg([0, 1, 1], init_tip=1, init_flushed=-1, mut='fix_barrier_drains_on_handoff', mode='vs_backlog', invs=[]),
    'empty_barrier_core': cfg([0, 1], init_tip=-1, init_flushed=-1, mut='fix_barrier_null_check', mode='vs_empty', invs=[]),
    'prune_options_core': cfg([0, 1, 1, 3], init_tip=2, init_flushed=1, mode='vs_prune', invs=[]),
    'missing_locator_core': cfg([0, 1], init_tip=1, init_flushed=-1, mode='vs_locator', invs=[]),
    'dup_genesis_rewind': cfg([0, 1], init_tip=0, init_flushed=-1, mode='vs_dup_genesis', invs=VS_SAFE + ['NoGenesisRewindNull']),
    'dup_genesis_witness': cfg([0, 1], init_tip=0, init_flushed=-1, mode='vs_dup_genesis', invs=['WNoDupGenesisRewind']),
    'dup_genesis_fixed': cfg([0, 1], init_tip=0, init_flushed=-1, mut='fix_skip_genesis_rewind', mode='vs_dup_genesis', invs=VS_SAFE + ['NoGenesisRewindNull']),
    'dup_genesis_core': cfg([0, 1], init_tip=0, init_flushed=-1, mut='fix_skip_genesis_rewind', mode='vs_dup_genesis', invs=[]),
    'async_live_sync': cfg([0, 1, 2], init_tip=1, init_flushed=-1, mode='vs_barrier', invs=VS_SAFE, live=True,
                           props=['IndexEventuallySynced', 'IndexCatchesUpToTip', 'FlushedEventCommits']),
    'sync_handoff_stuck': cfg([0, 1, 2], init_tip=1, init_flushed=-1, mut='no_synced_handoff', mode='vs_barrier', invs=VS_SAFE, live=True,
                              props=['IndexEventuallySynced', 'IndexCatchesUpToTip']),
    'flush_commit_skipped': cfg([0, 1, 2], init_tip=1, init_flushed=-1, mut='no_flush_commit', mode='vs_barrier', invs=VS_SAFE, live=True,
                                props=['FlushedEventCommits']),
}

LINK = cfgmeta.link_rows(D)


def emit(name, c):
    is_link = name in LINK
    extra = ()
    if is_link:
        acts = ['SyncToTip', 'FlushChainstate', 'ChainStateFlushed', 'CrashRestart']
        tla = []
        for b in range(c['defs']['MaxB'] + 1):
            tla.extend(['BlockConnected_%d == TRUE /\\ BlockConnected(%d)' % (b, b), 'SetActiveTip_%d == TRUE /\\ SetActiveTip(%d)' % (b, b)])
            acts += ['BlockConnected_%d' % b, 'SetActiveTip_%d' % b]
        acts += ['(\\E b \\in Blocks, f \\in BOOLEAN : VsConnectValidated(b, f))', 'VsFlushOnly',
                 '(\\E b \\in Blocks, f \\in BOOLEAN : VsConnectUnvalidated(b, f))', 'VsDispatchStart',
                 'VsDispatchFinish', 'BlockUntilSynced', '(\\E b \\in Blocks : InterruptSync(b))', 'StopIndex',
                 'InitIndex', 'VsLimitQueue', 'VsStopSignals', 'InitMissingLocator', 'InitEmptyForLocator']
        extra = cfgmeta.link_tla(acts, tla)
    cfgmeta.emit_mc(D, name, 'BaseIndex', c['defs'], 'LinkSpec' if is_link else ('LiveSpec' if c['live'] else 'Spec'), c['invs'], c['props'], extra)


FIX = {n: c['defs']['Mut'].strip('"') for n, c in CFGS.items() if n not in LINK and c['defs']['Mut'].startswith('"fix_')}
cfgmeta.run(D, CFGS, emit, kind={'barrier_drain_core': 'fix_cal', 'empty_barrier_core': 'fix_cal', 'dup_genesis_core': 'fix_cal'},
            fix=FIX, mut={n: '' for n in FIX})
