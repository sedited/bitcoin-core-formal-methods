import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'NoPreSnapFilePrunedWhileUnval',
    'TipFileNeverPruned',
    'BlockfileTypeIsolation',
    'PruneRespectsMinBlocks',
    'SnapHeightMatchesChainstates',
    'LockRewoundOnReorg',
    'PruneLockProtected111',
    'NoUndoCursorCrash',
    'BgValidationTipDataPreserved',
    'ActiveTipDataPreserved',
    'PruneLockProtectsAllFiles',
    'PostCleanupCursorCoversLiveFiles',
    'PrunedFileRangeZeroed',
    'ComponentInvs',
]

def cfg(allow_presnap=False, max_restarts=1, mut='none', fix=None, invs=SAFE, live=False, props=()):
    defs = dict(
        AllowPreSnapBlk='TRUE' if allow_presnap else 'FALSE',
        MaxRestarts=max_restarts,
        Mut='"%s"' % (fix or mut),
    )
    return dict(defs=defs, invs=invs, fix=fix, live=live, props=list(props))

CFGS = {
    'snapshot_sync_pruning': cfg(allow_presnap=False, max_restarts=2),
    'skips_pruned_cursor': cfg(allow_presnap=False, max_restarts=2, fix='restart_skips_pruned_cursor', invs=SAFE + ['NoPrunedCursorHijack']),
    'cleanup_clears_cursor': cfg(allow_presnap=False, max_restarts=2, fix='cleanup_clears_assumed_cursor', invs=SAFE + ['NoCleanupStaleAssumedCursor']),
    'presnap_undo_crash': cfg(allow_presnap=True, max_restarts=0, invs=SAFE),
    'reuses_pruned_cursor': cfg(allow_presnap=False, max_restarts=1, invs=['NoPrunedCursorHijack']),
    'cleanup_keeps_cursor': cfg(allow_presnap=False, max_restarts=1, invs=['NoCleanupStaleAssumedCursor']),
    'lock_below_floor': cfg(allow_presnap=False, max_restarts=0, invs=['PruneLockFloorSafe']),
    'prune_below_unvalidated': cfg(allow_presnap=False, max_restarts=0, mut='prune_before_snap_unval', invs=SAFE),
    'ignores_lock_buffer': cfg(allow_presnap=False, max_restarts=0, mut='ignore_lock_buffer', invs=SAFE),
    'ignores_min_blocks': cfg(allow_presnap=False, max_restarts=0, mut='ignore_min_blocks_to_keep', invs=[i for i in SAFE if i not in ('TipFileNeverPruned', 'ActiveTipDataPreserved')]),
    'disconnect_keeps_lock': cfg(allow_presnap=False, max_restarts=0, mut='disconnect_no_rewind', invs=SAFE),
    'assumed_file_pruned': cfg(allow_presnap=False, max_restarts=0, invs=['WPrunedAssumedWhileUnval']),
    'pruned_cursor_reused': cfg(allow_presnap=False, max_restarts=1, invs=['WPrunedCursorHijackReuse']),
    'validated_prunes_normal': cfg(allow_presnap=False, max_restarts=0, invs=['WValidatedPrunesNormal']),
    'lock_rewound_reorg': cfg(allow_presnap=False, max_restarts=0, invs=['WLockReorgRewind']),
    'lock_selective_prune': cfg(allow_presnap=False, max_restarts=0, invs=['WLockSelectivePrune']),
    'cleanup_after_restart': cfg(allow_presnap=False, max_restarts=1, invs=['WCleanupRestart']),
    'snapshot_prune_restart': cfg(allow_presnap=False, max_restarts=1, invs=[]),
    'below_unvalidated_core': cfg(allow_presnap=False, max_restarts=0, mut='prune_before_snap_unval', invs=[]),
    'lock_buffer_core': cfg(allow_presnap=False, max_restarts=0, mut='ignore_lock_buffer', invs=[]),
    'min_blocks_core': cfg(allow_presnap=False, max_restarts=0, mut='ignore_min_blocks_to_keep', invs=[]),
    'keeps_lock_core': cfg(allow_presnap=False, max_restarts=0, mut='disconnect_no_rewind', invs=[]),
    'blockfile_split_snapshot': cfg(allow_presnap=False, max_restarts=0, mut='ibd110_normal_file', invs=[]),
    'skips_cursor_core': cfg(allow_presnap=False, max_restarts=1, mut='restart_skips_pruned_cursor', invs=[]),
    'clears_cursor_core': cfg(allow_presnap=False, max_restarts=1, mut='cleanup_clears_assumed_cursor', invs=[]),
    'unpruned_restart_ok': cfg(allow_presnap=False, max_restarts=1, mut='allow_unpruned_restart', invs=[]),
    'bg_tip_preserved': cfg(allow_presnap=False, max_restarts=2, invs=['BgValidationTipDataPreserved', 'ActiveTipDataPreserved']),
    'lock_protects_all': cfg(allow_presnap=False, max_restarts=2, invs=['PruneLockProtectsAllFiles', 'PrunedFileRangeZeroed']),
    'cleanup_cursor_covers': cfg(allow_presnap=False, max_restarts=2, invs=['PostCleanupCursorCoversLiveFiles', 'PrunedFileRangeZeroed']),
    'bg_tip_prune_unval': cfg(allow_presnap=False, max_restarts=1, mut='prune_before_snap_unval', invs=['BgValidationTipDataPreserved']),
    'lock_all_no_buf': cfg(allow_presnap=False, max_restarts=1, mut='ignore_lock_buffer', invs=['PruneLockProtectsAllFiles']),
    'tip_data_no_min': cfg(allow_presnap=False, max_restarts=1, mut='ignore_min_blocks_to_keep', invs=['ActiveTipDataPreserved']),
    'snap_val_prune_live': cfg(allow_presnap=False, max_restarts=1, invs=SAFE, live=True,
                               props=['SnapshotEventuallyValidated', 'PreSnapEventuallyPruned', 'SnapshotCleanupOnRestart']),
    'prune_blocked_after_val': cfg(allow_presnap=False, max_restarts=0, mut='prune_stays_blocked_after_val', invs=SAFE,
                                   live=True, props=['PreSnapEventuallyPruned']),
    'snap_validation_stalls': cfg(allow_presnap=False, max_restarts=0, mut='skip_snap_validate', invs=SAFE,
                                  live=True, props=['SnapshotEventuallyValidated']),
}

FIX = {n: c['fix'] for n, c in CFGS.items() if c['fix']}
cfgmeta.run(D, CFGS, mod='AssumeUtxoPrune', kind={'clears_cursor_core': 'fix_cal',
                       'skips_cursor_core': 'fix_cal'},
              fix=FIX, mut=dict.fromkeys(FIX, ''))
