import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'UndoImpliesData',
    'PrunedFileBlocksCleared',
    'DataMatchesFiles',
    'PruneFloorAndLockRespected',
    'HavePrunedConsistent',
]

PAR_5 = '[b \\in 0..4 |-> IF b = 0 THEN 0 ELSE b - 1]'
W_5 = '[b \\in 0..4 |-> 1]'

def cfg(keep_depth=288, lock_buf=10, tail_extras='{2, 4}', lock_heights='{12, 14}',
        prune_reqs='{2, 4}', max_reloads=1, mut='none', invs=SAFE,
        mod='BlockStorage', props=()):
    defs = dict(
        N=5,
        Par=PAR_5,
        W=W_5,
        KeepDepth=keep_depth,
        PruneLockBuf=lock_buf,
        TailExtras=tail_extras,
        LockHeights=lock_heights,
        PruneReqHeights=prune_reqs,
        MaxReloads=max_reloads,
        Mut='"%s"' % mut,
    )
    return dict(mod=mod, defs=defs, invs=list(invs), props=list(props))

CFGS = {
    'prune_reload': cfg(keep_depth=288, lock_buf=10, max_reloads=1),
    'small_keep_depth': cfg(keep_depth=2, lock_buf=1, tail_extras='{3, 5}', lock_heights='{2, 5}', prune_reqs='{1, 3, 5}', max_reloads=1),
    'lock_ignored': cfg(max_reloads=0, mut='ignore_prune_lock'),
    'depth_ignored': cfg(max_reloads=0, mut='ignore_keep_depth'),
    'height_ignored': cfg(max_reloads=0, mut='prune_ignore_hlast'),
    'data_kept': cfg(max_reloads=0, mut='prune_keeps_have_data'),
    'undo_kept': cfg(max_reloads=0, mut='prune_keeps_have_undo'),
    'unflagged_prune': cfg(max_reloads=0, mut='prune_no_flag'),
    'reload_unflagged': cfg(max_reloads=1, mut='reload_loses_pruned_flag'),
    'pruned_file': cfg(max_reloads=0, invs=['WNoPrunedFile']),
    'pruned_after_reload': cfg(max_reloads=1, invs=['WNoPrunedAfterReload']),
    'ooo_block_protected': cfg(max_reloads=0, invs=['WNoOutOfOrderBlockProtected']),
    'prune_reload_core': cfg(tail_extras='{2, 4}', lock_heights='{12}', prune_reqs='{2, 4}', max_reloads=1, invs=[]),
    'lock_ignored_core': cfg(tail_extras='{2}', lock_heights='{12}', prune_reqs='{2}', max_reloads=0, mut='ignore_prune_lock', invs=[]),
    'depth_ignored_core': cfg(tail_extras='{2}', lock_heights='{12}', prune_reqs='{4}', max_reloads=0, mut='ignore_keep_depth', invs=[]),
    'height_ignored_core': cfg(tail_extras='{2}', lock_heights='{12}', prune_reqs='{2}', max_reloads=0, mut='prune_ignore_hlast', invs=[]),
    'data_kept_core': cfg(tail_extras='{2}', lock_heights='{12}', prune_reqs='{2}', max_reloads=0, mut='prune_keeps_have_data', invs=[]),
    'undo_kept_core': cfg(tail_extras='{2}', lock_heights='{12}', prune_reqs='{2}', max_reloads=0, mut='prune_keeps_have_undo', invs=[]),
    'unflagged_prune_core': cfg(tail_extras='{2}', lock_heights='{12}', prune_reqs='{2}', max_reloads=0, mut='prune_no_flag', invs=[]),
    'reload_unflagged_core': cfg(tail_extras='{2}', lock_heights='{12}', prune_reqs='{2}', max_reloads=1, mut='reload_loses_pruned_flag', invs=[]),
    'refines_reference': cfg(
        max_reloads=1,
        invs=['RefTypeOK', 'RefUndoSubsetData', 'RefHelpers'],
        mod='BlockStorageRef', props=['RefSpec'],
    ),
}

MAX = {
    'prune_reload': 'MaxBlockFiles,MaxUnprunedBlocks,MaxUndoBlocks',
}

if sys.argv[1:2] == ['--max']:
    print(MAX[sys.argv[2]])
    sys.exit(0)

cfgmeta.run(D, CFGS)
