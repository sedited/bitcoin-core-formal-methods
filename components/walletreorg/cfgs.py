import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'ConfirmedMatchesChain',
    'ConflictedConsistent',
    'AbandonConsistent',
    'BalanceConsistent',
    'TxnAtomicity',
    'NoConflictedOrAbandonedBalance',
    'ConflictAndMempoolExclusive',
    'ReorgRestoresExactState',
    'OpOutcomeConsistent',
]

PAR_4 = '[b \\in 0..3 |-> IF b = 0 THEN 0 ELSE IF b = 2 THEN 1 ELSE 0]'
W_4 = '[b \\in 0..3 |-> 1]'

def cfg(max_reloads=1, mut='none', invs=SAFE, mod='WalletReorg', props=()):
    defs = dict(
        N=4,
        Par=PAR_4,
        W=W_4,
        MaxReloads=max_reloads,
        Mut='"%s"' % mut,
    )
    return dict(mod=mod, defs=defs, invs=list(invs), props=list(props))

CFGS = {
    'reorgs_reload': cfg(max_reloads=1),
    'reorgs_two_reloads': cfg(max_reloads=2),
    'reorgs_deep_intent': cfg(max_reloads=0),
    'reorgs_mixed_intent': cfg(max_reloads=3),
    'conflict_unmarked': cfg(max_reloads=0, mut='no_mark_conflicted'),
    'shallow_conflict': cfg(max_reloads=0, mut='no_recursive_conflict'),
    'stale_conflict': cfg(max_reloads=0, mut='no_unconflict_on_disconnect'),
    'shallow_abandon': cfg(max_reloads=0, mut='no_recursive_abandon'),
    'commit_drops': cfg(max_reloads=0, mut='commit_drops_writes'),
    'abort_writes': cfg(max_reloads=0, mut='abort_keeps_writes'),
    'reload_leaks': cfg(max_reloads=1, mut='reload_leaks_uncommitted'),
    'conflict_cleared': cfg(max_reloads=0, invs=['WNoReorgConflictCleared']),
    'crash_rolls_back': cfg(max_reloads=1, invs=['WNoCrashRollback']),
    'abandon_frees_coin': cfg(max_reloads=0, invs=['WNoAbandonRestoresSpendable']),
    'reorgs_reload_core': cfg(max_reloads=1, invs=[]),
    'reorgs_deep_core': cfg(max_reloads=0, invs=[]),
    'conflict_unmarked_core': cfg(max_reloads=0, mut='no_mark_conflicted', invs=[]),
    'shallow_conflict_core': cfg(max_reloads=0, mut='no_recursive_conflict', invs=[]),
    'stale_conflict_core': cfg(max_reloads=0, mut='no_unconflict_on_disconnect', invs=[]),
    'shallow_abandon_core': cfg(max_reloads=0, mut='no_recursive_abandon', invs=[]),
    'commit_drops_core': cfg(max_reloads=0, mut='commit_drops_writes', invs=[]),
    'abort_writes_core': cfg(max_reloads=0, mut='abort_keeps_writes', invs=[]),
    'reload_leaks_core': cfg(max_reloads=1, mut='reload_leaks_uncommitted', invs=[]),
    'refines_reference': cfg(
        max_reloads=1,
        invs=['RefTypeOK', 'RefHelpers'],
        mod='WalletReorgRef', props=['RefSpec'],
    ),
}

cfgmeta.run(D, CFGS)
