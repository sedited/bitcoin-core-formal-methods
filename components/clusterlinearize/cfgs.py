import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'GraphAcyclic',
    'AncDescDual',
    'AncTransitive',
    'LinTopological',
    'ChunksCoverAndMonotonic',
    'DiagMonotonic',
    'PostLinChunksConnected',
    'PostLinTreeOptimal',
    'OptimalAfterLinearize',
]

def cfg(max_tx=3, fees='{1, 2, 4}', sizes='{1, 2}', mut='none', invs=SAFE, mod='ClusterLinearize', props=(), track_link=False):
    defs = dict(
        MaxTx=max_tx,
        FeeDomain=fees,
        SizeDomain=sizes,
        Mut='"%s"' % mut,
        TrackLink='TRUE' if track_link else 'FALSE',
    )
    return dict(mod=mod, defs=defs, invs=list(invs), props=list(props))

CFGS = {
    'linearize_tx3': cfg(max_tx=3, fees='{1, 2, 4}', sizes='{1, 2}'),
    'linearize_tx4': cfg(max_tx=4, fees='{1, 3}', sizes='{1}'),
    'linearize_negfee': cfg(max_tx=3, fees='{-2, 1, 3}', sizes='{1, 2}'),
    'chunk_no_merge': cfg(max_tx=3, fees='{1, 4}', sizes='{1}', mut='chunk_no_merge'),
    'postlin_no_reverse': cfg(max_tx=3, fees='{1, 2, 4}', sizes='{1}', mut='postlin_skip_rev'),
    'lin_drop_opt': cfg(max_tx=3, fees='{1, 4}', sizes='{1}', mut='lin_drop_opt'),
    'allow_cycle': cfg(max_tx=3, fees='{1, 2}', sizes='{1}', mut='allow_cycle'),
    'strictly_better': cfg(max_tx=3, fees='{1, 4}', sizes='{1}', invs=['WNoStrictImprovement']),
    'postlin_improves': cfg(max_tx=3, fees='{1, 4}', sizes='{1}', invs=['WNoPostLinImprovement']),
    'grandparent_kept': cfg(max_tx=3, fees='{1, 2}', sizes='{1}', invs=['WNoGrandparentPreserved']),
    'linearize_tx3_core': cfg(max_tx=3, fees='{1, 2, 4}', sizes='{1, 2}', invs=[], track_link=True),
    'linearize_tx4_core': cfg(max_tx=4, fees='{1, 3}', sizes='{1}', invs=[], track_link=True),
    'linearize_negfee_core': cfg(max_tx=3, fees='{-2, 1, 3}', sizes='{1, 2}', invs=[], track_link=True),
    'chunk_nomerge_core': cfg(max_tx=3, fees='{1, 4}', sizes='{1}', mut='chunk_no_merge', invs=[], track_link=True),
    'merge_equal_core': cfg(max_tx=2, fees='{1}', sizes='{1}', mut='chunk_merge_equal', invs=[], track_link=True),
    'drops_grandparent_core': cfg(max_tx=3, fees='{1}', sizes='{1}', mut='remove_drops_grandparent', invs=[], track_link=True),
    'postlin_reverse_core': cfg(max_tx=3, fees='{1, 2, 4}', sizes='{1}', mut='postlin_skip_rev', invs=[], track_link=True),
    'drop_opt_core': cfg(max_tx=3, fees='{1, 4}', sizes='{1}', mut='lin_drop_opt', invs=[], track_link=True),
    'ignore_strict_core': cfg(max_tx=3, fees='{1, 4}', sizes='{1}', mut='cmp_ignore_strict', invs=[], track_link=True),
    'refinement_tx3': cfg(
        max_tx=3, fees='{1, 2, 4}', sizes='{1, 2}',
        invs=['RefTypeOK', 'RefTotalsConsistent', 'RefHelpers'],
        mod='ClusterLinearizeRef', props=['RefSpec'],
    ),
}

cfgmeta.run(D, CFGS)
