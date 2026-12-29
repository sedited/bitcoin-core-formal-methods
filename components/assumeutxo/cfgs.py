import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'SingleActiveChainstate',
    'NoCorruptSnapshotPromotion',
    'RestartDeterminism',
    'NoLostValidatedWork',
    'MonotonicSnapshotValidation',
    'BgStopsAtTarget',
]

def cfg(allow_corrupt=True, max_restarts=2, mut='none', invs=SAFE, mod='AssumeUTXO', props=(), spec='Spec'):
    defs = dict(
        AllowCorrupt='TRUE' if allow_corrupt else 'FALSE',
        MaxRestarts=max_restarts,
        Mut='"%s"' % mut,
    )
    return dict(mod=mod, spec=spec, defs=defs, invs=list(invs), props=list(props))

CFGS = {
    'corrupt_two_restarts': cfg(allow_corrupt=True, max_restarts=2, props=['SnapStatusMonotonic']),
    'valid_two_restarts': cfg(allow_corrupt=False, max_restarts=2, props=['SnapStatusMonotonic']),
    'promoted_on_mismatch': cfg(allow_corrupt=True, max_restarts=1, mut='promote_on_mismatch'),
    'activated_twice': cfg(allow_corrupt=False, max_restarts=0, mut='double_activate'),
    'activated_without_header': cfg(allow_corrupt=False, max_restarts=0, mut='allow_activate_without_header'),
    'activated_tip_past': cfg(allow_corrupt=False, max_restarts=0, mut='allow_activate_past_snap'),
    'unknown_snapshot_hash': cfg(allow_corrupt=False, max_restarts=0, mut='allow_bad_snap_hash'),
    'restart_drops_work': cfg(allow_corrupt=False, max_restarts=1, mut='restart_drops_snap_work'),
    'invalid_keeps_target': cfg(allow_corrupt=True, max_restarts=0, mut='invalid_keeps_target'),
    'background_past_snapshot': cfg(allow_corrupt=False, max_restarts=0, mut='bg_passes_target'),
    'validated_handoff': cfg(allow_corrupt=False, max_restarts=1, invs=['WNoValidatedHandoff']),
    'reorg_during_background': cfg(allow_corrupt=False, max_restarts=0, invs=['WNoReorgDuringBg']),
    'hash_mismatch_fallback': cfg(allow_corrupt=True, max_restarts=1, invs=['WNoHashMismatchFallback']),
    'restart_before_complete': cfg(allow_corrupt=False, max_restarts=1, invs=['WNoRestartBeforeComplete']),
    'corrupt_one_restart': cfg(allow_corrupt=True, max_restarts=1, invs=[]),
    'promoted_mismatch_core': cfg(allow_corrupt=True, max_restarts=0, mut='promote_on_mismatch', invs=[]),
    'activated_twice_core': cfg(allow_corrupt=False, max_restarts=0, mut='double_activate', invs=[]),
    'without_header_core': cfg(allow_corrupt=False, max_restarts=0, mut='allow_activate_without_header', invs=[]),
    'tip_past_core': cfg(allow_corrupt=False, max_restarts=0, mut='allow_activate_past_snap', invs=[]),
    'unknown_hash_core': cfg(allow_corrupt=False, max_restarts=0, mut='allow_bad_snap_hash', invs=[]),
    'drops_work_core': cfg(allow_corrupt=False, max_restarts=1, mut='restart_drops_snap_work', invs=[]),
    'keeps_target_core': cfg(allow_corrupt=True, max_restarts=0, mut='invalid_keeps_target', invs=[]),
    'background_past_core': cfg(allow_corrupt=False, max_restarts=0, mut='bg_passes_target', invs=[]),
    'corrupt_refines_abstract': cfg(allow_corrupt=True, max_restarts=2,
                              invs=['RefTypeOK', 'RefSingleActive', 'RefBgStopsAtTarget', 'RefHelpers'],
                              mod='AssumeUTXORef', props=['RefSpec']),
    'valid_refines_abstract': cfg(allow_corrupt=False, max_restarts=2,
                               invs=['RefTypeOK', 'RefSingleActive', 'RefBgStopsAtTarget', 'RefHelpers'],
                               mod='AssumeUTXORef', props=['RefSpec']),
    'live_bg_validation': cfg(allow_corrupt=True, max_restarts=1, spec='LiveSpec',
                              props=['SnapValidationCompletes', 'HeadersProgressToSnapH']),
    'live_valid_snap': cfg(allow_corrupt=False, max_restarts=1, spec='LiveSpec',
                           props=['SnapValidationCompletes', 'ValidSnapReachesVal', 'HeadersProgressToSnapH']),
    'bg_ibd_stalled': cfg(allow_corrupt=True, max_restarts=1, mut='stall_bg_ibd', spec='LiveSpec',
                          props=['SnapValidationCompletes', 'HeadersProgressToSnapH']),
    'snap_finalize_skipped': cfg(allow_corrupt=True, max_restarts=1, mut='skip_snap_finalize', spec='LiveSpec',
                                 props=['SnapValidationCompletes']),
}

cfgmeta.run(D, CFGS)
