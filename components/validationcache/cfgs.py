import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

VC_SAFE = [
    'OnlyAcceptedInScriptCacheInv',
    'ShortCircuitInv',
    'RbfBeforeScriptInv',
    'LowFeeBeforeScriptInv',
    'ScriptCacheBeatsSigWipeInv',
    'MalleatedMissesScriptCacheInv',
    'ConnectHitMarksDiscardableInv',
    'FlagsEpochSeparatesScriptCacheInv',
]

def vc_cfg(mode='core', mut='none', invs=VC_SAFE, mod='ValidationCache', props=()):
    return dict(
        mod=mod,
        defs=dict(
            Mode='"%s"' % mode,
            Mut='"%s"' % mut,
        ),
        invs=list(invs),
        props=list(props),
    )

CFGS = {
    'mempool_block': vc_cfg(),
    'flag_change': vc_cfg(mode='union'),
    'wipe_reexec': vc_cfg(mut='sigcache_wipe_forces_reexec'),
    'no_shortcut': vc_cfg(mut='no_short_circuit'),
    'scripts_first': vc_cfg(mut='scripts_before_rbf'),
    'reject_caches': vc_cfg(mut='reject_populates_script_cache'),
    'lowfee_scripts': vc_cfg(mut='lowfee_runs_scripts'),
    'unerased_cache': vc_cfg(mode='union', mut='skip_connect_erase_cache'),
    'flags_ignored': vc_cfg(mode='union', mut='skip_flags_in_script_cache'),
    'hit_after_wipe': vc_cfg(invs=['WNoScriptCacheHitAfterSigWipe']),
    'malleated_reverify': vc_cfg(invs=['WNoMalleatedFullReverify']),
    'shortcut_against_eager': vc_cfg(invs=['WNoShortCircuitVsEagerSigCache']),
    'pipeline_order_gate': vc_cfg(invs=['WNoPipelineOrderGate']),
    'mempool_block_core': vc_cfg(invs=[]),
    'wipe_reexec_core': vc_cfg(mut='sigcache_wipe_forces_reexec', invs=[]),
    'no_shortcut_core': vc_cfg(mut='no_short_circuit', invs=[]),
    'scripts_first_core': vc_cfg(mut='scripts_before_rbf', invs=[]),
    'reject_caches_core': vc_cfg(mut='reject_populates_script_cache', invs=[]),
    'lowfee_scripts_core': vc_cfg(mut='lowfee_runs_scripts', invs=[]),
    'flag_change_core': vc_cfg(mode='union', invs=[]),
    'unerased_cache_core': vc_cfg(mode='union', mut='skip_connect_erase_cache', invs=[]),
    'unerased_core_mode_core': vc_cfg(mut='skip_connect_erase_cache', invs=[]),
    'flags_ignored_core': vc_cfg(mode='union', mut='skip_flags_in_script_cache', invs=[]),
    'refines_reference': vc_cfg(mode='core', invs=['RefTypeOK', 'RefHelpers'],
                                mod='ValidationCacheRef', props=['RefSpec']),
    'refines_flag_change': vc_cfg(mode='union', invs=['RefTypeOK', 'RefHelpers'],
                                  mod='ValidationCacheRef', props=['RefSpec']),
}

cfgmeta.run(D, CFGS)
