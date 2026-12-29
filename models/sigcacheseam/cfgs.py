import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE_STD = [
    'HighSBlockedByPolicyEvenIfSigCached',
    'ReorgResurrectEnforcesPolicy',
    'WitnessMalleationNoCacheBypass',
    'ConnectBlockMarksCacheDiscardable',
    'SameTxidDiffWitnessMempoolReject',
    'ConfAndMempoolDisjoint',
]

SAFE_FLAGS = [
    'SoftforkFlagKeyPreventsPreActivationBypass',
    'SameTxidDiffWitnessMempoolReject',
    'ConfAndMempoolDisjoint',
]

def cfg(mode='std_par', mut='none', invs=None, props=()):
    if invs is None:
        invs = SAFE_FLAGS if mode == 'flags' else SAFE_STD
    return dict(
        defs=dict(
            Mode='"%s"' % mode,
            Mut='"%s"' % mut,
        ),
        invs=invs,
        props=list(props),
    )

CFGS = {
    'standard_parallel': cfg(mode='std_par'),
    'standard_sequential': cfg(mode='std_seq'),
    'softfork_flag_activation': cfg(mode='flags'),
    'parallel_tbv_cached': cfg(mode='std_par', mut='fix_tbv_parallel_script_cache', invs=SAFE_STD + ['TbvPopulatesScriptCache']),
    'hit_keeps_entry': cfg(mode='std_seq', mut='fix_cuckoo_hit_refresh_keep', invs=SAFE_STD + ['MempoolTxCacheNotDiscardable']),
    'policy_keeps_cache': cfg(mode='flags', mut='fix_policy_erases_script_cache', invs=SAFE_FLAGS + ['PolicyCheckNeverMarksDiscardable']),
    'test_accept_clean': cfg(mode='std_seq', mut='fix_test_accept_pollutes_cache', invs=SAFE_STD, props=['DryRunNoCachePollution']),
    'invalid_tbv_clean': cfg(mode='std_seq', mut='fix_tbv_invalid_block_pollutes_cache', invs=SAFE_STD + ['InvalidBlockNoCachePollution']),
    'softfork_next_flags': cfg(mode='flags', mut='fix_softfork_boundary_next_flags', invs=SAFE_FLAGS + ['MempoolCachesNextBlockFlags']),
    'parallel_tbv_uncached': cfg(mode='std_par', mut='none', invs=SAFE_STD + ['TbvPopulatesScriptCache']),
    'hit_discards_entry': cfg(mode='std_seq', mut='none', invs=SAFE_STD + ['MempoolTxCacheNotDiscardable']),
    'policy_erases_cache': cfg(mode='flags', mut='none', invs=SAFE_FLAGS + ['PolicyCheckNeverMarksDiscardable']),
    'test_accept_pollutes': cfg(mode='std_seq', mut='none', invs=SAFE_STD, props=['DryRunNoCachePollution']),
    'invalid_tbv_pollutes': cfg(mode='std_seq', mut='none', invs=SAFE_STD + ['InvalidBlockNoCachePollution']),
    'softfork_stale_flags': cfg(mode='flags', mut='none', invs=SAFE_FLAGS + ['MempoolCachesNextBlockFlags']),
    'sigcache_before_lows': cfg(mode='std_seq', mut='skip_low_s_before_sigcache', invs=SAFE_STD),
    'cache_keyed_txid': cfg(mode='std_seq', mut='skip_wtxid_in_script_cache', invs=SAFE_STD),
    'flagless_cache_key': cfg(mode='flags', mut='skip_flags_in_script_cache', invs=SAFE_FLAGS),
    'reorg_without_policy': cfg(mode='std_seq', mut='skip_reorg_policy_check', invs=SAFE_STD),
    'connect_keeps_cache': cfg(mode='std_seq', mut='skip_connect_erase_cache', invs=SAFE_STD),
    'diff_witness_accepted': cfg(mode='flags', mut='skip_same_txid_diff_witness_reject', invs=SAFE_FLAGS),
    'parallel_tbv_miss': cfg(mode='std_par', invs=['WNoParallelTbvMiss']),
    'reorg_entry_discardable': cfg(mode='std_seq', invs=['WNoReorgDiscardable']),
    'policy_marks_discardable': cfg(mode='flags', invs=['WNoPolicyMarksDisc']),
    'dry_run_pollutes': cfg(mode='std_seq', invs=['WNoDryRunPollute']),
    'bad_coinbase_pollutes': cfg(mode='std_seq', invs=['WNoBadCbPollute']),
    'boundary_stale_flags': cfg(mode='flags', invs=['WNoBoundaryStaleFlags']),
    'nonder_cached_rejected': cfg(mode='flags', invs=['WNoNonDerCachedRej']),
    'package_submitted': cfg(mode='std_seq', invs=['WNoPkgSubmitted']),
    'highs_cached_rejected': cfg(mode='std_seq', invs=['WNoHiSCachedRej']),
    'standard_parallel_core': cfg(mode='std_par', invs=[]),
    'standard_sequential_core': cfg(mode='std_seq', invs=[]),
    'flag_activation_core': cfg(mode='flags', invs=[]),
    'tbv_cached_core': cfg(mode='std_par', mut='fix_tbv_parallel_script_cache', invs=[]),
    'hit_keeps_core': cfg(mode='std_seq', mut='fix_cuckoo_hit_refresh_keep', invs=[]),
    'policy_keeps_core': cfg(mode='flags', mut='fix_policy_erases_script_cache', invs=[]),
    'accept_clean_core': cfg(mode='std_seq', mut='fix_test_accept_pollutes_cache', invs=[]),
    'tbv_clean_core': cfg(mode='std_seq', mut='fix_tbv_invalid_block_pollutes_cache', invs=[]),
    'next_flags_core': cfg(mode='flags', mut='fix_softfork_boundary_next_flags', invs=[]),
    'sigcache_lows_core': cfg(mode='std_seq', mut='skip_low_s_before_sigcache', invs=[]),
    'keyed_txid_core': cfg(mode='std_seq', mut='skip_wtxid_in_script_cache', invs=[]),
    'flagless_key_core': cfg(mode='flags', mut='skip_flags_in_script_cache', invs=[]),
    'reorg_policy_core': cfg(mode='std_seq', mut='skip_reorg_policy_check', invs=[]),
    'connect_keeps_core': cfg(mode='std_seq', mut='skip_connect_erase_cache', invs=[]),
    'diff_witness_core': cfg(mode='flags', mut='skip_same_txid_diff_witness_reject', invs=[]),
}

LINK = cfgmeta.link_rows(D)
FIXED = {n: c['defs']['Mut'].strip('"') for n, c in CFGS.items() if c['defs']['Mut'].startswith('"fix_') and n not in LINK}
cfgmeta.run(D, CFGS, mod='SigCacheSeam', kind={'hit_keeps_core': 'fix_cal',
                       'policy_keeps_core': 'fix_cal',
                       'next_flags_core': 'fix_cal',
                       'tbv_clean_core': 'fix_cal',
                       'tbv_cached_core': 'fix_cal',
                       'accept_clean_core': 'fix_cal'},
              fix=FIXED, mut={n: '' for n in FIXED})
