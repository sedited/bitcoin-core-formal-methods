import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'TypeSanityInv',
    'TimeLockMixSound',
    'SanityImpliesAll',
    'StackSemiringBounds',
    'SatTypeConsistency',
]

def qset(xs):
    return '{' + ', '.join('"%s"' % x for x in xs) + '}'

def cfg(mode, ctxs=('P2WSH', 'TAPSCRIPT'), max_nodes=4, mut='none', fix_stack=False, fix_thresh=False, invs=SAFE):
    defs = dict(
        Mode='"%s"' % mode,
        CtxSet=qset(ctxs),
        MaxNodes=max_nodes,
        Mut='"%s"' % mut,
        FixIllTypedStack='TRUE' if fix_stack else 'FALSE',
        FixThreshSat='TRUE' if fix_thresh else 'FALSE',
    )
    return dict(defs=defs, invs=invs)

CFGS = {
    'leaves_p2wsh': cfg('leaves_p2wsh', ('P2WSH',), 2),
    'leaves_tapscript': cfg('leaves_tap', ('TAPSCRIPT',), 2),
    'wrappers': cfg('wrappers', ('P2WSH', 'TAPSCRIPT'), 3),
    'illtyped_stack_invalid': cfg('wrappers', ('P2WSH', 'TAPSCRIPT'), 3, fix_stack=True, invs=SAFE + ['NoIllTypedStackUnderflow']),
    'combinators': cfg('comb', ('P2WSH', 'TAPSCRIPT'), 4),
    'thresh_timelocks': cfg('thresh_tl', ('P2WSH', 'TAPSCRIPT'), 4),
    'resource_limits': cfg('limits', ('P2WSH', 'TAPSCRIPT'), 4),
    'both_contexts': cfg('cross_ctx', ('P2WSH', 'TAPSCRIPT'), 5),
    'illtyped_stack_wraps': cfg('wrappers', ('P2WSH', 'TAPSCRIPT'), 3, fix_stack=False, invs=['NoIllTypedStackUnderflow']),
    'dwrapper_unit_p2wsh': cfg('wrappers', ('P2WSH',), 3, mut='wrap_d_u_p2wsh'),
    'timelock_mix_ignored': cfg('thresh_tl', ('P2WSH',), 4, mut='skip_tl_mix'),
    'threshk1_mix_allowed': cfg('thresh_tl', ('P2WSH',), 4, mut='thresh_tl_k1'),
    'orb_nonmal_noe': cfg('comb', ('P2WSH',), 4, mut='or_b_no_e_m'),
    'andb_e_nos': cfg('comb', ('P2WSH',), 4, mut='and_b_no_s_e'),
    'dup_key_ignored': cfg('leaves_p2wsh', ('P2WSH',), 2, mut='skip_dup_key'),
    'tapscript_ops_limit': cfg('limits', ('TAPSCRIPT',), 4, mut='tap_ops_limit'),
    'tap_stack_nonexec': cfg('limits', ('TAPSCRIPT',), 4, mut='tap_stack_not_exec'),
    'vwrapper_always_verify': cfg('wrappers', ('P2WSH',), 3, mut='wrap_v_always_op'),
    'malleable_as_nonmal': cfg('leaves_p2wsh', ('P2WSH',), 2, mut='sat_allow_mal'),
    'sane_p2wsh_nonmal': cfg('leaves_p2wsh', ('P2WSH',), 2, invs=['WNoSaneP2WSH']),
    'sane_tap_nonmal': cfg('leaves_tap', ('TAPSCRIPT',), 2, invs=['WNoSaneTap']),
    'top_timelock_mix': cfg('thresh_tl', ('P2WSH',), 4, invs=['WNoTLMixFail']),
    'top_duplicate_key': cfg('leaves_p2wsh', ('P2WSH',), 2, invs=['WNoDupKeyFail']),
    'only_malleable_sat': cfg('comb', ('P2WSH',), 4, invs=['WNoMalNotNonMal']),
    'p2wsh_over_opslimit': cfg('limits', ('P2WSH',), 4, invs=['WNoOpsLimitDiff']),
    'tap_exec_overlimit': cfg('limits', ('TAPSCRIPT',), 4, invs=['WNoTapExecFail']),
    'leaves_p2wsh_core': cfg('leaves_p2wsh', ('P2WSH',), 2, invs=[]),
    'leaves_tapscript_core': cfg('leaves_tap', ('TAPSCRIPT',), 2, invs=[]),
    'wrappers_core': cfg('wrappers', ('P2WSH', 'TAPSCRIPT'), 3, invs=[]),
    'combinators_core': cfg('comb', ('P2WSH', 'TAPSCRIPT'), 4, invs=[]),
    'thresh_timelocks_core': cfg('thresh_tl', ('P2WSH', 'TAPSCRIPT'), 4, invs=[]),
    'resource_limits_core': cfg('limits', ('P2WSH', 'TAPSCRIPT'), 4, invs=[]),
    'both_contexts_core': cfg('cross_ctx', ('P2WSH', 'TAPSCRIPT'), 5, invs=[]),
    'dwrapper_unit_core': cfg('wrappers', ('P2WSH',), 3, mut='wrap_d_u_p2wsh', invs=[]),
    'timelock_mix_core': cfg('thresh_tl', ('P2WSH',), 4, mut='skip_tl_mix', invs=[]),
    'threshk1_mix_core': cfg('thresh_tl', ('P2WSH',), 4, mut='thresh_tl_k1', invs=[]),
    'orb_nonmal_core': cfg('comb', ('P2WSH',), 4, mut='or_b_no_e_m', invs=[]),
    'andb_e_core': cfg('comb', ('P2WSH',), 4, mut='and_b_no_s_e', invs=[]),
    'dup_key_core': cfg('leaves_p2wsh', ('P2WSH',), 2, mut='skip_dup_key', invs=[]),
    'tapscript_ops_core': cfg('limits', ('TAPSCRIPT',), 4, mut='tap_ops_limit', invs=[]),
    'tap_stack_core': cfg('limits', ('TAPSCRIPT',), 4, mut='tap_stack_not_exec', invs=[]),
    'vwrapper_verify_core': cfg('wrappers', ('P2WSH',), 3, mut='wrap_v_always_op', invs=[]),
    'malleable_sat_core': cfg('leaves_p2wsh', ('P2WSH',), 2, mut='sat_allow_mal', invs=[]),
    'illtyped_invalid_p2wsh': cfg('wrappers', ('P2WSH',), 3, fix_stack=True, invs=[]),
    'thresh_dp': cfg('thresh_dp', ('TAPSCRIPT',), 9),
    'thresh_cubic_dp': cfg('thresh_dp', ('TAPSCRIPT',), 9, fix_thresh=False, invs=['ThreshDpCubicBound']),
    'tapsign_skips_sane': cfg('thresh_dp', ('TAPSCRIPT',), 9, fix_thresh=False, invs=['TapSignRequiresSane']),
    'thresh_bounded_sane': cfg('thresh_dp', ('TAPSCRIPT',), 9, fix_thresh=True, invs=SAFE + ['ThreshDpCubicBound', 'TapSignRequiresSane']),
    'thresh_dp_core': cfg('thresh_dp', ('TAPSCRIPT',), 9, fix_thresh=False, invs=[]),
    'thresh_bounded_sane_core': cfg('thresh_dp', ('TAPSCRIPT',), 9, fix_thresh=True, invs=[]),
}

cfgmeta.run(D, CFGS, mod='Miniscript', kind={'illtyped_invalid_p2wsh': 'fix_cal', 'thresh_bounded_sane_core': 'fix_cal'},
              mut={n: ('FixIllTypedStack' if CFGS[n]['defs']['FixIllTypedStack'] == 'TRUE' else 'FixThreshSat')
                   for n in cfgmeta.link_rows(D)
                   if CFGS[n]['defs']['FixIllTypedStack'] == 'TRUE' or CFGS[n]['defs']['FixThreshSat'] == 'TRUE'})
