import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'ComponentInvs',
    'TestAcceptReadOnly',
    'MaxFeeRateEnforced',
    'MaxBurnEnforced',
    'PackageTopologicallyValid',
    'BroadcastMatchesAccepted',
    'MempoolInfoConsistent',
]

def cfg(mode='core', mut='none', fix=None, invs=SAFE, link=False, spec='Spec', props=()):
    defs = dict(
        Mode='"%s"' % mode,
        Mut='"%s"' % (fix or mut),
    )
    if link:
        return dict(defs=defs, invs=invs, mod='RpcMempoolLink', spec='LinkSpec', props=[], fix=fix)
    return dict(defs=defs, invs=invs, mod='RpcMempool', spec=spec, props=list(props), fix=fix)

CFGS = {
    'core_rpc_safe': cfg(mode='core'),
    'cpfp_fees_safe': cfg(mode='cpfp'),
    'topo_gates_safe': cfg(mode='topo'),
    'unbroadcast_ack_live': cfg(mode='core', spec='LiveSpec', props=['UnbroadcastEventuallyAcked']),
    'mempool_drain_live': cfg(mode='core', spec='DrainLiveSpec', props=['MempoolEventuallyDrains']),
    'ack_stalls_live': cfg(mode='core', mut='stall_ack', spec='LiveSpec', props=['UnbroadcastEventuallyAcked']),
    'expiry_stalls_live': cfg(mode='core', mut='stall_expiry', spec='DrainLiveSpec', props=['MempoolEventuallyDrains']),
    'submitpkg_unb_gap': cfg(mode='core', invs=['SubmitPkgTracksUnbroadcast']),
    'submitpkg_unb_fixed': cfg(mode='core', fix='fix_submitpkg_unbroadcast', invs=SAFE + ['SubmitPkgTracksUnbroadcast']),
    'abort_pkg_bcast_gap': cfg(mode='topo', invs=['AbortedPkgNoBroadcast']),
    'abort_pkg_bcast_fix': cfg(mode='topo', fix='fix_abort_no_bcast', invs=SAFE + ['AbortedPkgNoBroadcast']),
    'testaccept_mutates': cfg(mode='core', mut='testaccept_mutates_mp'),
    'maxfeerate_ignored': cfg(mode='cpfp', mut='ignore_maxfeerate'),
    'maxburn_ignored': cfg(mode='cpfp', mut='ignore_maxburn'),
    'topo_gate_bypassed': cfg(mode='topo', mut='skip_topo_check'),
    'bcast_includes_rej': cfg(mode='cpfp', mut='bcast_rejected_tx'),
    'partial_skips_bcast': cfg(mode='cpfp', mut='skip_partial_bcast'),
    'expire_leaks_unb': cfg(mode='core', mut='expire_leaks_unbroadcast'),
    'reach_partial_accept': cfg(mode='cpfp', invs=['WNoPartialAccept']),
    'reach_cpfp_rescue': cfg(mode='cpfp', invs=['WNoCpfpAccept']),
    'reach_zero_fee_bypass': cfg(mode='cpfp', invs=['WNoZeroFeeBypass']),
    'reach_consistent_rej': cfg(mode='topo', invs=['WNoConsistentReject']),
    'reach_burn_reject': cfg(mode='cpfp', invs=['WNoBurnReject']),
    'core_rpc_core': cfg(mode='core', invs=[], link=True),
    'cpfp_fees_core': cfg(mode='cpfp', invs=[], link=True),
    'topo_gates_core': cfg(mode='topo', invs=[], link=True),
    'testaccept_mut_core': cfg(mode='core', mut='testaccept_mutates_mp', invs=[], link=True),
    'maxfee_ign_core': cfg(mode='cpfp', mut='ignore_maxfeerate', invs=[], link=True),
    'maxburn_ign_core': cfg(mode='cpfp', mut='ignore_maxburn', invs=[], link=True),
    'topo_bypass_core': cfg(mode='topo', mut='skip_topo_check', invs=[], link=True),
    'bcast_rej_core': cfg(mode='cpfp', mut='bcast_rejected_tx', invs=[], link=True),
    'partial_bcast_core': cfg(mode='cpfp', mut='skip_partial_bcast', invs=[], link=True),
    'expire_unb_core': cfg(mode='core', mut='expire_leaks_unbroadcast', invs=[], link=True),
    'submitpkg_unb_core': cfg(mode='core', mut='fix_submitpkg_unbroadcast', invs=[], link=True),
    'abort_pkg_bcast_core': cfg(mode='topo', mut='fix_abort_no_bcast', invs=[], link=True),
}

FIX = {n: c['fix'] for n, c in CFGS.items() if c.get('fix')}
cfgmeta.run(D, CFGS, mod='RpcMempool', kind={'submitpkg_unb_core': 'fix_cal', 'abort_pkg_bcast_core': 'fix_cal'},
              fix=FIX, mut=dict.fromkeys(FIX, ''))
