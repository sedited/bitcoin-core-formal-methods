import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE_REORG = [
    'ReorgBypassNeverTracked',
    'HeightMismatchTxMUnseen',
    'ConfAndMempoolDisjoint',
    'ReorgChildRequiresParent',
    'WindowHeightsStrictlyConsecutive',
    'PersistRoundTripConsistent',
    'ComponentInvs',
]

SAFE_POLICY = [
    'PrioFloorEnforced',
    'RbfReplacesAndUntracks',
    'RbfAgedRecordsFail',
    'PkgNeverTracked',
    'TrucSibExclusivity',
    'WindowHeightsStrictlyConsecutive',
    'PolicyTipMatchesEstimatorHeight',
    'RbfAndEvictionTrackConsistency',
    'ComponentInvs',
]

SAFE_VS_ASYNC = [
    'VsFifoBlockOrder',
    'VsIbdSkipsMempoolRemoved',
    'VsNoGhostTrackedWhenDrained',
    'VsNoConflictAfterBlockFail',
    'ComponentInvs',
]

SAFE_VS_RPC = SAFE_VS_ASYNC + [
    'VsRpcBarrierFresh',
]

def cfg(mode='reorg', mut='none', fix=None, invs=None, live=False, props=()):
    if invs is None:
        if mode == 'reorg':
            invs = SAFE_REORG
        elif mode == 'policy':
            invs = SAFE_POLICY
        elif mode == 'vs_async':
            invs = SAFE_VS_ASYNC
        else:
            invs = SAFE_VS_RPC
    return dict(
        spec='LiveSpec' if live else 'Spec',
        defs=dict(
            Mode='"%s"' % mode,
            Mut='"%s"' % (fix or mut),
        ),
        invs=invs,
        props=list(props),
        fix=fix,
    )

CFGS = {
    'async_queue': cfg(mode='vs_async'),
    'async_queue_live': cfg(mode='vs_async', live=True, props=['VsQueueEventuallyDrains']),
    'rpc_waits': cfg(mode='vs_rpc'),
    'rpc_waits_live': cfg(mode='vs_rpc', live=True, props=['VsQueueEventuallyDrains', 'VsRpcEventuallyFresh']),
    'vs_dispatch_stalled': cfg(mode='vs_async', mut='vs_stall_dispatch', live=True, props=['VsQueueEventuallyDrains']),
    'vs_barrier_dropped': cfg(mode='vs_rpc', mut='vs_drop_barrier', live=True, props=['VsRpcEventuallyFresh']),
    'mined_untracked': cfg(mode='reorg', fix='fix_reorg_ghost_unconf', invs=SAFE_REORG + ['NoGhostTrackedAfterConfirm']),
    'coverage_healthy': cfg(mode='reorg', fix='fix_reorg_mempool_cov', invs=SAFE_REORG + ['ReorgPreservesMempoolHealth']),
    'window_reset': cfg(mode='reorg', fix='fix_disconn_stale_window', invs=SAFE_REORG + ['MinedWindowMatchesTip']),
    'reorg_uncounted': cfg(mode='reorg', fix='fix_reorg_fail_avg', invs=SAFE_REORG + ['NoReorgRemovalFailAvg']),
    'prio_untracked': cfg(mode='policy', fix='fix_prio_zero_fee_track', invs=SAFE_POLICY + ['NoZeroFeerateTrackedOrRecorded']),
    'deprio_untracks': cfg(mode='policy', fix='fix_deprio_trim_fail_avg', invs=SAFE_POLICY + ['NoDeprioTrimFailAvg']),
    'mined_stays_tracked': cfg(mode='reorg', mut='none', invs=SAFE_REORG + ['NoGhostTrackedAfterConfirm']),
    'low_coverage_reported': cfg(mode='reorg', mut='none', invs=SAFE_REORG + ['ReorgPreservesMempoolHealth']),
    'stale_mined_window': cfg(mode='reorg', mut='none', invs=SAFE_REORG + ['MinedWindowMatchesTip']),
    'reorg_counts_failure': cfg(mode='reorg', mut='none', invs=SAFE_REORG + ['NoReorgRemovalFailAvg']),
    'zero_fee_tracked': cfg(mode='policy', mut='none', invs=SAFE_POLICY + ['NoZeroFeerateTrackedOrRecorded']),
    'deprio_trim_failure': cfg(mode='policy', mut='none', invs=SAFE_POLICY + ['NoDeprioTrimFailAvg']),
    'readded_tracked': cfg(mode='reorg', mut='skip_reorg_bypass_untrack', invs=SAFE_REORG),
    'height_mismatch': cfg(mode='reorg', mut='skip_height_mismatch_ignore', invs=SAFE_REORG),
    'zerofee_accepted': cfg(mode='policy', mut='skip_prio_floor_check', invs=SAFE_POLICY),
    'replaced_tracked': cfg(mode='policy', mut='skip_rbf_untrack', invs=SAFE_POLICY),
    'rbf_unrecorded': cfg(mode='policy', mut='skip_rbf_fail_avg', invs=SAFE_POLICY),
    'package_tracked': cfg(mode='policy', mut='skip_pkg_untrack', invs=SAFE_POLICY),
    'sibling_kept': cfg(mode='policy', mut='skip_truc_sib_evict', invs=SAFE_POLICY),
    'rpc_no_barrier': cfg(mode='vs_rpc', mut='vs_skip_barrier', invs=SAFE_VS_RPC),
    'lifo_notifications': cfg(mode='vs_async', mut='vs_lifo_order', invs=SAFE_VS_ASYNC),
    'ghost_tracked': cfg(mode='reorg', invs=['WNoReorgGhostLeak']),
    'confirmed_flush_failure': cfg(mode='reorg', invs=['WNoConfirmedFlushFail']),
    'reorg_low_coverage': cfg(mode='reorg', invs=['WNoReorgLowCoverage']),
    'disconnect_persist_fails': cfg(mode='reorg', invs=['WNoDisconnPersistFail']),
    'failure_in_average': cfg(mode='reorg', invs=['WNoReorgFailAvg']),
    'bypass_resurrected': cfg(mode='reorg', invs=['WNoReorgBypassResurrect']),
    'zero_feerate_recorded': cfg(mode='policy', invs=['WNoPrioZeroFeerateRec']),
    'deprio_trimmed_failure': cfg(mode='policy', invs=['WNoDeprioTrimFail']),
    'aged_replaced_failure': cfg(mode='policy', invs=['WNoRbfAgedFail']),
    'sibling_evicted': cfg(mode='policy', invs=['WNoTrucSibEvict']),
    'barrier_drains_queue': cfg(mode='vs_rpc', invs=['WNoVsBarrierDrains']),
    'mined_untracked_core': cfg(mode='reorg', mut='fix_reorg_ghost_unconf', invs=[]),
    'coverage_healthy_core': cfg(mode='reorg', mut='fix_reorg_mempool_cov', invs=[]),
    'window_reset_core': cfg(mode='reorg', mut='fix_disconn_stale_window', invs=[]),
    'reorg_uncounted_core': cfg(mode='reorg', mut='fix_reorg_fail_avg', invs=[]),
    'prio_untracked_core': cfg(mode='policy', mut='fix_prio_zero_fee_track', invs=[]),
    'deprio_untracks_core': cfg(mode='policy', mut='fix_deprio_trim_fail_avg', invs=[]),
    'readded_tracked_core': cfg(mode='reorg', mut='skip_reorg_bypass_untrack', invs=[]),
    'height_mismatch_core': cfg(mode='reorg', mut='skip_height_mismatch_ignore', invs=[]),
    'zerofee_accepted_core': cfg(mode='policy', mut='skip_prio_floor_check', invs=[]),
    'replaced_tracked_core': cfg(mode='policy', mut='skip_rbf_untrack', invs=[]),
    'rbf_unrecorded_core': cfg(mode='policy', mut='skip_rbf_fail_avg', invs=[]),
    'package_tracked_core': cfg(mode='policy', mut='skip_pkg_untrack', invs=[]),
    'sibling_kept_core': cfg(mode='policy', mut='skip_truc_sib_evict', invs=[]),
    'reorg_persist': cfg(mode='reorg'),
    'policy_deep': cfg(mode='policy'),
    'reorg_persist_core': cfg(mode='reorg', invs=[]),
    'policy_deep_core': cfg(mode='policy', invs=[]),
}

FIX = {n: c['fix'] for n, c in CFGS.items() if c['fix']}
cfgmeta.run(D, CFGS, mod='FeeReorg', kind={'deprio_untracks_core': 'fix_cal', 'window_reset_core': 'fix_cal',
                       'prio_untracked_core': 'fix_cal', 'reorg_uncounted_core': 'fix_cal',
                       'mined_untracked_core': 'fix_cal', 'coverage_healthy_core': 'fix_cal'},
              fix=FIX, mut=dict.fromkeys(FIX, ''))
