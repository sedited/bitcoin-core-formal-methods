import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'ValTipTracksTip',
    'TemplateTopological',
    'TemplateNoDoubleConfirm',
    'MempoolConsistentWithTip',
    'NoPrioOnConfirmed',
    'ComponentInvs',
    'CatcherUnregisteredAfterSubmitInv',
    'CatcherLifecycleInv',
    'SigopChunkNotFalselySkipped',
    'BailoutWorkBounded',
    'TemplateFinalAndWithinLimits',
    'WaitNextTipFreshness',
    'NoEligibleHighFeeChunkDropped',
    'NoNonPositiveModFeeChunkMined',
]

def cfg(max_tx_upd=13, allow_intr=True, allow_pre_mp_prio=True, allow_catcher_steps=False, allow_bounds=False, allow_sigop=False, allow_bailout=False, allow_miner_limits=False, allow_wait_bounds=False, allow_min_diff=True, mut='none', fix=None, invs=SAFE, live=False, props=()):
    defs = dict(
        MaxTxUpd=max_tx_upd,
        AllowIntr='TRUE' if allow_intr else 'FALSE',
        AllowPreMpPrio='TRUE' if allow_pre_mp_prio else 'FALSE',
        AllowCatcherSteps='TRUE' if allow_catcher_steps else 'FALSE',
        AllowBounds='TRUE' if allow_bounds else 'FALSE',
        AllowSigop='TRUE' if allow_sigop else 'FALSE',
        AllowBailout='TRUE' if allow_bailout else 'FALSE',
        AllowMinerLimits='TRUE' if allow_miner_limits else 'FALSE',
        AllowWaitBounds='TRUE' if allow_wait_bounds else 'FALSE',
        AllowMinDiff='TRUE' if allow_min_diff else 'FALSE',
        Mut='"%s"' % (fix or mut),
    )
    return dict(mod='MiningMempool', spec='LiveSpec' if live else 'Spec', defs=defs, invs=invs, props=list(props), fix=fix)

CFGS = {
    'template_prioritise': cfg(max_tx_upd=13),
    'waitnext_counts_prio': cfg(max_tx_upd=10, allow_intr=False, fix='waitnext_uses_modfee', invs=SAFE + ['NoPrioritiseWaitNextBlindspot']),
    'waitnext_ignores_prio': cfg(max_tx_upd=8, allow_intr=False, invs=['NoPrioritiseWaitNextBlindspot']),
    'reorg_drops_prio': cfg(max_tx_upd=10, invs=['WReorgDropsConfirmedPrio']),
    'conflict_desc_delta': cfg(max_tx_upd=8, allow_pre_mp_prio=False, invs=['WConflictDescKeepsDelta']),
    'rbf_keeps_delta': cfg(max_tx_upd=8, invs=['WRbfReplacedKeepsDelta']),
    'misses_val_notify': cfg(max_tx_upd=8, mut='no_val_notify', invs=SAFE),
    'prio_kept_block': cfg(max_tx_upd=8, mut='keep_prio_on_block', invs=SAFE),
    'cpfp_prio_block': cfg(max_tx_upd=10, invs=['WCpfpPrioBlock']),
    'waitnext_wakes_child': cfg(max_tx_upd=8, invs=['WWaitNextWakesOnC2']),
    'waitnext_wakes_tip': cfg(max_tx_upd=10, invs=['WWaitNextWakesOnTip']),
    'reorg_truc_cluster': cfg(max_tx_upd=13, invs=['WReorgTruc3TxCluster']),
    'prio_blocks_rbf': cfg(max_tx_upd=8, invs=['WPrioBlocksRbf']),
    'deprio_resubmit_fails': cfg(max_tx_upd=8, invs=['WDeprioPoisonResubmit']),
    'competing_block_dup': cfg(max_tx_upd=8, invs=['WSubmitCompInconcDup']),
    'deprio_coinbase_only': cfg(max_tx_upd=8, invs=['WDeprioCoinbaseFallback']),
    'post_reorg_truc': cfg(max_tx_upd=15, invs=['WPostReorgTrucSubmit']),
    'conflict_delta_returns': cfg(max_tx_upd=13, allow_pre_mp_prio=False, invs=['WConflictDeltaReturns']),
    'parent_ignores_conflict': cfg(max_tx_upd=6, mut='p_ignores_alt', invs=SAFE),
    'submit_with_catcher': cfg(max_tx_upd=10, allow_intr=True, allow_pre_mp_prio=True, allow_catcher_steps=True, invs=SAFE),
    'submit_catcher_live': cfg(max_tx_upd=8, allow_intr=False, allow_pre_mp_prio=False, allow_catcher_steps=True, invs=SAFE, live=True, props=['SubmitBlockEventuallyFinishes']),
    'catcher_check_stalled': cfg(max_tx_upd=6, allow_intr=False, allow_pre_mp_prio=False, allow_catcher_steps=True, mut='vs_stall_checked', invs=SAFE, live=True, props=['SubmitBlockEventuallyFinishes']),
    'catcher_unreg_stalled': cfg(max_tx_upd=6, allow_intr=False, allow_pre_mp_prio=False, allow_catcher_steps=True, mut='vs_stall_unregister', invs=SAFE, live=True, props=['SubmitBlockEventuallyFinishes']),
    'catcher_left_registered': cfg(max_tx_upd=6, allow_intr=False, allow_pre_mp_prio=False, allow_catcher_steps=True, mut='vs_catcher_leak', invs=SAFE),
    'catcher_checks_block': cfg(max_tx_upd=6, allow_intr=False, allow_pre_mp_prio=False, allow_catcher_steps=True, invs=['WNoCatcherChecked']),
    'fee_bounds': cfg(max_tx_upd=6, allow_bounds=True, invs=SAFE),
    'rbf_relay_boundary': cfg(max_tx_upd=4, allow_intr=False, allow_bounds=True, invs=['WNoRbfRelayFail']),
    'min_feerate_chunk': cfg(max_tx_upd=4, allow_intr=False, allow_bounds=True, invs=['WNoMinFeerateChunk']),
    'tight_chunk_skipped': cfg(max_tx_upd=4, allow_intr=False, allow_bounds=True, invs=['WNoTightChunkSkip']),
    'sigop_weight_bounds': cfg(max_tx_upd=5, allow_intr=False, allow_sigop=True, allow_bounds=True, invs=SAFE),
    'adj_weight_skipped': cfg(max_tx_upd=3, allow_intr=False, allow_pre_mp_prio=False, allow_sigop=True, mut='adj_weight_in_limits', invs=SAFE),
    'bailout_work_bound': cfg(max_tx_upd=4, allow_intr=False, allow_pre_mp_prio=False, allow_sigop=True, allow_bailout=True, invs=SAFE),
    'no_bailout_scan': cfg(max_tx_upd=2, allow_intr=False, allow_pre_mp_prio=False, allow_sigop=True, allow_bailout=True, mut='no_bailout_break', invs=SAFE),
    'template_short_run': cfg(max_tx_upd=7, invs=[]),
    'fee_bounds_core': cfg(max_tx_upd=4, allow_intr=False, allow_bounds=True, invs=[]),
    'sigop_weight_core': cfg(max_tx_upd=3, allow_intr=False, allow_pre_mp_prio=False, allow_sigop=True, invs=[]),
    'adj_weight_limit_core': cfg(max_tx_upd=2, allow_intr=False, allow_pre_mp_prio=False, allow_sigop=True, mut='adj_weight_in_limits', invs=[]),
    'bailout_bound_core': cfg(max_tx_upd=1, allow_intr=False, allow_pre_mp_prio=False, allow_sigop=True, allow_bailout=True, invs=[]),
    'no_bailout_core': cfg(max_tx_upd=1, allow_intr=False, allow_pre_mp_prio=False, allow_sigop=True, allow_bailout=True, mut='no_bailout_break', invs=[]),
    'miner_limits_core': cfg(max_tx_upd=1, allow_intr=False, allow_pre_mp_prio=False, allow_sigop=True, allow_bailout=True, allow_miner_limits=True, invs=[]),
    'waitnext_bounds_core': cfg(max_tx_upd=1, allow_intr=False, allow_pre_mp_prio=False, allow_sigop=True, allow_wait_bounds=True, invs=[]),
    'waitnext_nomindiff_core': cfg(max_tx_upd=0, allow_intr=False, allow_pre_mp_prio=False, allow_wait_bounds=True, allow_min_diff=False, invs=[]),
    'waitnext_zerofee_deprio': cfg(max_tx_upd=5, allow_intr=False, allow_pre_mp_prio=False, allow_wait_bounds=True, invs=['WWaitNextZeroFeeDropsOnDeprio']),
    'waitnext_zerofee_core': cfg(max_tx_upd=4, allow_intr=False, allow_pre_mp_prio=True, allow_wait_bounds=True, invs=[]),
    'intent_limits_prio': cfg(max_tx_upd=6, allow_intr=True, allow_pre_mp_prio=True, allow_bounds=True, allow_sigop=True, allow_wait_bounds=True, invs=SAFE),
    'intent_miner_limits': cfg(max_tx_upd=4, allow_intr=False, allow_pre_mp_prio=True, allow_sigop=True, allow_bailout=True, allow_miner_limits=True, allow_wait_bounds=True, invs=SAFE),
    'template_prio_core': cfg(max_tx_upd=8, invs=[]),
    'waitnext_prio_core': cfg(max_tx_upd=5, mut='waitnext_uses_modfee', invs=[]),
    'prio_kept_core': cfg(max_tx_upd=8, mut='keep_prio_on_block', invs=[]),
    'conflict_clears_prio': cfg(max_tx_upd=6, mut='clear_delta_on_conflict', invs=[]),
    'rbf_clears_prio': cfg(max_tx_upd=6, mut='clear_delta_on_rbf', invs=[]),
    'prio_skips_txupdate': cfg(max_tx_upd=5, mut='prio_no_bump_txupd', invs=[]),
    'premempool_prio_counts': cfg(max_tx_upd=5, mut='pre_mp_bumps_txupd', invs=[]),
    'wait_ignores_interrupt': cfg(max_tx_upd=5, mut='ignore_interrupt_wait', invs=[]),
    'val_notify_core': cfg(max_tx_upd=5, mut='no_val_notify', invs=[]),
    'waitnext_misses_tip': cfg(max_tx_upd=5, mut='waitnext_misses_tip', invs=[]),
    'parent_ignores_core': cfg(max_tx_upd=6, mut='p_ignores_alt', invs=[]),
}

MAX = {
    'template_prioritise': 'MaxMempoolTxs,MaxTemplateTxs,MaxMinedTxs,MaxTxUpdates',
}

FIX = {n: c['fix'] for n, c in CFGS.items() if c.get('fix')}
cfgmeta.run(D, CFGS, kind={'waitnext_prio_core': 'fix_cal'},
              fix=FIX, mut=dict.fromkeys(FIX, ''))
