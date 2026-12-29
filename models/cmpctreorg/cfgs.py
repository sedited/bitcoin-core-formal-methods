import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE_BASE = [
    'MempoolBlockDisjoint',
    'ReorgDominance',
    'InFlightDataDisjoint',
    'FailedFallbackBenign',
    'MutatedCmpctNeverPoisons',
    'ExtraRingRescuesRbf',
    'InvalidAndDoubleFailPunished',
    'CompactBadExempt',
    'FastAnnounceMonotonic',
    'NewPowBeforeDiskWrite',
    'BlockSourceCleaned',
    'HbPromotionSound',
    'ComponentInvs',
]

INTENT = [
    'HonestCompactFlowSafe',
    'FallbackNotStranded',
    'WaitStateRequestsSent',
    'PartialStateCleanedOnAdvance',
]

SAFE = SAFE_BASE + INTENT

def cfg(with_bad=False, with_vs=False, mut='none', invs=SAFE, props=(), live=False):
    return dict(
        spec='LiveSpec' if live else 'Spec',
        defs=dict(
            WithBad='TRUE' if with_bad else 'FALSE',
            WithVs='TRUE' if with_vs else 'FALSE',
            Mut='"%s"' % mut,
        ),
        invs=invs,
        props=list(props),
    )

CFGS = {
    'cmpct_across_reorg': cfg(with_bad=False, invs=SAFE_BASE, props=['ComponentSteps']),
    'cmpct_intent_reorg': cfg(with_bad=False, props=['ComponentSteps']),
    'cmpct_intent_bad': cfg(with_bad=True, with_vs=True, props=['ComponentSteps']),
    'invalid_block_punishment': cfg(with_bad=True, props=['ComponentSteps']),
    'reorg_validation_signals': cfg(with_bad=False, with_vs=True, props=['ComponentSteps']),
    'reorg_vs_live': cfg(with_bad=False, with_vs=True, live=True, props=['BlockCheckedEventuallyCompletes']),
    'bad_vs_live': cfg(with_bad=True, with_vs=True, live=True, props=['BlockCheckedEventuallyCompletes']),
    'vs_checked_stalled': cfg(with_bad=False, with_vs=True, mut='vs_stall_checked', live=True, props=['BlockCheckedEventuallyCompletes']),
    'vs_bad_checked_dropped': cfg(with_bad=True, with_vs=True, mut='vs_drop_bad_checked', live=True, props=['BlockCheckedEventuallyCompletes']),
    'fast_announce_repeated': cfg(with_bad=False, with_vs=True, mut='vs_fast_announce_repeat'),
    'newpow_before_data': cfg(with_bad=False, with_vs=True, invs=['WNoVsNewPow']),
    'replaced_tx_unpooled': cfg(with_bad=False, mut='skip_extra_add'),
    'extra_capacity_one': cfg(with_bad=False, mut='extra_cap_1'),
    'extra_cleared_block': cfg(with_bad=False, mut='extra_clear_on_block'),
    'failed_init_punished': cfg(with_bad=False, mut='punish_init_failed'),
    'failed_fill_punished': cfg(with_bad=False, mut='punish_fill_failed'),
    'poison_malleated_cmpct': cfg(with_bad=False, mut='mut_poison_malleated_cmpct'),
    'invalid_cmpct_unpunished': cfg(with_bad=False, mut='skip_inv_punish'),
    'repeat_txn_unpunished': cfg(with_bad=False, mut='skip_null_punish'),
    'mutated_block_unpunished': cfg(with_bad=False, mut='skip_blk_mut_punish'),
    'bad_cmpct_punished': cfg(with_bad=True, mut='punish_cmpct_bad'),
    'invalid_block_unpunished': cfg(with_bad=True, mut='skip_blk_bad_punish'),
    'dirty_partial_block': cfg(with_bad=False, invs=['WNoBug1DirtyPb']),
    'equal_work_wasted': cfg(with_bad=False, invs=['WNoBug2EqWorkWaste']),
    'replaced_tx_rescued': cfg(with_bad=False, invs=['WNoRbfExtraRescue']),
    'extra_ring_eviction': cfg(with_bad=False, invs=['WNoExtraRingEvict']),
    'reorg_via_cmpct': cfg(with_bad=False, invs=['WNoCmpctReorg']),
    'disconnected_tx_restored': cfg(with_bad=False, invs=['WNoDiscARestore']),
    'bad_cmpct_kept': cfg(with_bad=True, invs=['WNoBadCmpctExempt']),
    'bad_block_disconnect': cfg(with_bad=True, invs=['WNoBadBlkPunish']),
    'extra_after_reorg': cfg(with_bad=False, invs=['WNoExtraAfterReorg']),
    'unsol_cmpct_header': cfg(with_bad=False, invs=['WNoCmpctUnsolHdr']),
    'dirty_invalid_blocktxn': cfg(with_bad=False, invs=['WNoDirtyPbInv']),
    'orphan_survives_ring': cfg(with_bad=False, invs=['WNoSnapshotSurvivesRingEvict']),
    'cmpct_reorg_core': cfg(with_bad=False, invs=[]),
    'cmpct_intent_core': cfg(with_bad=False, invs=INTENT),
    'block_punishment_core': cfg(with_bad=True, invs=[]),
    'replaced_tx_core': cfg(with_bad=False, mut='skip_extra_add', invs=[]),
    'extra_capacity_core': cfg(with_bad=False, mut='extra_cap_1', invs=[]),
    'extra_cleared_core': cfg(with_bad=False, mut='extra_clear_on_block', invs=[]),
    'failed_init_core': cfg(with_bad=False, mut='punish_init_failed', invs=[]),
    'failed_fill_core': cfg(with_bad=False, mut='punish_fill_failed', invs=[]),
    'poison_malleated_core': cfg(with_bad=False, mut='mut_poison_malleated_cmpct', invs=[]),
    'invalid_cmpct_core': cfg(with_bad=False, mut='skip_inv_punish', invs=[]),
    'repeat_txn_core': cfg(with_bad=False, mut='skip_null_punish', invs=[]),
    'mutated_block_core': cfg(with_bad=False, mut='skip_blk_mut_punish', invs=[]),
    'failed_init_clears': cfg(with_bad=False, mut='fix_init_failed_clear', invs=[]),
    'equal_work_requests': cfg(with_bad=False, mut='fix_eq_work_hdr', invs=[]),
    'bad_cmpct_core': cfg(with_bad=True, mut='punish_cmpct_bad', invs=[]),
    'invalid_block_core': cfg(with_bad=True, mut='skip_blk_bad_punish', invs=[]),
}

cfgmeta.run(D, CFGS, mod='CmpctReorg', kind={'equal_work_requests': 'fix_cal', 'failed_init_clears': 'fix_cal'})
