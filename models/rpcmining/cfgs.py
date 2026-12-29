import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'ComponentInvs',
    'CoinbaseValueExcludesVirtualDelta',
    'TemplateMatchesActiveTip',
    'SegwitRuleEnforced',
    'PriorityAffectsSelectionNotPayout',
    'ConfirmedDeltaCleared',
    'SubmitInvalidPreservesChain',
    'CacheInvalidatedOnTipOrMempoolChange',
    'MiningInfoConsistent',
]

def cfg(mode='template', mut='none', fix=None, invs=SAFE, link=False, spec='Spec', props=()):
    defs = dict(
        Mode='"%s"' % mode,
        Mut='"%s"' % (fix or mut),
    )
    if link:
        return dict(defs=defs, invs=invs, mod='RpcMiningLink', spec='LinkSpec', props=[], fix=fix)
    return dict(defs=defs, invs=invs, mod='RpcMining', spec=spec, props=list(props), fix=fix)

CFGS = {
    'template_rpc_safe': cfg(mode='template'),
    'prio_rpc_safe': cfg(mode='prio'),
    'submit_rpc_safe': cfg(mode='submit'),
    'template_tip_live': cfg(mode='template', spec='LiveSpec', props=['TemplateEventuallyMatchesTip']),
    'mempool_refresh_live': cfg(mode='template', spec='LiveSpec', props=['MempoolUpdateEventuallyReflected']),
    'gbt_rebuild_stalls_live': cfg(mode='template', mut='stall_gbt_rebuild', spec='LiveSpec', props=['TemplateEventuallyMatchesTip']),
    'cache_age_stalls_live': cfg(mode='template', mut='stall_cache_age', spec='LiveSpec', props=['MempoolUpdateEventuallyReflected']),
    'gbt_stale_gap': cfg(mode='template', invs=['PrioImmediateVisibility']),
    'gbt_stale_fixed': cfg(mode='template', fix='fix_no_stale_cache', invs=SAFE + ['PrioImmediateVisibility']),
    'cb_adds_delta': cfg(mode='prio', mut='cb_adds_delta'),
    'ignore_segwit_rule': cfg(mode='template', mut='ignore_segwit_rule'),
    'stale_tip_cache': cfg(mode='template', mut='stale_tip_cache'),
    'ignore_prio_selection': cfg(mode='prio', mut='ignore_prio_selection'),
    'keep_delta_on_mine': cfg(mode='template', mut='keep_delta_on_mine'),
    'proposal_mutates_tip': cfg(mode='submit', mut='proposal_mutates_tip'),
    'bad_blk_advances_tip': cfg(mode='submit', mut='bad_blk_advances_tip'),
    'reach_prio_order_flip': cfg(mode='prio', invs=['WNoPrioOrderFlip']),
    'reach_neg_prio_suppress': cfg(mode='prio', invs=['WNoNegPrioSuppress']),
    'reach_pre_mp_rescue': cfg(mode='template', invs=['WNoPreMpPrioRescue']),
    'reach_stale_inconc': cfg(mode='submit', invs=['WNoStaleSubmitInconc']),
    'reach_prop_dup_inconc': cfg(mode='submit', invs=['WNoProposalDupInconc']),
    'reach_header_then_block': cfg(mode='submit', invs=['WNoHeaderThenBlock']),
    'template_rpc_core': cfg(mode='template', invs=[], link=True),
    'prio_rpc_core': cfg(mode='prio', invs=[], link=True),
    'submit_rpc_core': cfg(mode='submit', invs=[], link=True),
    'cb_adds_delta_core': cfg(mode='prio', mut='cb_adds_delta', invs=[], link=True),
    'ignore_segwit_core': cfg(mode='template', mut='ignore_segwit_rule', invs=[], link=True),
    'stale_tip_cache_core': cfg(mode='template', mut='stale_tip_cache', invs=[], link=True),
    'ignore_prio_sel_core': cfg(mode='prio', mut='ignore_prio_selection', invs=[], link=True),
    'keep_delta_mine_core': cfg(mode='template', mut='keep_delta_on_mine', invs=[], link=True),
    'proposal_mut_core': cfg(mode='submit', mut='proposal_mutates_tip', invs=[], link=True),
    'bad_blk_adv_core': cfg(mode='submit', mut='bad_blk_advances_tip', invs=[], link=True),
    'gbt_stale_fix_core': cfg(mode='template', mut='fix_no_stale_cache', invs=[], link=True),
}

FIX = {n: c['fix'] for n, c in CFGS.items() if c.get('fix')}
cfgmeta.run(D, CFGS, mod='RpcMining', kind={'gbt_stale_fix_core': 'fix_cal'},
              fix=FIX, mut=dict.fromkeys(FIX, ''))
