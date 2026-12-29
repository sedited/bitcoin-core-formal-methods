import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'ComponentInvs',
    'ConfirmedNotInMempool',
    'MempoolOrphanDisjoint',
    'DrainedConfirmedCleaned',
    'SignalQueueBound',
]

LIVE_PROPS = [
    'BlockDiscClearsConf',
    'ConfirmedClearedFromTxReq',
    'MempoolClearedFromTxReq',
    'WorksetResolves',
]


def cfg(scenario, mut='none', invs=SAFE, props=(), mode='spec'):
    return dict(
        defs=dict(
            Scenario='"%s"' % scenario,
            Mut='"%s"' % mut,
        ),
        invs=list(invs),
        props=list(props),
        mode=mode,
    )


CFGS = {
    'async_race_base': cfg('async_race', props=['ComponentSteps', 'TipChangeClearsRejects', 'NoGetDataAlreadyHave']),
    'reorg_workset_base': cfg('reorg_workset', props=['ComponentSteps', 'TipChangeClearsRejects', 'NoGetDataAlreadyHave']),
    'pkg_reorg_base': cfg('pkg_reorg', props=['ComponentSteps', 'TipChangeClearsRejects', 'NoGetDataAlreadyHave']),
    'async_stale_conf_bug': cfg('async_race', invs=['NoStaleConfirmedFilter']),
    'async_orphan_strand_bug': cfg('async_race', invs=[], props=['OrphanAddRequestsParent']),
    'naive_conf_fix_bug': cfg('async_race', mut='fix_sync_clear_conf', invs=['NoStaleConfirmedFilter']),
    'reorg_workset_bug': cfg('reorg_workset', invs=['NoStrandedResurrectedOrphan']),
    'reorg_workset_bug_live': cfg('reorg_workset', invs=[], props=['ResurrectedOrphanResolves'], mode='live'),
    'async_race_fixed': cfg('async_race', mut='fix_sync_conf_filter', invs=SAFE + ['NoStaleConfirmedFilter'], props=['ComponentSteps', 'TipChangeClearsRejects', 'OrphanAddRequestsParent', 'NoGetDataAlreadyHave']),
    'reorg_workset_fixed': cfg('reorg_workset', mut='fix_reorg_workset', invs=SAFE + ['NoStrandedResurrectedOrphan'], props=['ComponentSteps', 'TipChangeClearsRejects', 'NoGetDataAlreadyHave']),
    'reorg_workset_fixed_live': cfg('reorg_workset', mut='fix_reorg_workset', invs=SAFE + ['NoStrandedResurrectedOrphan'], props=LIVE_PROPS + ['SignalsDrain', 'ResurrectedOrphanResolves'], mode='live'),
    'async_race_live': cfg('async_race', invs=SAFE, props=LIVE_PROPS, mode='live'),
    'pkg_reorg_live': cfg('pkg_reorg', invs=SAFE, props=LIVE_PROPS, mode='live'),
    'blk_forget_live_mut': cfg('async_race', mut='skip_forget_on_block', invs=[], props=['ConfirmedClearedFromTxReq'], mode='live'),
    'orphan_proc_skipped_live': cfg('async_race', mut='skip_process_orphan', invs=[], props=['WorksetResolves'], mode='live'),
    'disc_conf_live_mut': cfg('async_race', mut='skip_clear_conf_on_disc', invs=[], props=['BlockDiscClearsConf'], mode='live'),
    'getreq_forget_skipped': cfg('pkg_reorg', mut='skip_getreq_forget', invs=[], props=['NoGetDataAlreadyHave']),
    'tip_reject_not_cleared': cfg('async_race', mut='skip_tip_clear_rej', invs=[], props=['TipChangeClearsRejects']),
    'block_forget_skipped': cfg('async_race', mut='skip_forget_on_block', invs=['DrainedConfirmedCleaned']),
    'reach_orphan_stranded': cfg('async_race', invs=['WNoStrandedOrphanAfterDrain']),
    'reach_tip_clears_reject': cfg('async_race', invs=['WNoTipUnblocksTxA']),
    'reach_1p1c_accepted': cfg('pkg_reorg', invs=['WNo1P1CAccepted']),
    'reach_deep_inval': cfg('pkg_reorg', invs=['WNoDeepInvalClearsAll']),
    'async_race_core': cfg('async_race', invs=[], mode='link'),
    'reorg_workset_core': cfg('reorg_workset', invs=[], mode='link'),
    'pkg_reorg_core': cfg('pkg_reorg', invs=[], mode='link'),
    'sync_conf_fix_core': cfg('async_race', mut='fix_sync_conf_filter', invs=[], mode='link'),
    'reorg_workset_fix_core': cfg('reorg_workset', mut='fix_reorg_workset', invs=[], mode='link'),
    'tip_rej_kept_core': cfg('async_race', mut='skip_tip_clear_rej', invs=[], mode='link'),
    'disc_conf_kept_core': cfg('async_race', mut='skip_clear_conf_on_disc', invs=[], mode='link'),
    'blk_forget_skip_core': cfg('async_race', mut='skip_forget_on_block', invs=[], mode='link'),
    'getreq_forget_core': cfg('pkg_reorg', mut='skip_getreq_forget', invs=[], mode='link'),
    'deep_inval_keep_core': cfg('pkg_reorg', mut='skip_deep_inval_drop', invs=[], mode='link'),
}


def emit(name, c):
    cfgmeta.emit_mc(
        D, name, 'ReorgTxRelayLink' if c['mode'] == 'link' else 'ReorgTxRelay', c['defs'],
        spec={'spec': 'Spec', 'live': 'LiveSpec', 'link': 'LinkSpec'}[c['mode']],
        invs=c['invs'], props=c['props'],
    )


cfgmeta.run(D, CFGS, emit)
