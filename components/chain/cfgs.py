import sys
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')
MASTER = dict(FMWCUnlinkOn=True, PruneCandOn=True, InvHighpowOn=True, InvCleanupOn=True, PreciousEraseOn=True,
              PruneKeepUnlinkedOn=False, ReReceiveEraseOn=False, KeepSeqOn=False, InvArrivalsOn=True,
              RpcDuringInvOn=True, FreeOrderOn=True, PruneBelowCoinsOn=False, SkipF8On=False,
              PruneAfterCoinsOn=False, RollbackFailedOn=False, Fix36735On=False)
SAFEPRUNE = dict(PruneBelowCoinsOn=True)
NOF8 = dict(SkipF8On=True)
KEEPSEQ = dict(KeepSeqOn=True)
PRUNEAFTER = dict(PruneAfterCoinsOn=True)
ROLLBACK = dict(RollbackFailedOn=True)
FIX36149 = dict(PruneKeepUnlinkedOn=True, ReReceiveEraseOn=True)
QUIET = dict(InvArrivalsOn=False)
QUIET2 = dict(InvArrivalsOn=False, RpcDuringInvOn=False)
INV = ['CBI_ChainTx', 'CBI_SeqUnprocessed', 'CBI_FailedClosed', 'CBI_BestHeader', 'CBI_Levels', 'CBI_CandRequired',
       'CBI_CandForbidden', 'CBI_Unlinked', 'CBI_UnlinkedPruned', 'CBI_NotPruned', 'ChainValid', 'QuietSettled',
       'NoFlags']
FEATURES = ('FMWCUnlinkOn', 'PruneCandOn', 'InvHighpowOn', 'InvCleanupOn', 'PreciousEraseOn')
TREES = {'A': 6, 'B': 5, 'C': 6, 'D': 8, 'E': 6, 'F': 7, 'H': 3, 'I': 4, 'J': 3, 'K': 4, 'S': 7}

def cfg(tree, bad=(), early=(), keep=1, prune=0, inv=0, recon=0, prec=0, restart=0, syserr=0, sw=None,
        live=False, drop=(), mut='none', invs=None, link=False, ref=False, props=(), ferr=0, sites=(),
        crash=False, corrupt=False, tipfail=False, prune_mode=None,
        vb_sig=(), vb_per=1, vb_thr=1, vb_to=10, sf_viol=(), mut_blks=(), inv_blks=()):
    return dict(tree=tree, bad=bad, early=early, keep=keep, prune=prune, inv=inv, recon=recon, prec=prec,
                restart=restart, syserr=syserr, sw=sw or {}, live=live, drop=drop, mut=mut, invs=invs, link=link,
                ref=ref, props=list(props), ferr=ferr, sites=list(sites), crash=crash, corrupt=corrupt,
                tipfail=tipfail, prune_mode=prune_mode, vb_sig=vb_sig, vb_per=vb_per, vb_thr=vb_thr,
                vb_to=vb_to, sf_viol=sf_viol, mut_blks=mut_blks, inv_blks=inv_blks)

def off(c):
    return [k for k in FEATURES if not c['sw'].get(k, True)]

ROUNDS = {
    'r1': {
        'plain_sync': cfg('A'), 'bad4': cfg('A', bad=[4]),
        'prune_side_fork': cfg('C', prune=1), 'prune_heavy': cfg('B', prune=1),
        'sidefork_pr36149': cfg('C', prune=1, sw=FIX36149), 'heavy_pr36149': cfg('B', prune=1, sw=FIX36149),
        'invalidate': cfg('A', inv=1, drop=['CBI_BestHeader']), 'invalidate_quiet': cfg('A', inv=1, sw=QUIET),
        'reconsider': cfg('A', inv=1, recon=1, sw=QUIET2), 'precious_x2': cfg('A', prec=2),
        'bad4_recon_prec': cfg('A', bad=[4], inv=1, recon=1, prec=1, sw=QUIET2),
        'inv_sidefork_pr36149': cfg('C', prune=1, inv=1, sw=dict(QUIET, **FIX36149)),
        'invsidefork_noqs_pr36149': cfg('C', prune=1, inv=1, sw=dict(QUIET, **FIX36149), drop=['QuietSettled']),
        'inv_quiet_nocleanup': cfg('A', inv=1, sw=dict(QUIET, InvCleanupOn=False)),
        'inv_quiet_nohighpow': cfg('A', inv=1, sw=dict(QUIET, InvHighpowOn=False)),
        'sidefork_nofmwcunlink': cfg('C', prune=1, sw=dict(FIX36149, FMWCUnlinkOn=False)),
        'no_prunecand': cfg('A', sw=dict(PruneCandOn=False)),
        'precious_noerase': cfg('A', prec=1, sw=dict(PreciousEraseOn=False)),
    },
    'r2': dict(
        bad1=cfg('A', bad=[1]), bad2=cfg('A', bad=[2]), bad3=cfg('A', bad=[3]), bad5=cfg('A', bad=[5]),
        early1=cfg('A', early=[1]), early2=cfg('A', early=[2]), early3=cfg('A', early=[3]),
        early4=cfg('A', early=[4]), early5=cfg('A', early=[5]),
        bad2_early4=cfg('A', bad=[2], early=[4]), bad1_bad4=cfg('A', bad=[1, 4]),
        early1_early4=cfg('A', early=[1, 4]), bad4_early5=cfg('A', bad=[4], early=[5]),
        b4e2_recon_prec=cfg('A', bad=[4], early=[2], inv=1, recon=1, prec=1, sw=QUIET2),
        b1e5_recon_prec=cfg('A', bad=[1], early=[5], inv=1, recon=1, prec=1, sw=QUIET2),
        bad5_sidefork_pr36149=cfg('C', bad=[5], prune=1, sw=FIX36149),
        early5_sidefork_pr36149=cfg('C', early=[5], prune=1, sw=FIX36149),
        b4recon_sidefork_pr36149=cfg('C', bad=[4], prune=1, inv=1, recon=1, sw=dict(QUIET2, **FIX36149)),
    ),
    'r3': {
        'restart': cfg('A', restart=1),
        'b4e2_restart': cfg('A', bad=[4], early=[2], restart=1),
        'sidefork_restart': cfg('C', prune=1, restart=1),
        'sidefork_rs_pr36149': cfg('C', prune=1, restart=1, sw=FIX36149),
        'heavy_rs_pr36149': cfg('B', prune=1, restart=1, sw=FIX36149),
        'recon_restart': cfg('A', inv=1, recon=1, restart=1, sw=QUIET2),
        'precious_restart': cfg('A', prec=2, restart=1),
        'bad4_syserr': cfg('A', bad=[4], syserr=1),
        'restart_syserr': cfg('A', syserr=1, restart=1),
        'inv_restart_syserr': cfg('A', inv=1, syserr=1, restart=1, sw=QUIET2),
        'invsidefork_rs_pr36149': cfg('C', prune=1, inv=1, restart=1, sw=dict(QUIET2, **FIX36149), drop=['NoFlags']),
        'b4e2recon_sansfc': cfg('A', bad=[4], early=[2], inv=1, recon=1, drop=['CBI_FailedClosed']),
        'b5inv_sansfc': cfg('A', bad=[5], inv=1, drop=['CBI_FailedClosed']),
        'three_branch': cfg('D'),
        'b5e2_branch3': cfg('D', bad=[5], early=[2]),
        'recinv2prec_branch3': cfg('D', inv=2, recon=1, prec=1, sw=QUIET2),
        'recon_inv2_wt3': cfg('F', inv=2, recon=1, sw=QUIET2),
        'prunex2_branch3_pr36149': cfg('D', prune=2, sw=FIX36149),
        'all_bad4_pr36149': cfg('A', bad=[4], prune=1, inv=2, recon=2, prec=2, restart=1, syserr=1,
                             sw=dict(QUIET2, **FIX36149), drop=['NoFlags']),
    },
    'f5fix': {
        'inv_sidefork_seq': cfg('C', prune=1, inv=1, sw=dict(QUIET, **FIX36149, **KEEPSEQ)),
        'b4recprec_prune_seq': cfg('A', bad=[4], prune=1, inv=1, recon=1, prec=1, sw=dict(QUIET2, **FIX36149, **KEEPSEQ)),
        'heavy_seq': cfg('B', prune=1, sw=dict(FIX36149, **KEEPSEQ)),
        'sidefork_rs_seq': cfg('C', prune=1, restart=1, sw=dict(FIX36149, **KEEPSEQ)),
        'prunex2_branch3_seq': cfg('D', prune=2, sw=dict(FIX36149, **KEEPSEQ)),
        'heavy_keepseq_only': cfg('B', prune=1, sw=KEEPSEQ),
        'invsidefork_keepseq_only': cfg('C', prune=1, inv=1, sw=dict(QUIET, **KEEPSEQ)),
    },
    'live': {
        'live': cfg('A', live=True),
        'b4e2_live': cfg('A', bad=[4], early=[2], live=True),
        'recon_live': cfg('A', inv=1, recon=1, sw=QUIET2, live=True),
        'precious_live': cfg('A', prec=2, live=True),
        'restart_syserr_live': cfg('A', syserr=1, restart=1, live=True),
        'b4_recon_live': cfg('A', bad=[4], inv=1, recon=1, live=True, drop=['CBI_BestHeader']),
    },
    'live2': {
        'b4recon_live_sansfcbh': cfg('A', bad=[4], inv=1, recon=1, live=True, drop=['CBI_FailedClosed', 'CBI_BestHeader']),
        'b5inv_branch3_live': cfg('D', bad=[5], inv=1, sw=QUIET2, live=True),
    },
    'live3': {
        'b4recon_live_sansfcbhcr': cfg('A', bad=[4], inv=1, recon=1, live=True,
                        drop=['CBI_FailedClosed', 'CBI_BestHeader', 'CBI_CandRequired']),
    },
}

ROUNDS['n2crash'] = {
    'prune_restart': cfg('A', prune=1, restart=1),
    'prune_safe': cfg('A', prune=1, restart=1, sw=SAFEPRUNE),
    'sidefork_safe_pr36149': cfg('C', prune=1, restart=1, sw=dict(FIX36149, **SAFEPRUNE)),
    'inv_prune_safe': cfg('A', inv=1, prune=1, restart=1, sw=dict(QUIET2, **SAFEPRUNE)),
    'b4e2_prune_safe': cfg('A', bad=[4], early=[2], prune=1, restart=1, sw=SAFEPRUNE),
    'prune_syserr_safe': cfg('A', syserr=1, prune=1, restart=1, sw=SAFEPRUNE),
    'restart_x2': cfg('A', restart=2),
}
ROUNDS['n3varied'] = {
    'weighted': cfg('E'), 'weighted3': cfg('F'),
    'b4e1_weighted': cfg('E', bad=[4], early=[1]), 'b5e6_weighted3': cfg('F', bad=[5], early=[6]),
    'recon_prec_weighted': cfg('E', inv=1, recon=1, prec=1, sw=QUIET2),
    'recon_prec_weighted3': cfg('F', inv=1, recon=1, prec=1, sw=QUIET2),
    'recon_weighted3': cfg('F', inv=1, recon=1, sw=QUIET2),
    'inv_prec_weighted3': cfg('F', inv=1, prec=1, sw=QUIET2),
    'precious_weighted': cfg('E', prec=2), 'precious_weighted3': cfg('F', prec=2),
    'prunewt_safe_pr36149': cfg('E', prune=1, restart=1, sw=dict(FIX36149, **SAFEPRUNE)),
    'prunex2_wt3_pr36149': cfg('F', prune=2, sw=FIX36149),
    'b5recon_wt_sansfcbhcr': cfg('E', bad=[5], inv=1, recon=1, drop=['CBI_FailedClosed', 'CBI_BestHeader', 'CBI_CandRequired']),
    'b4recon_weighted_live': cfg('E', bad=[4], inv=1, recon=1, sw=QUIET2, live=True),
}
SWEEP = {'plain_sync_seq': 'plain_sync', 'bad4_seq': 'bad4', 'sidefork_seq': 'prune_side_fork', 'invalidate_seq': 'invalidate',
         'inv_quiet_seq': 'invalidate_quiet', 'reconsider_seq': 'reconsider', 'precious_seq': 'precious_x2',
         'b4recprec_seq': 'bad4_recon_prec', 'invsidefork_noqs_seq': 'invsidefork_noqs_pr36149', 'bad1_seq': 'bad1',
         'bad2_seq': 'bad2', 'bad3_seq': 'bad3', 'bad5_seq': 'bad5',
         'early1_seq': 'early1', 'early2_seq': 'early2', 'early3_seq': 'early3', 'early4_seq': 'early4',
         'early5_seq': 'early5', 'bad2_early4_seq': 'bad2_early4', 'bad1_bad4_seq': 'bad1_bad4',
         'early1_early4_seq': 'early1_early4', 'bad4_early5_seq': 'bad4_early5', 'b4e2_recprec_seq': 'b4e2_recon_prec',
         'b1e5_recprec_seq': 'b1e5_recon_prec', 'bad5_sidefork_seq': 'bad5_sidefork_pr36149',
         'early5_sidefork_seq': 'early5_sidefork_pr36149', 'b4recon_sidefork_seq': 'b4recon_sidefork_pr36149',
         'restart_seq': 'restart', 'b4e2_restart_seq': 'b4e2_restart', 'sidefork_seq_safe': 'sidefork_restart',
         'heavy_seq_safe': 'heavy_rs_pr36149', 'recon_restart_seq': 'recon_restart', 'precious_rs_seq': 'precious_restart',
         'bad4_syserr_seq': 'bad4_syserr', 'restart_syserr_seq': 'restart_syserr', 'invrs_syserr_seq': 'inv_restart_syserr',
         'invsidefork_seq_safe': 'invsidefork_rs_pr36149', 'b4e2recon_sansfc_seq': 'b4e2recon_sansfc',
         'b5inv_sansfc_seq': 'b5inv_sansfc', 'branch3_seq': 'three_branch', 'b5e2_branch3_seq': 'b5e2_branch3',
         'recinv2prec_branch3_seq': 'recinv2prec_branch3', 'recinv2_wt3_seq': 'recon_inv2_wt3', 'all_bad4_seqsafe': 'all_bad4_pr36149'}
R123 = dict(ROUNDS['r1'], **ROUNDS['r2'], **ROUNDS['r3'])
ROUNDS['n4sweep'] = {}
for name, b in SWEEP.items():
    c = R123[b]
    sw = dict(c['sw'], **FIX36149, **KEEPSEQ)
    drop = c['drop']
    if c['prune'] and c['restart']:
        sw.update(SAFEPRUNE)
        drop = [d for d in drop if d != 'NoFlags']
    ROUNDS['n4sweep'][name] = dict(c, sw=sw, drop=drop)
ROUNDS['n5big'] = {
    'prunex2_br3_seqsafe': cfg('D', prune=2, restart=1, sw=dict(FIX36149, **KEEPSEQ, **SAFEPRUNE)),
    'recprecrs_wt3_nof8': cfg('F', inv=1, recon=1, prec=1, restart=1, sw=dict(QUIET2, **NOF8)),
    'prunewt_seq_safe': dict(ROUNDS['n3varied']['prunewt_safe_pr36149'], sw=dict(ROUNDS['n3varied']['prunewt_safe_pr36149']['sw'], **KEEPSEQ)),
}
ROUNDS['n6huge'] = {
    'allb4_seqsafe_nof8': cfg('A', bad=[4], prune=1, inv=2, recon=2, prec=2, restart=1, syserr=1,
                              sw=dict(QUIET2, **FIX36149, **KEEPSEQ, **SAFEPRUNE, **NOF8)),
    'allb5e6_wt3_nof8': cfg('F', bad=[5], early=[6], prune=1, inv=1, recon=1, prec=1, restart=1, syserr=1,
                              sw=dict(QUIET2, **FIX36149, **KEEPSEQ, **SAFEPRUNE, **NOF8)),
    'allb5_branch3_nof8': cfg('D', bad=[5], prune=2, inv=1, recon=1, prec=1, restart=1,
                              sw=dict(QUIET2, **FIX36149, **KEEPSEQ, **SAFEPRUNE, **NOF8)),
}

PATCHED = dict(PRUNEAFTER, **ROLLBACK)
PP = dict(FIX36149, **KEEPSEQ, **PATCHED)
ROUNDS['p1'] = {
    'recon_rs_f7f8': cfg('A', inv=1, recon=1, restart=1, sw=dict(QUIET2, **PATCHED)),
    'invrs_syserr_f7f8': cfg('A', inv=1, syserr=1, restart=1, sw=dict(QUIET2, **PATCHED)),
    'invprune_seq_f7f8': cfg('A', inv=1, prune=1, restart=1, sw=dict(QUIET2, **PP)),
    'invsidefork_seq_f7f8': cfg('C', prune=1, inv=1, restart=1, sw=dict(QUIET2, **PP)),
    'prune_seq_f7f8': cfg('A', prune=1, restart=1, sw=PP),
    'sidefork_seq_f7f8': cfg('C', prune=1, restart=1, sw=PP),
    'heavy_seq_f7f8': cfg('B', prune=1, restart=1, sw=PP),
    'prunewt_seq_f7f8': cfg('E', prune=1, restart=1, sw=PP),
    'b4e2prune_seq_f7f8': cfg('A', bad=[4], early=[2], prune=1, restart=1, sw=PP),
    'prunesyserr_seq_f7f8': cfg('A', syserr=1, prune=1, restart=1, sw=PP),
    'all_bad4_f7f8': cfg('A', bad=[4], prune=1, inv=2, recon=2, prec=2, restart=1, syserr=1, sw=dict(QUIET2, **PP)),
}
ROUNDS['p1cal'] = {
    'recon_rs_pruneafter': cfg('A', inv=1, recon=1, restart=1, sw=dict(QUIET2, **PRUNEAFTER)),
    'prune_seq_rollback': cfg('A', prune=1, restart=1, sw=dict(FIX36149, **KEEPSEQ, **ROLLBACK)),
}

ROUNDS['cal'] = {
    'renumber_on_data': cfg('A', mut='seq', invs=['CBI_SeqUnprocessed']),
    'early_script_level': cfg('A', mut='levels', invs=['CBI_Levels']),
    'chaintx_no_cascade': cfg('A', mut='ctc', invs=['CBI_ChainTx']),
    'unlinked_untracked': cfg('A', mut='unl', invs=['CBI_Unlinked']),
    'best_header_stale': cfg('A', mut='bh', invs=['CBI_BestHeader']),
    'bad1_failed_nodesc': cfg('A', bad=[1], mut='faildesc', invs=['CBI_FailedClosed']),
    'tip_moves_bad': cfg('A', bad=[4], mut='connectbad', invs=['ChainValid']),
    'no_activation_guard': cfg('A', mut='noabc', invs=['QuietSettled']),
    'prunedflag_unset': cfg('C', prune=1, mut='notpruned', invs=['CBI_NotPruned']),
    'live_activation_loop': cfg('A', live=True, mut='loop', invs=[]),
    'inv_idle_nocleanup': cfg('A', inv=1, sw=dict(InvCleanupOn=False), invs=['CBI_CandRequiredIdle']),
    'inv_idle_cands': cfg('A', inv=1, invs=['CBI_CandRequiredIdle']),
    'sibling_tie_reorders': cfg('H', restart=1, mut='loadtie', invs=[], props=['RestartKeepsTip']),
    'siblings_keep_tip': cfg('H', restart=1, props=['RestartKeepsTip']),
    'recon_cand_cover': cfg('A', inv=1, recon=1, sw=QUIET2, invs=INV + ['CandidatesCoverBestValid']),
    'recon_no_cand_anc': cfg('A', inv=1, recon=1, sw=QUIET2, mut='reconanc', invs=['CandidatesCoverBestValid']),
    'mutated_poisons_bug': cfg('A', sw=dict(MutatedOn=True), mut_blks=[1, 4], mut='MutPoisonOnMutated', invs=['MutatedNeverPoisons']),
}
ROUNDS['sfmut'] = {
    'softfork_boundary_fork': cfg('S', inv=1, recon=1, prec=1, restart=1, sw=dict(QUIET2, **NOF8, SoftForkOn=True),
                                  vb_sig=[1], sf_viol=[3, 6], invs=INV + ['SoftForkForkConsistency'],
                                  props=['ComponentSteps']),
    'mutated_nonpoison': cfg('A', inv=1, recon=1, prec=1, restart=1, sw=dict(QUIET2, **NOF8, MutatedOn=True),
                             mut_blks=[1, 4], invs=INV + ['MutatedNeverPoisons'], props=['ComponentSteps']),
}
SAFEFIX = dict(FIX36149, **KEEPSEQ, **SAFEPRUNE)
ST = dict(ferr=1, sites=['state'])
ROUNDS['fail'] = {
    'flushfail_writes_index': cfg('J', restart=1, mut='b11', invs=['DurableRefs'], **ST),
    'restart_flush_fail': cfg('J', restart=1, invs=INV + ['DurableRefs'], **ST),
    'flush_fail_siblings': cfg('H', restart=1, invs=INV + ['DurableRefs'], **ST),
    'prune_flushfail_seqsafe': cfg('J', restart=1, prune=1, sw=SAFEFIX, invs=INV + ['DurableRefs'], **ST),
    'flush_fail_switch': cfg('J', restart=1, ferr=1, sites=['switch'], invs=['DurableRefs']),
    'flushfail_prune_unlinked': cfg('J', restart=1, prune=1, invs=[], props=['PrunedUnlinked'], **ST),
    'prune_flushfail_pr36735': cfg('J', restart=1, prune=1, sw=dict(SAFEFIX, Fix36735On=True), invs=INV + ['DurableRefs'],
                        props=['PrunedUnlinked'], **ST),
}
ROUNDS['reach'] = {
    'reorg': cfg('A', invs=['Reach_Reorg']),
    'candidate_tie': cfg('A', invs=['Reach_CandTie']),
    'unlinked_block': cfg('A', invs=['Reach_Unlinked']),
    'bad_block_found': cfg('A', bad=[4], early=[2], invs=['Reach_BadFound']),
    'pruned_candidate': cfg('C', prune=1, sw=FIX36149, invs=['Reach_PrunedCand']),
    'find_missing_pruned': cfg('C', prune=1, sw=FIX36149, invs=['Reach_FindMissing']),
    'invalidate_disconnects': cfg('A', inv=1, sw=QUIET, invs=['Reach_InvDisc']),
    'quiet_after_invalidate': cfg('A', inv=1, sw=QUIET, invs=['Reach_QuietAfterInv']),
    'reconsider_restores': cfg('A', inv=1, recon=1, sw=QUIET2, invs=['Reach_ReconRestored']),
    'recon_cand_reorg': cfg('A', inv=1, recon=1, sw=QUIET2, invs=['Reach_ReconReorg']),
    'precious_switch': cfg('A', prec=2, invs=['Reach_PrecSwitch']),
    'flush_marker_set': cfg('A', restart=1, invs=['Reach_Marker']),
    'quiet_after_restart': cfg('A', restart=1, invs=['Reach_QuietAfterRestart']),
    'node_halted': cfg('A', syserr=1, invs=['Reach_Halted']),
    'pruned_above_coins': cfg('A', prune=1, restart=1, invs=['Reach_PrunedAboveCoins']),
    'softfork_split_reach': cfg('S', sw=dict(SoftForkOn=True), vb_sig=[1], sf_viol=[3, 6], invs=['Reach_SoftForkSplit']),
    'mutated_honest_reach': cfg('A', sw=dict(MutatedOn=True), mut_blks=[1, 4], invs=['Reach_MutatedThenHonest']),
}
ROUNDS['ref'] = {
    'b4e2_recprec_refined': cfg('A', bad=[4], early=[2], inv=1, recon=1, prec=1, sw=QUIET2, ref=True,
                               invs=['RefTypeOK', 'RefFailedClosed', 'RefTipValid', 'RefQuiesceSettled', 'RefHelpers'],
                               props=['RefSpec', 'RefNoRestartSpec']),
    'sidefork_seqsafe_refined': cfg('C', prune=1, restart=1, sw=SAFEFIX, ref=True,
                                invs=['RefTypeOK', 'RefFailedClosed', 'RefTipValid', 'RefQuiesceSettled', 'RefHelpers'],
                                props=['RefSpec']),
}
ROUNDS['link'] = {
    'plain_sync_core': cfg('A', link=True),
    'bad4_core': cfg('A', bad=[4], link=True),
    'bad1_bad4_core': cfg('A', bad=[1, 4], link=True),
    'bad4_early5_core': cfg('A', bad=[4], early=[5], link=True),
    'early1_early4_core': cfg('A', early=[1, 4], link=True),
    'precious_siblings': cfg('H', prec=2, link=True),
    'reconsider_small_fork': cfg('I', inv=1, recon=1, sw=QUIET2, link=True),
    'recon_no_cand_anc_core': cfg('I', inv=1, recon=1, sw=QUIET2, mut='reconanc', link=True),
    'b3e2_recprec_smallfork': cfg('I', bad=[3], early=[2], inv=1, recon=1, prec=1, sw=QUIET2, link=True),
    'restart_small_fork': cfg('I', restart=1, link=True),
    'b3e2_rs_smallfork': cfg('I', bad=[3], early=[2], restart=1, link=True),
    'precious_rs_siblings': cfg('H', prec=1, restart=1, link=True),
    'renumber_data_core': cfg('A', mut='seq', link=True),
    'bad4_failed_nodesc': cfg('A', bad=[4], mut='faildesc', link=True),
    'bestheader_stale_core': cfg('A', mut='bh', link=True),
    'prune': cfg('A', prune=1, link=True),
    'prune_sidefork_core': cfg('C', prune=1, link=True),
    'prunex2_smallfork': cfg('I', prune=2, link=True),
    'inv_prune_smallfork': cfg('I', prune=1, inv=1, link=True),
    'prune_rs_smallfork': cfg('I', prune=1, restart=1, link=True),
    'prunedflag_unset_core': cfg('C', prune=1, mut='notpruned', link=True),
    'early3_siblings_core': cfg('K', early=[3], link=True),
    'replay_small_fork': cfg('J', restart=1, crash=True, link=True),
    'corrupt_idx_core': cfg('J', restart=1, corrupt=True, link=True),
    'tip_flush_fail_core': cfg('J', syserr=1, restart=1, tipfail=True, link=True),
    'prune_empty_core': cfg('J', link=True, prune_mode='empty'),
    'prune_lock_disc_core': cfg('J', link=True, prune_mode='lockdisc'),
    'prune_auto_core': cfg('J', link=True, prune_mode='auto'),
    'prune_lock_inter_core': cfg('J', link=True, prune_mode='interleave'),
    'prune_inv_rs_j': cfg('J', prune=1, inv=1, restart=1, link=True),
    'prune_crash_smallfork': cfg('I', prune=1, restart=1, crash=True, link=True),
    'inv_crash_j': cfg('J', inv=1, restart=1, crash=True, link=True),
    'mutated_nonpoison_core': cfg('I', sw=dict(MutatedOn=True), mut_blks=[1, 3], link=True),
    'mutated_poisons_core': cfg('I', sw=dict(MutatedOn=True), mut_blks=[1, 3], mut='MutPoisonOnMutated', link=True),
    'softfork_boundary_core': cfg('A', sw=dict(SoftForkOn=True), vb_sig=[3], sf_viol=[2, 5], link=True),
    'softfork_bip9_fork_core': cfg('S', inv=1, recon=1, sw=dict(QUIET2, SoftForkOn=True), vb_sig=[1], inv_blks=[3], link=True),
}

def write_link_mc(name, c):
    if c.get('prune_mode'):
        with open(D + f'MC_{name}.tla', 'w') as f:
            f.write(f'---- MODULE MC_{name} ----\n')
            f.write('EXTENDS ChainPrune\n')
            f.write('====\n')
        return
    n = TREES[c['tree']]
    defs = []
    acts = []
    for b in range(1, n):
        defs.append(f'ActHdr_{b} == TRUE /\\ ActHdr({b})')
        acts.append(f'ActHdr_{b}')
        defs.append(f'ActBlk_{b} == TRUE /\\ ActBlk({b})')
        acts.append(f'ActBlk_{b}')
    for b in sorted(set(c['early']) | set(c.get('sf_viol', ()))):
        defs.append(f'ActEarly_{b} == TRUE /\\ ActEarly({b})')
        acts.append(f'ActEarly_{b}')
    if c['sw'].get('MutatedOn'):
        for b in c.get('mut_blks', ()):
            defs.append(f'ActMut_{b} == TRUE /\\ ActMut({b})')
            acts.append(f'ActMut_{b}')
    if c['inv'] > 0:
        for b in (c.get('inv_blks') or range(1, n)):
            defs.append(f'ActInv_{b} == TRUE /\\ ActInv({b})')
            acts.append(f'ActInv_{b}')
    if c['recon'] > 0:
        for b in (c.get('inv_blks') or range(1, n)):
            defs.append(f'ActRecon_{b} == TRUE /\\ ActRecon({b})')
            acts.append(f'ActRecon_{b}')
    if c['prec'] > 0:
        for b in range(1, n):
            defs.append(f'ActPrec_{b} == TRUE /\\ ActPrec({b})')
            acts.append(f'ActPrec_{b}')
    if c['prune'] > 0:
        for b in range(0, n):
            defs.append(f'ActPrune_{b} == TRUE /\\ ActPrune({b})')
            acts.append(f'ActPrune_{b}')
    defs.append('ActABC_0 == TRUE /\\ ActABC')
    acts.append('ActABC_0')
    if c['restart'] > 0:
        defs.append('ActFlush_0 == TRUE /\\ ActFlush')
        acts.append('ActFlush_0')
        if c.get('crash'):
            defs.append('ActFlushCrash_0 == TRUE /\\ ActFlushCrash')
            acts.append('ActFlushCrash_0')
        if c.get('corrupt'):
            defs.append('ActCorruptPow_0 == TRUE /\\ ActCorruptRestart')
            acts.append('ActCorruptPow_0')
            defs.append('ActCorruptVal_0 == TRUE /\\ ActCorruptRestart')
            acts.append('ActCorruptVal_0')
        if c.get('tipfail'):
            defs.append('ActConnectFail_0 == TRUE /\\ ActConnectFail')
            acts.append('ActConnectFail_0')
            defs.append('ActDiscFail_0 == TRUE /\\ ActDiscFail')
            acts.append('ActDiscFail_0')
        if not c.get('corrupt') and not c.get('tipfail'):
            defs.append('ActRestart_0 == TRUE /\\ ActRestart')
            acts.append('ActRestart_0')
    with open(D + f'MC_{name}.tla', 'w') as f:
        f.write(f'---- MODULE MC_{name} ----\n')
        f.write('EXTENDS MCChainSelectLink\n\n')
        f.write('\n'.join(defs) + '\n\n')
        f.write('NextLink ==\n    \\/ ' + '\n    \\/ '.join(acts) + '\n\n')
        f.write('SpecLink == Init /\\ [][NextLink]_vars\n')
        f.write('====\n')

MAX = {
    'early3': 'StepHoldDisc,StepHoldConn,StepHoldBadConn,StepHoldBlocks,StepHoldHasReorg,AbcCascadeDisc,AbcCascadeConn,AbcCascadeBlocks,AbcCascadeHasInvalidBounce,AbcCascadeSteps',
    'early2': 'StepHoldDisc,StepHoldConn,StepHoldBadConn,StepHoldBlocks,StepHoldHasReorg,AbcCascadeDisc,AbcCascadeConn,AbcCascadeBlocks,AbcCascadeHasInvalidBounce,AbcCascadeSteps',
    'plain_sync': 'StepHoldDisc,StepHoldConn,StepHoldBadConn,StepHoldBlocks,StepHoldHasReorg,AbcCascadeDisc,AbcCascadeConn,AbcCascadeBlocks,AbcCascadeHasInvalidBounce,AbcCascadeSteps',
    'heavy_pr36149': 'StepHoldDisc,StepHoldConn,StepHoldBadConn,StepHoldBlocks,StepHoldHasReorg,AbcCascadeDisc,AbcCascadeConn,AbcCascadeBlocks,AbcCascadeHasInvalidBounce,AbcCascadeSteps',
    'sidefork_pr36149': 'StepHoldDisc,StepHoldConn,StepHoldBadConn,StepHoldBlocks,StepHoldHasReorg,AbcCascadeDisc,AbcCascadeConn,AbcCascadeBlocks,AbcCascadeHasInvalidBounce,AbcCascadeSteps',
    'weighted': 'StepHoldDisc,StepHoldConn,StepHoldBadConn,StepHoldBlocks,StepHoldHasReorg,AbcCascadeDisc,AbcCascadeConn,AbcCascadeBlocks,AbcCascadeHasInvalidBounce,AbcCascadeSteps',
    'bad4': 'StepHoldDisc,StepHoldConn,StepHoldBadConn,StepHoldBlocks,StepHoldHasReorg,AbcCascadeDisc,AbcCascadeConn,AbcCascadeBlocks,AbcCascadeHasInvalidBounce,AbcCascadeSteps',
    'bad1': 'StepHoldDisc,StepHoldConn,StepHoldBadConn,StepHoldBlocks,StepHoldHasReorg,AbcCascadeDisc,AbcCascadeConn,AbcCascadeBlocks,AbcCascadeHasInvalidBounce,AbcCascadeSteps',
    'bad2': 'StepHoldDisc,StepHoldConn,StepHoldBadConn,StepHoldBlocks,StepHoldHasReorg,AbcCascadeDisc,AbcCascadeConn,AbcCascadeBlocks,AbcCascadeHasInvalidBounce,AbcCascadeSteps',
    'bad3': 'StepHoldDisc,StepHoldConn,StepHoldBadConn,StepHoldBlocks,StepHoldHasReorg,AbcCascadeDisc,AbcCascadeConn,AbcCascadeBlocks,AbcCascadeHasInvalidBounce,AbcCascadeSteps',
    'bad5': 'StepHoldDisc,StepHoldConn,StepHoldBadConn,StepHoldBlocks,StepHoldHasReorg,AbcCascadeDisc,AbcCascadeConn,AbcCascadeBlocks,AbcCascadeHasInvalidBounce,AbcCascadeSteps',
}

if sys.argv[1:2] == ['--max']:
    print(MAX[sys.argv[2]])
    sys.exit(0)
want = sys.argv[1:] or list(ROUNDS)
names = []
for rnd, cfgs in ROUNDS.items():
    for name, c in cfgs.items():
        if c['link']:
            write_link_mc(name, c)
        if c.get('prune_mode'):
            cfgmeta.emit_cfg(D, name, 'SpecPrune', [f'Mode = "{c["prune_mode"]}"'], ['PruneSafe'],
                             ['PruneLockProtected', 'KeepWindowProtected', 'HavePrunedMonotonic', 'PruneImpliesHavePruned', 'PruneFlushesState'],
                             type_inv='TypeOKPrune', indent='    ')
        else:
            spec = 'SpecLink' if c['link'] else 'LiveSpec' if c['live'] else 'Spec'
            t = c['tree']
            sw = dict(MASTER, FreeTieOn=c['restart'] > 0 or c['prec'] > 1, SoftForkOn=False, MutatedOn=False)
            sw['AllocOrdOn'] = c['link'] and sw['FreeTieOn']
            if c['link']:
                sw['FreeOrderOn'] = False
            sw.update(c['sw'])
            consts = [
                f'N = {TREES[t]}', f'Par <- Par{t}', f'W <- W{t}',
                'Bad = {' + ', '.join(map(str, c['bad'])) + '}',
                'EarlyBad = {' + ', '.join(map(str, c['early'])) + '}',
                f'Keep = {c["keep"]}', f'CheckDepth = {6 if c["link"] else c["keep"]}',
                f'MaxPrune = {c["prune"]}', f'MaxInv = {c["inv"]}', f'MaxRecon = {c["recon"]}',
                f'MaxPrec = {c["prec"]}', f'MaxRestart = {c["restart"]}', f'MaxSysErr = {c["syserr"]}',
                f'MaxFlushErr = {c.get("ferr", 0)}',
                'FlushErrSites = {' + ', '.join(f'"{x}"' for x in c.get('sites', [])) + '}',
                'VBSignal = {' + ', '.join(map(str, c.get('vb_sig', ()))) + '}',
                f'VBPeriod = {c.get("vb_per", 1)}', f'VBThreshold = {c.get("vb_thr", 1)}', f'VBTimeout = {c.get("vb_to", 10)}',
                'SFViolators = {' + ', '.join(map(str, c.get('sf_viol', ()))) + '}',
                'MutatedBlocks = {' + ', '.join(map(str, c.get('mut_blks', ()))) + '}',
                *(f'{k} = {"TRUE" if v else "FALSE"}' for k, v in sw.items()),
                f'Mut = "{c.get("mut", "none")}"',
            ]
            invs = c.get('invs')
            invs = [i for i in INV if i not in c['drop']] if invs is None else invs
            props = (['EventuallyQuiet'] if c['live'] else []) + (['HavePrunedMonotonic', 'DiskTipMatchesAfterCleanRestart'] if c['link'] else []) + c.get('props', [])
            cfgmeta.emit_cfg(D, name, spec, consts, ['FlushedTipValid'] if c['link'] else invs, props, indent='    ')
        if rnd in want:
            mod = f'MC_{name}' if c['link'] else 'ChainSelectRef' if c['ref'] else 'MCChainSelect'
            names.append(f'{mod}:{name}')
print(' '.join(names))
ALL = {n: c for r in ROUNDS.values() for n, c in r.items()}
cfgmeta.write(D, kind={'b4recon_sidefork_pr36149': 'fix_violates', 'inv_quiet_nocleanup': 'equivalent',
                       'inv_sidefork_pr36149': 'fix_violates', 'invsidefork_noqs_pr36149': 'fix_violates',
                       'invalidate_seq': 'fix_violates', 'b4e2recon_sansfc_seq': 'fix_violates',
                       'b5inv_sansfc_seq': 'fix_violates', 'recon_restart_seq': 'fix_violates',
                       'invsidefork_seq_safe': 'fix_violates', 'invrs_syserr_seq': 'fix_violates',
                       'invsidefork_keepseq_only': 'fix_violates', 'sidefork_rs_seq': 'fix_violates',
                       'b3e2_recprec_smallfork': 'link', 'prune': 'link_cal', 'reconsider_small_fork': 'link_cal',
                       'mutated_nonpoison_core': 'link_cal', 'softfork_boundary_core': 'link_cal', 'softfork_bip9_fork_core': 'link_cal', 'recon_rs_pruneafter': 'fix_violates',
                       'prune_seq_rollback': 'fix_violates', 'heavy_rs_pr36149': 'fix_violates',
                       'sidefork_rs_pr36149': 'fix_violates', 'invsidefork_rs_pr36149': 'fix_violates',
                       'prunewt_safe_pr36149': 'fix_violates', 'prune_safe': 'fix_violates',
                       'sidefork_safe_pr36149': 'fix_violates', 'inv_prune_safe': 'fix_violates',
                       'prune_syserr_safe': 'fix_violates',
                       'heavy_seq_f7f8': 'fix_violates', 'heavy_seq_safe': 'fix_violates', 'invprune_seq_f7f8': 'fix_violates',
                       'invsidefork_seq_f7f8': 'fix_violates', 'prune_seq_f7f8': 'fix_violates', 'prunesyserr_seq_f7f8': 'fix_violates',
                       'prunewt_seq_f7f8': 'fix_violates', 'prunewt_seq_safe': 'fix_violates', 'sidefork_seq_f7f8': 'fix_violates',
                       'sidefork_seq_safe': 'fix_violates', 'all_bad4_f7f8': 'fix_violates', 'all_bad4_pr36149': 'fix_violates',
                       'all_bad4_seqsafe': 'fix_violates', 'allb4_seqsafe_nof8': 'fix_violates',
                       'allb5_branch3_nof8': 'fix_violates', 'allb5e6_wt3_nof8': 'fix_violates',
                       'prunex2_br3_seqsafe': 'fix_violates'},
              mut={n: off(c) for n, c in ALL.items() if off(c)},
              fix={n: [k for k, v in MASTER.items() if not v and c['sw'].get(k)] for n, c in ALL.items()},
              witness={n: c['invs'] for n, c in ROUNDS['reach'].items()})
