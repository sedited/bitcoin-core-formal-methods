import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE_PKG = [
    'ComponentInvs',
    'MempoolOrphanDisjoint',
    'WorksetRequiresOrphan',
    'MempoolParentForChild',
    'ReconsImpliesGpAvailable',
    'ConfFilterMatchesBlkA',
    'Direct1P1CRescues',
    'SamePeerChildAlwaysRescued',
    'ReconsCachedSetsFilter',
    'GetDataFetchesReconsParent',
    'DisconnectHandsOverOrphan',
]

SAFE_TRUC = [
    'ComponentInvs',
    'TrucMempoolConsistency',
    'TrucSiblingEvictionClean',
    'TipChangeClearsRejects',
    'OrphanOrRejectExclusive',
]

SAFE_POLICY = [
    'ComponentInvs',
    'PolicyTrucValid',
    'NoBothSiblings',
    'ChildRequiresParent',
    'AcceptedOrphanCleared',
    'DisconnectFreesOrphans',
]

SAFE_PKG_VS = [
    'ComponentInvs',
    'MempoolOrphanDisjoint',
    'WorksetRequiresOrphan',
    'MempoolParentForChild',
    'SyncTipReconsConsistent',
    'ActiveTipSyncResetsFilters',
    'DrainedConfFilterMatchesBlkA',
    'VsQueueOrderValid',
    'Direct1P1CRescues',
    'SamePeerChildAlwaysRescued',
    'ReconsCachedSetsFilter',
    'GetDataFetchesReconsParent',
    'DisconnectHandsOverOrphan',
]

SAFE_PKG_VS_REORG = SAFE_PKG_VS + ['ConfFiltSuppressOnlyWhileQueued']

SAFE_FAIL = [
    'ComponentInvs',
    'TxRequestInvs',
    'FailBlockClearsOrphan',
    'FailPkgEvalCached',
]

SAFE_TOPO = [
    'ComponentInvs',
    'TopoTreeOnly',
    'TopoChildRequiresBothParents',
    'TopoTreeAccepted',
]

def cfg(mode='pkg', mut='none', invs=None, live=False, props=()):
    if invs is None:
        if mode == 'pkg':
            invs = SAFE_PKG
        elif mode == 'pkg_vs':
            invs = SAFE_PKG_VS
        elif mode == 'pkg_vs_reorg':
            invs = SAFE_PKG_VS_REORG
        elif mode == 'truc':
            invs = SAFE_TRUC
        elif mode == 'topo':
            invs = SAFE_TOPO
        elif mode == 'fail':
            invs = SAFE_FAIL
        else:
            invs = SAFE_POLICY
    return dict(
        defs=dict(
            Mode='"%s"' % mode,
            Mut='"%s"' % mut,
        ),
        invs=invs,
        live=live,
        props=list(props),
    )

CFGS = {
    'orphan_package_relay': cfg(mode='pkg'),
    'orphan_async_signals': cfg(mode='pkg_vs'),
    'orphan_reorg_lag': cfg(mode='pkg_vs_reorg'),
    'truc_reorg': cfg(mode='truc'),
    'package_limits': cfg(mode='policy'),
    'package_topology': cfg(mode='topo'),
    'package_reject_cache': cfg(mode='fail'),
    'package_retried': cfg(mode='fail', mut='skip_pkg_reject_cache', invs=SAFE_FAIL),
    'announcer_retained': cfg(mode='pkg', mut='fix_announcer_drop', invs=SAFE_PKG + ['NoAnnouncerDrop']),
    'stale_reject_cleared': cfg(mode='truc', mut='fix_stale_reject_parent', invs=SAFE_TRUC + ['NoStaleRejectParentPoison']),
    'orphan_kept_recons': cfg(mode='pkg', mut='fix_orphan_1p1c_drop', invs=SAFE_PKG + ['NoOrphan1P1CDrop']),
    'announcer_dropped': cfg(mode='pkg', mut='none', invs=SAFE_PKG + ['NoAnnouncerDrop']),
    'stale_reject_poisons': cfg(mode='truc', mut='none', invs=SAFE_TRUC + ['NoStaleRejectParentPoison']),
    'orphan_dropped_recons': cfg(mode='pkg', mut='none', invs=SAFE_PKG + ['NoOrphan1P1CDrop']),
    'child_not_rescued': cfg(mode='pkg', mut='skip_1p1c_rescue', invs=SAFE_PKG),
    'recons_filter_unset': cfg(mode='pkg', mut='skip_recons_filter', invs=SAFE_PKG),
    'no_orphan_handover': cfg(mode='pkg', mut='skip_orphan_handover', invs=SAFE_PKG),
    'parent_unrequested': cfg(mode='pkg', mut='skip_getdata_recons_parent', invs=SAFE_PKG),
    'conf_filter_kept': cfg(mode='pkg', mut='skip_conf_filter_reset', invs=SAFE_PKG),
    'truc_sibling_kept': cfg(mode='truc', mut='skip_truc_sibling_evict', invs=SAFE_TRUC),
    'rejects_kept_tip': cfg(mode='truc', mut='skip_tip_reject_reset', invs=SAFE_TRUC),
    'orphan_leaked': cfg(mode='policy', mut='orphan_leak', invs=['DisconnectFreesOrphans']),
    'disconnect_signal_lost': cfg(mode='pkg_vs_reorg', mut='vs_drop_block_disc', invs=SAFE_PKG_VS_REORG),
    'sync_ignores_tip': cfg(mode='pkg_vs', mut='vs_sync_skips_active_tip', invs=SAFE_PKG_VS),
    'nontree_accepted': cfg(mode='topo', mut='allow_non_tree', invs=SAFE_TOPO),
    'direct_1p1c_accepted': cfg(mode='pkg', invs=['WNoDirect1P1C']),
    'recons_parent_requested': cfg(mode='pkg', invs=['WNoReconsFilter1P1C']),
    'multi_announcer_handover': cfg(mode='pkg', invs=['WNoMultiAnnHandover']),
    'reorg_resets_filter': cfg(mode='pkg', invs=['WNoReorgConfReset']),
    'truc_sibling_evicted': cfg(mode='truc', invs=['WNoTrucSiblingEvict']),
    'truc_chain3_restored': cfg(mode='truc', invs=['WNoTrucReorg3Chain']),
    'tip_clears_poison': cfg(mode='truc', invs=['WNoTipClearsPoison']),
    'cpfp_package_accepted': cfg(mode='policy', invs=['WNo1p1cAccept']),
    'sibling_evict_accepts': cfg(mode='policy', invs=['WNoSibEvict']),
    'lag_suppresses_filter': cfg(mode='pkg_vs_reorg', invs=['WNoVsAsyncLag']),
    'connect_signal_loopback': cfg(mode='pkg_vs', invs=['WNoVsConnectLoopback']),
    'sync_before_async': cfg(mode='pkg_vs', invs=['WNoVsSyncBeforeAsync']),
    'tree_package_accepted': cfg(mode='topo', invs=['WNoTopoTreeAccept']),
    'nontree_rejected': cfg(mode='topo', invs=['WNoTopoNonTreeRej']),
    'orphan_package_core': cfg(mode='pkg', invs=[]),
    'truc_reorg_core': cfg(mode='truc', invs=[]),
    'package_limits_core': cfg(mode='policy', invs=[]),
    'package_topology_core': cfg(mode='topo', invs=[]),
    'package_reject_core': cfg(mode='fail', invs=[]),
    'package_retried_core': cfg(mode='fail', mut='skip_pkg_reject_cache', invs=[]),
    'response_ignored_core': cfg(mode='fail', mut='skip_received_response', invs=[]),
    'type_forget_skipped_core': cfg(mode='fail', mut='skip_forget_type', invs=[]),
    'block_forget_skip_core': cfg(mode='fail', mut='skip_block_forget', invs=[]),
    'block_erase_skipped_core': cfg(mode='fail', mut='skip_block_erase', invs=[]),
    'workset_unsteered_core': cfg(mode='pkg', mut='unsteered_draw', invs=[]),
    'more_work_dropped_core': cfg(mode='pkg', mut='no_more_work', invs=[]),
    'announcer_retained_core': cfg(mode='pkg', mut='fix_announcer_drop', invs=[]),
    'reject_cleared_core': cfg(mode='truc', mut='fix_stale_reject_parent', invs=[]),
    'orphan_kept_core': cfg(mode='pkg', mut='fix_orphan_1p1c_drop', invs=[]),
    'child_unrescued_core': cfg(mode='pkg', mut='skip_1p1c_rescue', invs=[]),
    'recons_filter_core': cfg(mode='pkg', mut='skip_recons_filter', invs=[]),
    'orphan_handover_core': cfg(mode='pkg', mut='skip_orphan_handover', invs=[]),
    'parent_unrequested_core': cfg(mode='pkg', mut='skip_getdata_recons_parent', invs=[]),
    'conf_filter_core': cfg(mode='pkg', mut='skip_conf_filter_reset', invs=[]),
    'truc_sibling_core': cfg(mode='truc', mut='skip_truc_sibling_evict', invs=[]),
    'rejects_kept_core': cfg(mode='truc', mut='skip_tip_reject_reset', invs=[]),
    'big_truc_child': cfg(mode='policy', mut='allow_bigchild', invs=[]),
    'truc_grandchild_accepted': cfg(mode='policy', mut='allow_grandchild', invs=[]),
    'v2_child_v3': cfg(mode='policy', mut='allow_v2_on_v3', invs=[]),
    'package_26_accepted': cfg(mode='policy', mut='allow_26', invs=[]),
    'orphan_leaked_core': cfg(mode='policy', mut='orphan_leak', invs=[]),
    'nontree_accepted_core': cfg(mode='topo', mut='allow_non_tree', invs=[]),
    'non_cwp_accepted': cfg(mode='topo', mut='allow_not_cwp', invs=[]),
    'pkg_vs_live_recovery': cfg(mode='pkg_vs_reorg', live=True, invs=SAFE_PKG_VS_REORG,
                                props=['OrphanWorksetDrains', 'VsSignalsDrain', 'ReorgClearsConfFilter', 'ReorgGpAccepts']),
    'pkg_workset_drains': cfg(mode='pkg', live=True, invs=SAFE_PKG, props=['OrphanWorksetDrains']),
    'reorg_filter_stuck': cfg(mode='pkg_vs_reorg', mut='vs_drop_block_disc', live=True, invs=[],
                              props=['ReorgClearsConfFilter']),
    'reorg_gp_suppressed': cfg(mode='pkg_vs_reorg', mut='vs_drop_block_disc', live=True, invs=[],
                               props=['ReorgGpAccepts']),
}

LINK = cfgmeta.link_rows(D)
FIXED = {n: c['defs']['Mut'].strip('"') for n, c in CFGS.items() if c['defs']['Mut'].startswith('"fix_') and n not in LINK}
cfgmeta.run(D, CFGS, mod='PkgRelay', kind={'announcer_retained_core': 'fix_cal', 'orphan_kept_core': 'fix_cal',
                       'reject_cleared_core': 'fix_cal'},
              mut={n: '' for n in FIXED}, fix=FIXED)
