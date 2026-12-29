import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE_BASE = [
    'ComponentInvs',
    'TemplateValid',
]

SAFE_REORG = [
    'ComponentInvs',
    'EphemeralDustSpent',
    'TemplateValid',
    'TemplateFeerateOrder',
    'NoDiagramRegression',
]

SAFE_V3 = [
    'ComponentInvs',
    'TrucInv',
    'EphemeralDustSpent',
    'TemplateValid',
    'TemplateFeerateOrder',
    'NoHonestPermanentReject',
    'NoDiagramRegression',
]

LIVE_ALL = [
    'RescueEventuallyInMempool',
    'RescueEventuallyInTemplate',
]

def cfg(mode='v3_truc_1p1c', mut='none', invs=None, props=None, step_props=None, link=False, spec=None):
    if invs is None:
        invs = [] if link else SAFE_V3
    return dict(
        mod='PinningLink' if link else 'Pinning',
        spec=spec or ('LinkSpec' if link else ('FairSpec' if props else 'Spec')),
        defs=dict(
            Mode='"%s"' % mode,
            Mut='"%s"' % mut,
        ),
        invs=['TypeOK'] + list(invs),
        props=list(props or []) + list(step_props or []),
    )

CFGS = {
    'v2_bip125': cfg(mode='v2_bip125', invs=SAFE_BASE + ['NoHonestPermanentReject'], props=['RescueEventuallyInTemplate']),
    'v2_bip125_live': cfg(mode='v2_bip125', invs=SAFE_BASE, props=['RescueEventuallyInTemplate']),
    'v2_bip125_safe': cfg(mode='v2_bip125', invs=SAFE_BASE, step_props=['ComponentSteps']),
    'v3_truc_1p1c': cfg(mode='v3_truc_1p1c', invs=SAFE_V3, props=LIVE_ALL, step_props=['ComponentSteps']),
    'v3_truc_trim': cfg(mode='v3_truc_trim', invs=SAFE_V3, props=LIVE_ALL, step_props=['ComponentSteps']),
    'v3_truc_trim_safe': cfg(mode='v3_truc_trim', invs=SAFE_V3, step_props=['ComponentSteps']),
    'v3_truc_reorg': cfg(mode='v3_truc_reorg', invs=SAFE_BASE + ['WNoPostReorgTrucCluster']),
    'v3_truc_reorg_live': cfg(mode='v3_truc_reorg', invs=SAFE_BASE, props=LIVE_ALL, step_props=['ComponentSteps']),
    'v3_truc_reorg_safe': cfg(mode='v3_truc_reorg', invs=SAFE_BASE, step_props=['ComponentSteps']),
    'v3_truc_scale': cfg(mode='v3_truc_scale', invs=SAFE_V3, props=LIVE_ALL, step_props=['ComponentSteps']),
    'v3_truc_reorg_scale': cfg(mode='v3_truc_reorg_scale', invs=SAFE_REORG, props=LIVE_ALL, step_props=['ComponentSteps']),
    'no_truc_sibling_evict': cfg(mode='v3_truc_1p1c', mut='no_truc_sibling_evict', invs=SAFE_V3, props=LIVE_ALL),
    'no_1p1c': cfg(mode='v3_truc_1p1c', mut='no_1p1c', invs=SAFE_V3, props=LIVE_ALL),
    'no_ephemeral_check': cfg(mode='v3_truc_1p1c', mut='no_ephemeral_check', invs=SAFE_V3),
    'no_rbf_diagram': cfg(mode='v3_truc_1p1c', mut='no_rbf_diagram', invs=SAFE_V3),
    'no_orph_peer_isolation': cfg(mode='v3_truc_1p1c', mut='no_orph_peer_isolation', invs=SAFE_V3, props=LIVE_ALL),
    'hard_reject_lowfee': cfg(mode='v3_truc_1p1c', mut='hard_reject_lowfee_parent', invs=SAFE_V3),
    'no_chunk_order': cfg(mode='v3_truc_1p1c', mut='no_chunk_order', invs=SAFE_V3),
    'v2_bip125_core': cfg(mode='v2_bip125', link=True),
    'v3_truc_1p1c_core': cfg(mode='v3_truc_1p1c', link=True),
    'v3_truc_1p1c_main_core': cfg(mode='v3_truc_1p1c', link=True, spec='LinkMainSpec'),
    'v3_truc_1p1c_dust_core': cfg(mode='v3_truc_1p1c', link=True, spec='LinkDustSpec'),
    'v3_truc_trim_core': cfg(mode='v3_truc_trim', link=True, spec='LinkTrimSpec'),
    'v3_truc_reorg_core': cfg(mode='v3_truc_reorg', link=True),
    'no_sib_evict_core': cfg(mode='v3_truc_1p1c', mut='no_truc_sibling_evict', link=True),
    'no_1p1c_core': cfg(mode='v3_truc_1p1c', mut='no_1p1c', link=True),
    'no_eph_check_core': cfg(mode='v3_truc_1p1c', mut='no_ephemeral_check', link=True),
    'no_rbf_diag_core': cfg(mode='v3_truc_1p1c', mut='no_rbf_diagram', link=True),
    'no_orph_iso_core': cfg(mode='v3_truc_1p1c', mut='no_orph_peer_isolation', link=True),
    'hard_rej_lowfee_core': cfg(mode='v3_truc_1p1c', mut='hard_reject_lowfee_parent', link=True),
    'no_chunk_ord_core': cfg(mode='v3_truc_1p1c', mut='no_chunk_order', link=True),
    'no_orph_add_ann_core': cfg(mode='v3_truc_1p1c', mut='no_orph_add_ann', link=True, spec='LinkMainSpec'),
    'no_req_pref_core': cfg(mode='v3_truc_1p1c', mut='no_req_pref', link=True, spec='LinkMainSpec'),
}

cfgmeta.run(D, CFGS, type_inv=None,
    kind={'v3_truc_reorg': 'reach', 'v3_truc_trim': 'bug', 'v3_truc_reorg_scale': 'bug', 'v3_truc_scale': 'bug'},
    prop={'v3_truc_trim': 'RescueEventuallyInMempool', 'v3_truc_reorg_scale': 'RescueEventuallyInMempool', 'v3_truc_scale': 'RescueEventuallyInMempool'},
)
