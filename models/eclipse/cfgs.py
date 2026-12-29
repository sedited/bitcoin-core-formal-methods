import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE_RESTART = ['ComponentInvs', 'NoSingleNetgroupMonopoly', 'BlockRelayAnchorsSurviveAddrFlood']
SAFE_ROTATION = ['ComponentInvs']
SAFE_HB = ['ComponentInvs', 'LowWorkNotAcceptedInIBD']

GRP_RESTART_SMALL = (
    '[p \\in {"h1", "a1", "a2"} |-> '
    'CASE p = "h1" -> "gh1" [] p = "a1" -> "ga1" [] OTHER -> "ga2"]'
)
GRP_RESTART_NET_SMALL = (
    '[p \\in {"h1", "h2", "a1", "a2"} |-> '
    'CASE p = "h1" -> "gh1" [] p = "h2" -> "gh2" [] OTHER -> "ga1"]'
)
GRP_RESTART_CORE = (
    '[p \\in {"h1", "a1", "a2"} |-> '
    'CASE p = "h1" -> "gh1" [] OTHER -> "ga1"]'
)
GRP_RESTART_ANCHORS = (
    '[p \\in {"h1", "h2", "a1", "a2", "a3", "a4", "a5", "a6"} |-> '
    'CASE p = "h1" -> "gh1" [] p = "h2" -> "gh2" '
    '[] p = "a1" -> "ga1" [] p = "a2" -> "ga2" [] p = "a3" -> "ga3" '
    '[] p = "a4" -> "ga4" [] p = "a5" -> "ga5" [] OTHER -> "ga6"]'
)
GRP_RESTART_NETGROUP = (
    '[p \\in {"h1", "h2", "h3", "a1", "a2", "a3", "a4", "a5", "a6"} |-> '
    'CASE p = "h1" -> "gh1" [] p = "h2" -> "gh2" [] p = "h3" -> "gh3" '
    '[] p \\in {"a1", "a2"} -> "ga1" [] p \\in {"a3", "a4"} -> "ga2" [] OTHER -> "ga3"]'
)
GRP_RESTART_STRESS = (
    '[p \\in {"h1", "h2", "h3", "a1", "a2", "a3", "a4", "a5", "a6", "a7"} |-> '
    'CASE p = "h1" -> "gh1" [] p = "h2" -> "gh2" [] p = "h3" -> "gh3" '
    '[] p \\in {"a1", "a2"} -> "ga1" [] p \\in {"a3", "a4"} -> "ga2" '
    '[] p \\in {"a5", "a6"} -> "ga3" [] OTHER -> "ga4"]'
)
GRP_ROT_3 = (
    '[p \\in {"h1", "a1", "a2", "a3"} |-> '
    'CASE p = "h1" -> "gh1" [] p = "a1" -> "ga1" [] p = "a2" -> "ga2" [] OTHER -> "ga3"]'
)
GRP_ROT_4 = (
    '[p \\in {"h1", "a1", "a2", "a3", "a4"} |-> '
    'CASE p = "h1" -> "gh1" [] p = "a1" -> "ga1" [] p = "a2" -> "ga2" '
    '[] p = "a3" -> "ga3" [] OTHER -> "ga4"]'
)
GRP_HB_2 = (
    '[p \\in {"h1", "a1", "a2"} |-> '
    'CASE p = "h1" -> "gh1" [] p = "a1" -> "ga1" [] OTHER -> "ga2"]'
)
GRP_HB_1_4 = (
    '[p \\in {"h1", "a1", "a2", "a3", "a4"} |-> '
    'CASE p = "h1" -> "gh1" [] p = "a1" -> "ga1" [] p = "a2" -> "ga2" '
    '[] p = "a3" -> "ga3" [] OTHER -> "ga4"]'
)
GRP_HB_1_5 = (
    '[p \\in {"h1", "a1", "a2", "a3", "a4", "a5"} |-> '
    'CASE p = "h1" -> "gh1" [] p = "a1" -> "ga1" [] p = "a2" -> "ga2" '
    '[] p = "a3" -> "ga3" [] p = "a4" -> "ga4" [] OTHER -> "ga5"]'
)
GRP_HB_2_5 = (
    '[p \\in {"h1", "h2", "a1", "a2", "a3", "a4", "a5"} |-> '
    'CASE p = "h1" -> "gh1" [] p = "h2" -> "gh2" '
    '[] p = "a1" -> "ga1" [] p = "a2" -> "ga2" [] p = "a3" -> "ga3" '
    '[] p = "a4" -> "ga4" [] OTHER -> "ga5"]'
)

LIVE_SPECS = {
    'restart': 'LiveRestart',
    'rotation': 'LiveRotation',
    'hb_stall': 'LiveHbStall',
}

def cfg(mode, mut='none', hon='{"h1"}', adv='{"a1", "a2"}', grp=GRP_RESTART_SMALL,
        max_full=1, max_block=1, max_prot=1, max_restarts=2, honest_tip=0,
        max_hb=0, max_in=0, rot_hb=False, invs=None, props=None, link=False, spec=None):
    return dict(
        mod='EclipseLink' if link else 'Eclipse',
        spec=spec or ('LinkSpec' if link else (LIVE_SPECS[mode] if props else 'Spec')),
        defs=dict(
            Mode='"%s"' % mode,
            Mut='"%s"' % mut,
            HonPeers=hon,
            AdvPeers=adv,
            GroupOf=grp,
            MaxFull=str(max_full),
            MaxBlock=str(max_block),
            MaxProtect=str(max_prot),
            MaxRestarts=str(max_restarts),
            HonestTip=str(honest_tip),
            MaxHB=str(max_hb),
            MaxIn=str(max_in),
            RotHbOn='TRUE' if rot_hb else 'FALSE',
        ),
        invs=list(invs) if invs is not None else [],
        props=list(props) if props is not None else [],
    )

CFGS = {
    'restart_anchors': cfg(
        'restart', hon='{"h1", "h2"}', adv='{"a1", "a2", "a3", "a4", "a5", "a6"}',
        grp=GRP_RESTART_ANCHORS, max_full=3, max_block=2, max_restarts=2,
        invs=SAFE_RESTART, props=['NoPermanentEclipse'],
    ),
    'restart_netgroup': cfg(
        'restart', hon='{"h1", "h2", "h3"}', adv='{"a1", "a2", "a3", "a4", "a5", "a6"}',
        grp=GRP_RESTART_NETGROUP, max_full=4, max_block=2, max_restarts=2,
        invs=SAFE_RESTART, props=['NoPermanentEclipse'],
    ),
    'restart_stress': cfg(
        'restart', hon='{"h1", "h2", "h3"}', adv='{"a1", "a2", "a3", "a4", "a5", "a6", "a7"}',
        grp=GRP_RESTART_STRESS, max_full=4, max_block=2, max_restarts=2,
        invs=SAFE_RESTART, props=['NoPermanentEclipse'],
    ),
    'rotation_sybil': cfg(
        'rotation', hon='{"h1"}', adv='{"a1", "a2", "a3"}', grp=GRP_ROT_3,
        max_full=2, max_block=1, max_prot=1, max_restarts=0, honest_tip=1, max_hb=3, rot_hb=True,
        invs=SAFE_ROTATION, props=['TipEventuallyCatchesUp'],
    ),
    'rotation_sybil_2blk': cfg(
        'rotation', hon='{"h1"}', adv='{"a1", "a2", "a3"}', grp=GRP_ROT_3,
        max_full=2, max_block=1, max_prot=1, max_restarts=0, honest_tip=2, max_hb=3, rot_hb=True,
        invs=SAFE_ROTATION, props=['TipEventuallyCatchesUp'],
    ),
    'rotation_sybil_pool': cfg(
        'rotation', hon='{"h1"}', adv='{"a1", "a2", "a3", "a4"}', grp=GRP_ROT_4,
        max_full=2, max_block=1, max_prot=1, max_restarts=0, honest_tip=1, max_hb=3, rot_hb=True,
        invs=SAFE_ROTATION, props=['TipEventuallyCatchesUp'],
    ),
    'extra_evict_staller': cfg(
        'rotation', hon='{"h1"}', adv='{"a1", "a2", "a3"}', grp=GRP_ROT_3,
        max_full=2, max_block=1, max_prot=1, max_restarts=0, honest_tip=1, rot_hb=False,
        invs=SAFE_ROTATION + ['WNoPreArmedExtraEvict'],
    ),
    'hb_stall_sync': cfg(
        'hb_stall', hon='{"h1"}', adv='{"a1", "a2", "a3", "a4"}', grp=GRP_HB_1_4,
        max_full=1, max_block=2, max_prot=1, max_restarts=0, honest_tip=4,
        max_hb=2, max_in=3,
        invs=SAFE_HB, props=['TipEventuallyCatchesUp'],
    ),
    'hb_stall_scaled': cfg(
        'hb_stall', hon='{"h1", "h2"}', adv='{"a1", "a2", "a3", "a4", "a5"}', grp=GRP_HB_2_5,
        max_full=2, max_block=2, max_prot=1, max_restarts=0, honest_tip=4,
        max_hb=3, max_in=3,
        invs=SAFE_HB, props=['TipEventuallyCatchesUp'],
    ),
    'hb_stall_5blk': cfg(
        'hb_stall', hon='{"h1"}', adv='{"a1", "a2", "a3", "a4", "a5"}', grp=GRP_HB_1_5,
        max_full=1, max_block=2, max_prot=1, max_restarts=0, honest_tip=5,
        max_hb=3, max_in=3,
        invs=SAFE_HB, props=['TipEventuallyCatchesUp'],
    ),
    'no_anchors_catch': cfg(
        'restart', mut='no_anchors', hon='{"h1"}', adv='{"a1", "a2"}', grp=GRP_RESTART_SMALL,
        max_full=1, max_block=1, max_restarts=2,
        invs=SAFE_RESTART, props=['NoPermanentEclipse'],
    ),
    'no_netgroup_catch': cfg(
        'restart', mut='no_netgroup_div', hon='{"h1", "h2"}', adv='{"a1", "a2"}', grp=GRP_RESTART_NET_SMALL,
        max_full=2, max_block=1, max_restarts=1,
        invs=SAFE_RESTART,
    ),
    'no_blockrelay_catch': cfg(
        'restart', mut='no_blockrelay_only', hon='{"h1"}', adv='{"a1", "a2"}', grp=GRP_RESTART_SMALL,
        max_full=1, max_block=1, max_restarts=2,
        invs=SAFE_RESTART,
    ),
    'no_stale_evict_catch': cfg(
        'rotation', mut='no_stale_tip_evict', hon='{"h1"}', adv='{"a1", "a2", "a3"}', grp=GRP_ROT_3,
        max_full=2, max_block=1, max_prot=1, max_restarts=0, honest_tip=1, max_hb=3, rot_hb=True,
        invs=SAFE_ROTATION, props=['TipEventuallyCatchesUp'],
    ),
    'no_stall_disc_catch': cfg(
        'rotation', mut='no_stall_disconnect', hon='{"h1"}', adv='{"a1", "a2", "a3"}', grp=GRP_ROT_3,
        max_full=2, max_block=1, max_prot=1, max_restarts=0, honest_tip=1, max_hb=3, rot_hb=True,
        invs=SAFE_ROTATION, props=['TipEventuallyCatchesUp'],
    ),
    'no_stall_hb_catch': cfg(
        'hb_stall', mut='no_stall_disconnect', hon='{"h1"}', adv='{"a1", "a2"}', grp=GRP_HB_2,
        max_full=1, max_block=1, max_prot=1, max_restarts=0, honest_tip=2,
        max_hb=3, max_in=2,
        invs=SAFE_HB, props=['TipEventuallyCatchesUp'],
    ),
    'no_hb_fallback_catch': cfg(
        'hb_stall', mut='no_hb_fallback', hon='{"h1"}', adv='{"a1", "a2"}', grp=GRP_HB_2,
        max_full=1, max_block=1, max_prot=1, max_restarts=0, honest_tip=2,
        max_hb=3, max_in=2,
        invs=SAFE_HB, props=['TipEventuallyCatchesUp'],
    ),
    'no_presync_work_catch': cfg(
        'hb_stall', mut='no_presync_work', hon='{"h1"}', adv='{"a1", "a2"}', grp=GRP_HB_2,
        max_full=1, max_block=1, max_prot=1, max_restarts=0, honest_tip=2,
        max_hb=3, max_in=2,
        invs=SAFE_HB,
    ),
    'restart_core': cfg(
        'restart', hon='{"h1"}', adv='{"a1", "a2"}', grp=GRP_RESTART_CORE,
        max_full=2, max_block=1, max_restarts=1, link=True,
    ),
    'rotation_core': cfg(
        'rotation', hon='{"h1"}', adv='{"a1", "a2", "a3"}', grp=GRP_ROT_3,
        max_full=2, max_block=1, max_prot=1, max_restarts=0, honest_tip=1, max_hb=3, rot_hb=True, link=True,
    ),
    'rotation_stale_core': cfg(
        'rotation', hon='{"h1"}', adv='{"a1", "a2", "a3"}', grp=GRP_ROT_3,
        max_full=2, max_block=1, max_prot=1, max_restarts=0, honest_tip=1, max_hb=3, rot_hb=True, link=True,
        spec='LinkRotStaleSpec',
    ),
    'rotation_stall_core': cfg(
        'rotation', hon='{"h1"}', adv='{"a1", "a2", "a3"}', grp=GRP_ROT_3,
        max_full=2, max_block=1, max_prot=1, max_restarts=0, honest_tip=1, max_hb=3, rot_hb=True, link=True,
        spec='LinkRotStallSpec',
    ),
    'rotation_chainsync_core': cfg(
        'rotation', hon='{"h1"}', adv='{"a1", "a2", "a3"}', grp=GRP_ROT_3,
        max_full=2, max_block=1, max_prot=1, max_restarts=0, honest_tip=1, max_hb=3, rot_hb=True, link=True,
        spec='LinkRotChainSyncSpec',
    ),
    'hb_stall_core': cfg(
        'hb_stall', hon='{"h1"}', adv='{"a1", "a2"}', grp=GRP_HB_2,
        max_full=1, max_block=1, max_prot=1, max_restarts=0, honest_tip=2,
        max_hb=3, max_in=2, link=True,
    ),
    'no_addrman_select_core': cfg(
        'restart', mut='no_addrman_select', hon='{"h1"}', adv='{"a1", "a2"}', grp=GRP_RESTART_CORE,
        max_full=2, max_block=1, max_restarts=1, link=True,
    ),
    'no_anchors_core': cfg(
        'restart', mut='no_anchors', hon='{"h1"}', adv='{"a1", "a2"}', grp=GRP_RESTART_CORE,
        max_full=2, max_block=1, max_restarts=1, link=True,
    ),
    'no_netgroup_core': cfg(
        'restart', mut='no_netgroup_div', hon='{"h1"}', adv='{"a1", "a2"}', grp=GRP_RESTART_CORE,
        max_full=2, max_block=1, max_restarts=1, link=True,
    ),
    'no_blockrelay_core': cfg(
        'restart', mut='no_blockrelay_only', hon='{"h1"}', adv='{"a1", "a2"}', grp=GRP_RESTART_CORE,
        max_full=2, max_block=1, max_restarts=1, link=True,
    ),
    'no_stale_evict_core': cfg(
        'rotation', mut='no_stale_tip_evict', hon='{"h1"}', adv='{"a1", "a2", "a3"}', grp=GRP_ROT_3,
        max_full=2, max_block=1, max_prot=1, max_restarts=0, honest_tip=1, max_hb=3, rot_hb=True, link=True,
    ),
    'no_stall_disc_core': cfg(
        'rotation', mut='no_stall_disconnect', hon='{"h1"}', adv='{"a1", "a2", "a3"}', grp=GRP_ROT_3,
        max_full=2, max_block=1, max_prot=1, max_restarts=0, honest_tip=1, max_hb=3, rot_hb=True, link=True,
    ),
    'no_hb_fallback_core': cfg(
        'hb_stall', mut='no_hb_fallback', hon='{"h1"}', adv='{"a1", "a2"}', grp=GRP_HB_2,
        max_full=1, max_block=1, max_prot=1, max_restarts=0, honest_tip=2,
        max_hb=3, max_in=2, link=True,
    ),
    'no_presync_work_core': cfg(
        'hb_stall', mut='no_presync_work', hon='{"h1"}', adv='{"a1", "a2"}', grp=GRP_HB_2,
        max_full=1, max_block=1, max_prot=1, max_restarts=0, honest_tip=2,
        max_hb=3, max_in=2, link=True,
    ),
}

cfgmeta.run(D, CFGS)
