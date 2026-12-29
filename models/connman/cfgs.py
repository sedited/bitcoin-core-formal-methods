import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = ['SlotLimits', 'DistinctGroups']
ACT = ['AnchorFirst']

def tup(xs):
    return '<<' + ', '.join(('"%s"' % x) if isinstance(x, str) else str(x) for x in xs) + '>>'

def cfg(sc, pol='core', mut='none', invs=SAFE, props=ACT, live=False, budget=False, dropb=0, restb=0, anc0=(),
        mf=2, mb=1, tping=4, tsync=5, tstale=6, tback=2, opt=True, cap=12, link=False):
    typ, grp = sc
    defs = dict(N=len(typ), Typ=tup(typ), Grp=tup(grp), MaxFull=mf, MaxBlock=mb, MaxAnc=2, Anc0=tup(anc0), R=2,
                TPing=tping, TSync=tsync, TStale=tstale, TBack=tback, Pol='"%s"' % pol, DropB=dropb, RestB=restb,
                OptOn='TRUE' if opt else 'FALSE', BudgetOn='TRUE' if budget else 'FALSE',
                CapT=cap if budget else 0, CapA=cap if budget else 0, FillG=8 - mf if link else 0,
                WaitOn='TRUE' if link else 'FALSE', Mut='"%s"' % mut)
    return dict(defs=defs, invs=invs, props=props, live=live)

def sc(adv, hon=3, advg=None):
    return ['h'] * hon + list(adv), list(range(1, hon + 1)) + list(advg or range(hon + 1, hon + 1 + len(adv)))

MIX = sc(['dead', 'mute', 'stall'])
STALE = sc(['stale', 'stale'])
DROP = sc(['drop', 'dead'])
RST = sc(['stale', 'mute'])
SHARE = sc(['stall', 'dead'], advg=[1, 2])
THIN = sc(['dead', 'dead'], hon=2)
STALE3 = sc(['stale'] * 3)

POLNAMES = {
    'core': ('slots_mixed', 'slots_stale', 'slots_dropped', 'slots_restart', 'slots_shared', 'thrash_mixed', 'thrash_thin', 'recovery_mixed', 'settling_mixed', 'recovery_stale', 'settling_stale', 'recovery_restart', 'settling_restart'),
    'backoff': ('slots_mixed_backoff', 'slots_stale_backoff', 'slots_dropped_backoff', 'slots_restart_backoff', 'slots_shared_backoff', 'thrash_mixed_backoff', 'thrash_thin_backoff', 'recovery_mixed_backoff', 'settling_mixed_backoff', 'recovery_stale_backoff', 'settling_stale_backoff', 'recovery_restart_backoff', 'settling_restart_backoff'),
    'prefer': ('slots_mixed_prefer', 'slots_stale_prefer', 'slots_dropped_prefer', 'slots_restart_prefer', 'slots_shared_prefer', 'thrash_mixed_prefer', 'thrash_thin_prefer', 'recovery_mixed_prefer', 'settling_mixed_prefer', 'recovery_stale_prefer', 'settling_stale_prefer', 'recovery_restart_prefer', 'settling_restart_prefer'),
    'fastrep': ('slots_mixed_fastrep', 'slots_stale_fastrep', 'slots_dropped_fastrep', 'slots_restart_fastrep', 'slots_shared_fastrep', 'thrash_mixed_fastrep', 'thrash_thin_fastrep', 'recovery_mixed_fastrep', 'settling_mixed_fastrep', 'recovery_stale_fastrep', 'settling_stale_fastrep', 'recovery_restart_fastrep', 'settling_restart_fastrep'),
}
CFGS = {}
for p, (smix, sstale, sdrop, srst, sshare, tmix, tthin, *live) in POLNAMES.items():
    CFGS[smix] = cfg(MIX, pol=p)
    CFGS[sstale] = cfg(STALE3, pol=p)
    CFGS[sdrop] = cfg(DROP, pol=p, dropb=2)
    CFGS[srst] = cfg(RST, pol=p, restb=1)
    CFGS[sshare] = cfg(SHARE, pol=p)
    CFGS[tmix] = cfg(MIX, pol=p, invs=[], props=['NoThrash'])
    CFGS[tthin] = cfg(THIN, pol=p, invs=[], props=['NoThrash'])
    for ln, lsn, rs, ss, rprops, kw in zip(
        live[::2],
        live[1::2],
        [MIX, STALE3, RST],
        [MIX, STALE, RST],
        [['Recovers', 'ExtraBGone'], ['Recovers', 'ExtraGone', 'ExtraBGone'], ['Recovers', 'ExtraBGone']],
        [{}, {}, dict(restb=1)],
    ):
        CFGS[ln] = cfg(rs, pol=p, live=True, invs=[], props=rprops, **kw)
        CFGS[lsn] = cfg(ss, pol=p, live=True, invs=[], props=['Settles'], opt=False, **kw)

CFGS.update({
    'settling_optional_conns': cfg(STALE, live=True, invs=[], props=['Settles']),
    'recovery_thin': cfg(THIN, live=True, invs=[], props=['Recovers']),
    'group_diversity_ignored': cfg(SHARE, mut='nogroup', props=[]),
    'slot_cap_ignored': cfg(MIX, mut='noslotcap', props=[]),
    'recent_eviction_ignored': cfg(MIX, pol='backoff', mut='norecent', invs=[], props=['NoThrash']),
    'anchors_not_first': cfg(RST, mut='noanchor', restb=1, invs=[], props=['AnchorFirst']),
    'extra_outbound_kept': cfg(STALE, mut='noevict', live=True, invs=[], props=['ExtraBGone']),
    'extra_full_kept': cfg(STALE3, mut='noevict', invs=[], props=['ExtraGone']),
    'trynew_ignored': cfg(STALE3, mut='notrynew', live=True, invs=[], props=['Settles'], opt=False),
    'chainsync_timeout_off': cfg(STALE, mut='nochainsync', live=True, invs=[], props=['Settles'], opt=False),
    'ping_timeout_missing': cfg(MIX, mut='noping', live=True, invs=[], props=['Settles'], opt=False),
    'mute_timeout_missing': cfg(MIX, mut='nomutetimeout', live=True, invs=[], props=['Recovers']),
    'mute_anchor_saved': cfg(RST, restb=1, invs=[], props=['AnchorsVetted']),
    'intent_stale_extra': cfg(STALE3, invs=[], props=['StaleTriggersExtra']),
    'intent_anchor_restart': cfg(RST, restb=1, invs=[], props=['AnchorPreservedOnRestart']),
    'intent_honest_evict': cfg(STALE3, invs=[], props=['HonestAdvancingNotEvicted']),
})
for n, w, s, kw in [('full_outbound_honest', 'WNoFull', MIX, {}), ('all_outbound_honest', 'WNoHonest', MIX, {}), ('extra_full_outbound', 'WNoExtraF', STALE3, {}),
                    ('extra_blockrelay_peer', 'WNoExtraB', MIX, {}), ('trynew_outbound_set', 'WNoTryNew', STALE3, {}), ('attempt_counted', 'WNoCount', MIX, {})]:
    CFGS[n] = cfg(s, invs=[w], props=[], **kw)
for n, w, s, kw in [('anchor_reused_restart', 'WNoAnchorReuse', RST, dict(restb=1)), ('stale_peer_evicted', 'WNoStaleEvict', STALE, {}),
                    ('stalling_ping_evicted', 'WNoPingEvict', MIX, {}), ('feeler_marks_good', 'WNoFeelerGood', MIX, {}),
                    ('extra_outbound_evicted', 'WNoExtraEvict', STALE3, {})]:
    CFGS[n] = cfg(s, invs=[], props=[w], **kw)

B1 = {'dead1': ['dead'], 'dead3': ['dead'] * 3, 'mute1': ['mute'], 'mute2': ['mute'] * 2, 'mute3': ['mute'] * 3, 'stall1': ['stall'], 'stale2': ['stale'] * 2}
BUDGET = {
    'core': ('budget_dead1', 'budget_dead3', 'budget_mute1', 'budget_mute2', 'budget_mute3', 'budget_stall1', 'budget_stale2', 'budget_restart'),
    'backoff': ('budget_dead1_backoff', 'budget_dead3_backoff', 'budget_mute1_backoff', 'budget_mute2_backoff', 'budget_mute3_backoff', 'budget_stall1_backoff', 'budget_stale2_backoff', 'budget_restart_backoff'),
    'prefer': ('budget_dead1_prefer', 'budget_dead3_prefer', 'budget_mute1_prefer', 'budget_mute2_prefer', 'budget_mute3_prefer', 'budget_stall1_prefer', 'budget_stale2_prefer', 'budget_restart_prefer'),
    'fastrep': ('budget_dead1_fastrep', 'budget_dead3_fastrep', 'budget_mute1_fastrep', 'budget_mute2_fastrep', 'budget_mute3_fastrep', 'budget_stall1_fastrep', 'budget_stale2_fastrep', 'budget_restart_fastrep'),
}
for p, (*names, rst) in BUDGET.items():
    for n, adv in zip(names, B1.values()):
        CFGS[n] = cfg(sc(adv), pol=p, budget=True, invs=[], props=[])
    CFGS[rst] = cfg(RST, pol=p, budget=True, restb=1, invs=[], props=[])

K = dict(mf=1, mb=2, invs=[], props=[], link=True)
KB = ['h', 'stale', 'stall'], [1, 2, 3]
KM = ['h', 'mute', 'dead', 'h'], [1, 2, 3, 4]
KR = ['h', 'stale', 'mute'], [1, 2, 3]
KD = ['h', 'drop', 'drop', 'drop'], [1, 2, 3, 1]
KT = ['stale', 'stale', 'stale'], [1, 2, 3]
KC = ['h', 'h', 'dead', 'mute'], [1, 2, 3, 4]
KX = ['h', 'drop', 'drop', 'drop'], [1, 2, 3, 4]
KF = ['stale', 'stale', 'stale', 'mute'], [1, 2, 3, 1]
CFGS.update({
    'stale_stalling_peers': cfg(KB, **K),
    'mute_dead_peers': cfg(KM, opt=False, **K),
    'restart_stale_mute': cfg(KR, restb=1, anc0=(1,), opt=False, **K),
    'dropped_peer': cfg(KD, dropb=1, anc0=(2, 3), **K),
    'stale_tip_peers': cfg(KT, restb=1, **K),
    'attempt_counting': cfg(KC, opt=False, **dict(K, mf=2)),
    'shorter_ping_timeout': cfg(KB, tping=3, **K),
    'shorter_sync_timeout': cfg(KB, tsync=4, **K),
    'shorter_stale_timeout': cfg(KT, tstale=4, **K),
    'extra_kept_core': cfg(KX, mut='noevict', **K),
    'extra_peers': cfg(KX, dropb=1, anc0=(2, 3), **K),
    'attempt_always_counted': cfg(KC, mut='nocnt', opt=False, **dict(K, mf=2)),
    'mute_feeler_peers': cfg(KF, **K),
    'mute_wait_core': cfg(KM, mut='mutewait', opt=False, **K),
    'feeler_gone_core': cfg(KF, mut='feelergone', **K),
})

T0 = cfg(KB)['defs']
cfgmeta.run(D, CFGS, mod='Connman',
    kind={'settling_mixed_prefer': 'fix_violates', 'settling_restart_prefer': 'fix_violates', 'settling_stale_prefer': 'fix_violates',
          'thrash_mixed_fastrep': 'fix_violates', 'thrash_thin_fastrep': 'fix_violates', 'thrash_mixed_prefer': 'fix_violates',
          'thrash_thin_prefer': 'fix_violates'},
    fix={n: 'Pol=' + c['defs']['Pol'].strip('"') for n, c in CFGS.items() if c['defs']['Pol'] != '"core"'},
    mut={n: m for n, c in CFGS.items() if (m := ['%s=%s' % (k, c['defs'][k]) for k in ('TPing', 'TSync', 'TStale') if c['defs'][k] != T0[k]])},
)
