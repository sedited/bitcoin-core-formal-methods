import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'MonotoneVB',
    'CacheCoherent',
    'SinceHeightAligned',
    'ActiveAtMatchesParent',
    'MinActRespected',
    'LockInBeatsTimeout',
]

FORK_TREE = ([-1, 0, 1, 2, 3, 1, 5], [0, 1, 2, 3, 4, 2, 3])
SMALL_FORK = ([-1, 0, 1, 2, 1], [0, 1, 2, 3, 2])
SPEEDY_CHAIN = ([-1, 0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7])
ACTIVE_CHAIN = ([-1, 0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 6])
MINACT_SHORT = ([-1, 0, 1, 2, 3, 4], [0, 1, 2, 3, 4, 5])
SPLIT_P0 = ([-1, 0, 1, 2, 0, 4], [0, 1, 2, 3, 1, 2])
PERIOD1_TREE = ([-1, 0, 1, 2, 1], [0, 1, 2, 3, 2])


def seq_fn(n, vals):
    return '[b \\in 0..%d |-> <<%s>>[b + 1]]' % (n - 1, ', '.join(str(x) for x in vals))


def tset(xs):
    return '{' + ', '.join(str(x) for x in xs) + '}'


def cfg(
    tree=FORK_TREE,
    period=2,
    threshold=2,
    start_time=4,
    timeout=8,
    min_act=0,
    buried_h=2,
    steps=(4,),
    mut='none',
    invs=SAFE,
    mod='VersionBits',
    props=(),
):
    pars, heights = tree
    n = len(pars)
    defs = dict(
        Blocks='0..%d' % (n - 1),
        Par=seq_fn(n, pars),
        Height=seq_fn(n, heights),
        Period=period,
        Threshold=threshold,
        StartTime=start_time,
        Timeout=timeout,
        MinAct=min_act,
        BuriedH=buried_h,
        TimeSteps=tset(steps),
        Mut='"%s"' % mut,
    )
    return dict(defs=defs, invs=list(invs), mod=mod, props=list(props), n=n, pars=pars, heights=heights)


CFGS = {
    'fork_bip9': cfg(tree=FORK_TREE, period=2, threshold=2, start_time=4, timeout=8, min_act=0, buried_h=2, steps=(4,)),
    'speedy_trial': cfg(tree=SPEEDY_CHAIN, period=2, threshold=2, start_time=4, timeout=24, min_act=8, buried_h=3, steps=(4,)),
    'genesis_split': cfg(tree=SPLIT_P0, period=2, threshold=1, start_time=6, timeout=16, min_act=0, buried_h=1, steps=(2, 6)),
    'period1_buried0': cfg(tree=PERIOD1_TREE, period=1, threshold=1, start_time=0, timeout=12, min_act=4, buried_h=0, steps=(4,)),
    'always_active': cfg(tree=SMALL_FORK, period=2, threshold=2, start_time=-1, timeout=12, min_act=4, buried_h=0, steps=(4,)),
    'never_active': cfg(tree=SMALL_FORK, period=2, threshold=2, start_time=-2, timeout=12, min_act=0, buried_h=2, steps=(4,)),
    'refines_reference': cfg(
        tree=FORK_TREE,
        period=2,
        threshold=2,
        start_time=4,
        timeout=8,
        min_act=0,
        buried_h=2,
        steps=(4,),
        invs=['RefTypeOK', 'RefHelpers'],
        mod='VersionBitsRef',
        props=['RefSpec'],
    ),
    'reaches_active': cfg(tree=ACTIVE_CHAIN, period=2, threshold=2, start_time=4, timeout=24, min_act=6, buried_h=2, steps=(4,), invs=['WNoActive']),
    'reaches_failed': cfg(tree=FORK_TREE, period=2, threshold=2, start_time=4, timeout=8, min_act=0, buried_h=2, steps=(4,), invs=['WNoFailed']),
    'reaches_fork_diverge': cfg(tree=FORK_TREE, period=2, threshold=2, start_time=4, timeout=8, min_act=0, buried_h=2, steps=(4,), invs=['WNoForkDiverge']),
    'reaches_min_act_delay': cfg(tree=SPEEDY_CHAIN, period=2, threshold=2, start_time=4, timeout=24, min_act=8, buried_h=3, steps=(4,), invs=['WNoDelayedMinAct']),
    'active_at_self': cfg(tree=SMALL_FORK, period=1, threshold=1, start_time=0, timeout=12, min_act=0, buried_h=2, steps=(4,), mut='active_at_self'),
    'stale_cache': cfg(tree=FORK_TREE, period=2, threshold=2, start_time=4, timeout=8, min_act=0, buried_h=2, steps=(4,), mut='stale_cache'),
    'ignore_min_act': cfg(tree=MINACT_SHORT, period=2, threshold=2, start_time=4, timeout=24, min_act=8, buried_h=3, steps=(4,), mut='ignore_min_act'),
    'timeout_before_lockin': cfg(tree=FORK_TREE, period=2, threshold=2, start_time=4, timeout=8, min_act=0, buried_h=2, steps=(4,), mut='timeout_before_lockin'),
    'fork_bip9_core': cfg(tree=FORK_TREE, period=2, threshold=2, start_time=4, timeout=8, min_act=0, buried_h=2, steps=(4,), invs=[], mod='VersionBitsLink'),
    'speedy_trial_core': cfg(tree=SPEEDY_CHAIN, period=2, threshold=2, start_time=4, timeout=24, min_act=8, buried_h=3, steps=(4,), invs=[], mod='VersionBitsLink'),
    'genesis_split_core': cfg(tree=SPLIT_P0, period=2, threshold=1, start_time=6, timeout=16, min_act=0, buried_h=1, steps=(2, 6), invs=[], mod='VersionBitsLink'),
    'period1_buried0_core': cfg(tree=PERIOD1_TREE, period=1, threshold=1, start_time=0, timeout=12, min_act=4, buried_h=0, steps=(4,), invs=[], mod='VersionBitsLink'),
    'always_active_core': cfg(tree=SMALL_FORK, period=2, threshold=2, start_time=-1, timeout=12, min_act=4, buried_h=0, steps=(4,), invs=[], mod='VersionBitsLink'),
    'never_active_core': cfg(tree=SMALL_FORK, period=2, threshold=2, start_time=-2, timeout=12, min_act=0, buried_h=2, steps=(4,), invs=[], mod='VersionBitsLink'),
    'active_at_self_core': cfg(tree=SMALL_FORK, period=1, threshold=1, start_time=0, timeout=12, min_act=0, buried_h=2, steps=(4,), mut='active_at_self', invs=[], mod='VersionBitsLink'),
    'stale_cache_core': cfg(tree=FORK_TREE, period=2, threshold=2, start_time=4, timeout=8, min_act=0, buried_h=2, steps=(4,), mut='stale_cache', invs=[], mod='VersionBitsLink'),
    'ignore_min_act_core': cfg(tree=MINACT_SHORT, period=2, threshold=2, start_time=4, timeout=24, min_act=8, buried_h=3, steps=(4,), mut='ignore_min_act', invs=[], mod='VersionBitsLink'),
    'timeout_first_core': cfg(tree=SMALL_FORK, period=2, threshold=2, start_time=4, timeout=8, min_act=0, buried_h=2, steps=(4,), mut='timeout_before_lockin', invs=[], mod='VersionBitsLink'),
}

LINK = cfgmeta.link_rows(D)


def emit(name, c):
    is_link = name in LINK
    extra = ()
    if is_link:
        n = c['n']
        acts = ['LClearCache']
        tla = []
        for b in range(1, n):
            tla.append('MineBlock_%d == TRUE /\\ \\E sig \\in BOOLEAN, dt \\in TimeSteps : LMineBlock(%d, sig, dt)' % (b, b))
            acts.append('MineBlock_%d' % b)
        for b in range(0, n):
            tla.extend(['QueryState_%d == TRUE /\\ LQueryState(%d)' % (b, b), 'QueryDeployStatus_%d == TRUE /\\ LQueryDeployStatus(%d)' % (b, b)])
            acts.extend(['QueryState_%d' % b, 'QueryDeployStatus_%d' % b])
        extra = cfgmeta.link_tla(acts, tla, 'LinkInit', 'lvars')
    cfgmeta.emit_mc(D, name, c['mod'], c['defs'], 'LinkSpec' if is_link else 'Spec', c['invs'], c.get('props', ()),
                    extra, type_inv='LinkTypeOK' if is_link else 'TypeOK')


cfgmeta.run(D, CFGS, emit)
