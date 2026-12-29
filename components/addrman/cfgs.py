import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = ['DisjointTables', 'CountsMatch', 'TriedHasSuccess', 'CollisionBounds']


def tup(xs):
    return '<<' + ', '.join(str(x) for x in xs) + '>>'


def tla_set(xs):
    return '{' + ', '.join(xs) + '}'


def cfg(nslot, tslot, maxt=4, maxatt=3, retries=3, rwin=4, maxcoll=2, mut='none', mode='all', invs=SAFE, mod='AddrMan', props=(),
        jumps=(1,), offs=(0,), svc=(False,)):
    defs = dict(
        N=len(nslot),
        NSlots=max(nslot),
        TSlots=max(tslot),
        NSlot=tup(nslot),
        TSlot=tup(tslot),
        MaxT=maxt,
        MaxAtt=maxatt,
        Retries=retries,
        ReplaceWin=rwin,
        MaxColl=maxcoll,
        Mut='"%s"' % mut,
        Mode='"%s"' % mode,
        Jumps=tla_set(str(j) for j in jumps),
        AddOffs=tla_set(str(d) for d in offs),
        AddSvc=tla_set('TRUE' if v else 'FALSE' for v in svc),
    )
    return dict(defs=defs, invs=invs, mod=mod, props=list(props), spec='Spec', jumps=jumps, offs=offs, svc=svc)


CFGS = {
    'distinct_buckets': cfg([1, 2], [1, 2], maxt=3),
    'tried_bucket_collision': cfg([1, 2], [1, 1], maxt=6),
    'new_bucket_collision': cfg([1, 1], [1, 2], maxt=5),
    'shared_buckets': cfg([1, 1], [1, 1], maxt=6),
    'three_addrs_mixed': cfg([1, 1, 2], [1, 1, 2], maxt=4),
    'dead_tried_collision': cfg([1, 1, 2], [1, 1, 1], maxt=5, mode='tcoll'),
    'bad_tried': cfg([1, 2], [1, 2], maxt=3, mut='bad_tried'),
    'addr_moves_tried': cfg([1, 2], [1, 2], maxt=3, invs=['WNoTried']),
    'tried_collision_pending': cfg([1, 2], [1, 1], maxt=4, invs=['WNoCollision']),
    'dead_collision_pending': cfg([1, 1, 2], [1, 1, 1], maxt=5, mode='tcoll', invs=['WNoDeadColl']),
    'addr_becomes_terrible': cfg([1, 1], [1, 2], maxt=5, invs=['WNoTerrible']),
    'delorean_terrible': cfg([1, 1], [1, 2], maxt=3, offs=(0, 1), invs=['WNoTerrible']),
    'horizon_terrible': cfg([1, 1], [1, 2], maxt=3, offs=(-721, 0), invs=['WNoTerrible']),
    'distinct_buckets_core': cfg([1, 2], [1, 2], maxt=3, maxcoll=10, invs=[]),
    'tried_collision_core': cfg([1, 2], [1, 1], maxt=5, maxcoll=10, mode='tcoll', invs=[]),
    'new_collision_core': cfg([1, 1], [1, 2], maxt=4, maxcoll=10, mode='ncoll', invs=[]),
    'shared_buckets_core': cfg([1, 1], [1, 1], maxt=6, maxcoll=10, mode='tcoll', invs=[]),
    'readd_services_core': cfg([1, 2], [1, 2], maxt=3, maxcoll=10, mode='tcoll', svc=(False, True), invs=[]),
    'readd_times_core': cfg([1, 1], [1, 2], maxt=3, maxcoll=10, mode='tcoll', offs=(-25, 0, 1), invs=[]),
    'horizon_core': cfg([1, 1], [1, 2], maxt=3, maxcoll=10, mode='tcoll', offs=(-721, -720, 0), invs=[]),
    'three_collisions_core': cfg([1, 1, 2], [1, 1, 1], maxt=5, maxcoll=10, mode='rcoll', jumps=(2,), invs=[]),
    'always_terrible': cfg([1, 1], [1, 2], maxt=5, maxcoll=10, mut='always_terrible', mode='ncoll', invs=[]),
    'evict_untested': cfg([1, 2], [1, 1], maxt=6, maxcoll=10, mut='no_tbe', mode='tcoll', invs=[]),
    'attempt_gate_removed': cfg([1, 2], [1, 2], maxt=3, maxcoll=10, mut='no_count_gate', invs=[]),
    'replaces_wrong_entry': cfg([1, 2], [1, 1], maxt=6, maxcoll=10, mut='wrong_replace', mode='tcoll', invs=[]),
    'connected_sets_lasttry': cfg([1, 2], [1, 2], maxt=3, maxcoll=10, mut='conn_lasttry', invs=[]),
    'refinement_distinct': cfg([1, 2], [1, 2], maxt=3,
                            invs=['RefTypeOK', 'RefDisjointTables', 'RefCollisionBounds', 'RefHelpers'],
                            mod='AddrManRef', props=['RefSpec']),
    'refinement_shared': cfg([1, 1], [1, 1], maxt=6,
                           invs=['RefTypeOK', 'RefDisjointTables', 'RefCollisionBounds', 'RefHelpers'],
                           mod='AddrManRef', props=['RefSpec']),
}

LINK = cfgmeta.link_rows(D)


def emit(name, c):
    is_link = name in LINK
    extra = []
    if is_link:
        acts = ['Resolve']
        for j in c['jumps']:
            extra.append('Tick_%d == TRUE /\\ Tick(%d)' % (j, j))
            acts.append('Tick_%d' % j)
        for i in range(1, c['defs']['N'] + 1):
            for d in c['offs']:
                for v in c['svc']:
                    an = 'Add_%d_%s%d_%d' % (i, 'm' if d < 0 else 'p', abs(d), 1 if v else 0)
                    extra.append('%s == TRUE /\\ Add(%d, %d, %s)' % (an, i, d, 'TRUE' if v else 'FALSE'))
                    acts.append(an)
            extra.extend([
                'Good_%d == TRUE /\\ Good(%d)' % (i, i),
                'AttemptCount_%d == TRUE /\\ Attempt(%d, TRUE)' % (i, i),
                'AttemptNoCount_%d == TRUE /\\ Attempt(%d, FALSE)' % (i, i),
                'Connected_%d == TRUE /\\ Connected(%d)' % (i, i),
            ])
            acts.extend(['Good_%d' % i, 'AttemptCount_%d' % i, 'AttemptNoCount_%d' % i, 'Connected_%d' % i])
        extra = cfgmeta.link_tla(acts, extra)
    cfgmeta.emit_mc(D, name, c['mod'], c['defs'], 'LinkSpec' if is_link else c.get('spec', 'Spec'), c['invs'], c.get('props', ()), extra)


cfgmeta.run(D, CFGS, emit)
