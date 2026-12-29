import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

KINDS = {
    'Mixed': ['K(1, 3754, {})', 'K(1, 7754, {})', 'K(10, 2278, {})'],
    'Shared': ['K(1, 3754, {<<"P1", 0>>})', 'K(2, 7590, {<<"P1", 0>>, <<"P2", 0>>})', 'K(2, 3590, {<<"P1", 1>>})'],
    'Alike': ['K(2, 100, {<<"P1", 0>>})'],
    'OwnOutputs': ['K(1, 3754, {<<"P1", -1>>})', 'K(2, 3590, {<<"P1", -1>>, <<"P1", 0>>})'],
    'Batch': ['K(1, 0, {})', 'K(1, 754, {})'],
    'MaxWeight': ['K(1, 399754, {})', 'K(1, 399755, {})'],
}
KIND_PARENTS = {'Mixed': [], 'Shared': ['P1', 'P2'], 'Alike': ['P1'], 'OwnOutputs': ['P1'], 'Batch': [], 'MaxWeight': []}
BROKEN = {
    'LimitOrphans': 'NoTrim(s) == Join(s)',
    'Worst': 'FirstPeer(s, ml) == CHOOSE g \\in Groups(s) : s.gs[g] > 0 /\\ \\A h \\in 1..g - 1 : s.gs[h] = 0',
    'Share': 'WholeLimit(s) == G',
    'EvictSome': 'WholeGroup(s, g, stops) == EvictFrom(s, g, Oldest(s, g))',
    'LoneReady': 'KeepGroup(s, g) == s',
    'TooBig': 'AcceptAll(k) == FALSE',
}
EVERY = ['TypeOK', 'Canonical', 'OneReadyHolder', 'WithinLimits', 'StandardWeightOnly', 'LatShareOK', 'ProtectedKept', 'TrimHasCandidate', 'GroupingExact']
REF = ['TypeOK', 'RefTypeOK', 'RefReconSubset', 'RefOneReconPerTx', 'RefHelpers']


def exact(invs=EVERY, props=(), g=3, r=4000, peers=3, kinds='Mixed', broken='', module='Orphanage', spec='Spec'):
    return dict(module=module, spec=spec, invs=list(invs), props=list(props), g=g, r=r, peers=peers, kinds=kinds, broken=broken)


def refines(kinds, g):
    return exact(REF, ['RefAbs', 'RefSteps'], g=g, kinds=kinds, module='OrphanageRef', spec='RefSpec')


CFGS = {
    'eviction_g3r1': exact(),
    'eviction_g4r2': exact(g=4, r=8000),
    'eviction_shared_parent': exact(g=4, kinds='Shared'),
    'eviction_four_peers': exact(g=4, peers=4, kinds='Shared'),
    'eviction_batch': exact(g=5, r=1000, peers=2, kinds='Batch'),
    'alike_orphans': exact(g=5, kinds='Alike'),
    'own_outputs': exact(g=4, kinds='OwnOutputs'),
    'max_weight_orphan': exact(g=2, r=404000, peers=2, kinds='MaxWeight'),
    'beyond_latency_cap': exact(['LatShareOK'], peers=4),
    'untrimmed': exact(['WithinLimits'], broken='LimitOrphans'),
    'first_peer_eviction': exact(['ProtectedKept'], broken='Worst'),
    'full_share_all': exact(['TrimHasCandidate'], broken='Share'),
    'whole_group_eviction': exact(['GroupingExact'], broken='EvictSome'),
    'grouped_handover': exact(['OneReadyHolder'], broken='LoneReady'),
    'oversized_accepted': exact(['StandardWeightOnly'], g=2, r=404000, peers=2, kinds='MaxWeight', broken='TooBig'),
    'eviction': exact(['WNoEviction']),
    'multi_peer_eviction': exact(['WNoMultiPeerEviction']),
    'reconsider_eviction': exact(['WNoReconEviction']),
    'shared_eviction': exact(['WNoSharedEviction']),
    'batch_eviction': exact(['WNoBatchEviction'], g=5, r=1000, peers=2, kinds='Batch'),
    'refines_reference': refines('Mixed', 3),
    'refines_reference_marks': refines('Shared', 4),
}

LINK_KINDS = {
    **KINDS,
    'TwoOutputs': ['K(3, 3426, {<<"P1", 0>>, <<"P1", 1>>})', 'K(2, 3590, {<<"P1", 1>>})'],
    'Small': ['K(1, 0, {})', 'K(2, 0, {<<"P1", 0>>})', 'K(10, 2278, {})', 'K(100, 3000, {<<"P1", 1>>, <<"P2", 0>>})'],
    'Wide': ['K(1, 0, {})', 'K(2, 0, {<<"P1", 0>>})', 'K(10, 40000, {})', 'K(25, 3000, {<<"P1", 1>>, <<"P2", 0>>})', 'K(100, 380000, {})'],
}
LINK_PARENTS = {**KIND_PARENTS, 'TwoOutputs': ['P1'], 'Small': ['P1', 'P2'], 'Wide': ['P1', 'P2']}


def link(kinds, g=3, r=4000, peers=3):
    return dict(kinds=kinds, g=g, r=r, peers=peers)


LINK_CFGS = {
    'own_parents': link('Mixed'),
    'own_parents_wide': link('Mixed', g=4, r=8000),
    'shared_parents': link('Shared', g=4),
    'two_outputs': link('TwoOutputs', g=4),
    'own_outputs_core': link('OwnOutputs', g=4),
    'max_weight_core': link('MaxWeight', g=2, r=404000, peers=2),
    'real_latency': link('Small', g=3000, r=404000, peers=197),
    'real_limits': link('Wide', g=3000, r=404000, peers=197),
}

MAX = {'eviction_g3r1': 'MaxOrphanEntries,MaxOrphanAnnouncers,MaxOrphanLatScore'}


def tset(xs):
    return '{' + ', '.join('"%s"' % x for x in xs) + '}'


def lines_of(c, parents):
    return ['MaxPeers = %d' % c['peers'], 'Kinds <- KindsDef', 'Parents = ' + tset(parents), 'G = %d' % c['g'], 'R = %d' % c['r']]


def write_mc(name, module, kinds, body=''):
    with open(D + 'MC_' + name + '.tla', 'w') as f:
        f.write('---- MODULE MC_%s ----\nEXTENDS %s\n' % (name, module))
        f.write('K(nin, wit, on) == [nin |-> nin, nout |-> 1, spk |-> 1, wit |-> wit, on |-> on]\n')
        f.write('KindsDef == {%s}\n%s====\n' % (', '.join(kinds), body))


def emit(name, c):
    if name in LINK_CFGS:
        write_mc(name, 'OrphanageLink', LINK_KINDS[c['kinds']])
        cfgmeta.emit_cfg(D, name, 'LinkSpec', lines_of(c, LINK_PARENTS[c['kinds']]),
                         ['HitAllowed'] + (['TypeOK', 'Canonical', 'WithinLimits', 'FitsIsHits'] if c['peers'] <= 3 else []),
                         type_inv=None, indent='    ')
        return
    lines = lines_of(c, KIND_PARENTS[c['kinds']])
    body = ''
    if c['broken']:
        body = BROKEN[c['broken']] + '\n'
        lines.append('%s <- %s' % (c['broken'], BROKEN[c['broken']].split('(')[0]))
    write_mc(name, c['module'], KINDS[c['kinds']], body)
    cfgmeta.emit_cfg(D, name, c['spec'], lines, [x for x in c['invs'] if x != 'TypeOK'], c['props'], indent='    ')


if __name__ == '__main__':
    broken = {k: c['broken'] for k, c in CFGS.items() if c['broken']}
    kind = {**{k: 'link_cal' for k in ('own_parents', 'own_parents_wide', 'shared_parents', 'max_weight_core', 'real_limits')}, **{k: 'mutant' for k in broken}}
    cfgmeta.run(D, {**CFGS, **LINK_CFGS}, emit, max_map=MAX, meta_all_only=True, kind=kind, mut=broken, bound=cfgmeta.bounds(MAX))
