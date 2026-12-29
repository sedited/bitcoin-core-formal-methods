import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')
SAFETY = ['BlockOnly', 'NoBlackHole', 'OneAnswer', 'Format', 'Tokens', 'QueueCap', 'NoHonestIgnored',
          'NoDroppedQueue', 'NoRespLimited', 'NoSelfLimited', 'NoEcho', 'NoDup']
MUTS = ['MutGetaddrAll', 'MutNoBonus', 'MutNoOnce', 'MutAnswerOut', 'MutNoSetupCheck', 'MutNoCompat', 'MutNoCap',
        'MutEagerRefill', 'MutInboundEager', 'MutGetaddrNoSetup', 'MutGetaddrEarly', 'MutNoFairFlush',
        'MutFeelerRelay', 'MutSelfQueued', 'MutGetaddrSent', 'MutSelfNoCompat', 'MutNoRateLimit']
OBS = ['NoEcho', 'NoDup']


def cfg(conns, honest=None, selfs=None, addrs=None, v2only=(), stale=(), v1=(), ibd=(), addrman=None, K=2,
        relaymax=1, ann=1, reann=None, refill=0, advget=0, advaddr=0, mut=(), drop=(), props=(), only=None, add=(), mod='AddrRelay',
        cost_opts=None):
    nodes = sorted({n for c in conns for n in c[:2]})
    honest = nodes if honest is None else honest
    selfs = {n: 's' + n[1:] for n in nodes if n in honest} if selfs is None else selfs
    addrs = sorted(set(selfs.values()) | {a for v in (addrman or {}).values() for a in v}) if addrs is None else addrs
    reann = max(0, (ann - 1) * 2 * len(conns)) if reann is None else reann
    return dict(nodes=nodes, honest=honest, conns=conns, selfs=selfs, addrs=addrs, v2only=v2only, stale=stale,
                v1=v1, ibd=ibd, addrman=addrman or {}, K=K, relaymax=relaymax, ann=ann, reann=reann, refill=refill,
                advget=advget, advaddr=advaddr, mut=mut, drop=drop, props=props, only=only, add=add, mod=mod,
                cost_opts=cost_opts)


F, B, FE, AF = 'full', 'block', 'feeler', 'addrfetch'
PAIR = [('n1', 'n2', F)]
CYCLE = [('n1', 'n2', F), ('n2', 'n3', F), ('n3', 'n1', F)]
BLK = [('n1', 'n2', B), ('n1', 'n3', F), ('n3', 'n2', F)]
CHAIN = [('n3', 'n1', F), ('n1', 'n2', F)]
ADVIN = [('n3', 'n1', F), ('n1', 'n2', F)]
V1 = [('n1', 'n2', F), ('n3', 'n2', F), ('n1', 'n3', F)]
LIVE = ('Quiesce', 'Spread')

ROUNDS = {
    'a1': {
        'pair_stale_addr': cfg(PAIR, addrman={'n2': ['x']}, stale=['x'], props=LIVE + ('FirstSelfAlone',)),
        'pair_two_announcements': cfg(PAIR, addrman={'n2': ['x']}, stale=['x'], ann=2, refill=2, props=('Quiesce',)),
        'pair_fresh_addrs': cfg(PAIR, addrman={'n2': ['x'], 'n1': ['y']}, props=LIVE),
        'full_relay_cycle': cfg(CYCLE, drop=OBS, props=('FreshRelayed', 'FirstSelfAlone')),
        'cycle_two_announcements': cfg(CYCLE, ann=2, reann=2, refill=1, drop=OBS),
        'block_relay_triangle': cfg(BLK, addrman={'n2': ['x']}, drop=OBS),
        'v1_peer_v2only': cfg(V1, v1=['n2'], v2only=['s1'], drop=OBS),
        'ibd_node_fed': cfg(CHAIN, ibd=['n1'], drop=OBS + ['NoSelfLimited']),
        'ibd_two_refills': cfg(CHAIN, ibd=['n1'], refill=2, drop=OBS + ['NoSelfLimited']),
        'advin_getaddr_addrs': cfg(ADVIN, honest=['n1', 'n2'], addrs=['s1', 's2', 'x'], advget=2, advaddr=2, drop=OBS),
        'advout_full_relay': cfg([('n1', 'n3', F), ('n2', 'n1', F)], honest=['n1', 'n2'], addrs=['s1', 's2', 'x'],
                             advget=1, advaddr=2, drop=OBS),
        'advout_block_relay': cfg([('n1', 'n3', B), ('n2', 'n1', F)], honest=['n1', 'n2'], addrs=['s1', 's2', 'x'],
                              advget=1, advaddr=2, drop=OBS),
        'advin_rate_bound': cfg(ADVIN, honest=['n1', 'n2'], addrs=['s1', 's2', 'x'], advget=1, advaddr=1, drop=OBS,
                         add=['RateBound']),
        'advin_getaddr_only': cfg(ADVIN, honest=['n1', 'n2'], addrs=['s1', 's2'], advget=2, advaddr=0, drop=OBS),
        'advout_full_oneaddr': cfg([('n1', 'n3', F), ('n2', 'n1', F)], honest=['n1', 'n2'], addrs=['s1', 's2', 'x'],
                               advget=1, advaddr=1, drop=OBS),
        'advout_block_oneaddr': cfg([('n1', 'n3', B), ('n2', 'n1', F)], honest=['n1', 'n2'], addrs=['s1', 's2', 'x'],
                                advget=1, advaddr=1, drop=OBS),
        'addrfetch_connection': cfg([('n1', 'n2', AF), ('n3', 'n2', F)], addrman={'n2': ['x', 'y']}, stale=['x'], drop=OBS),
        'feeler_connection': cfg([('n1', 'n2', FE), ('n1', 'n3', F)], addrman={'n2': ['x']}, drop=OBS),
        'cycle_liveness': cfg(CYCLE, drop=OBS, props=LIVE),
        'triangle_liveness': cfg(BLK, drop=OBS, props=LIVE),
    },
    'obs': {
        'cycle_self_twice': cfg(CYCLE, drop=['NoEcho']),
        'cycle_addr_echoed': cfg(CYCLE, ann=2, refill=1, drop=['NoDup']),
        'chain_addr_echoed': cfg(CHAIN + [('n2', 'n3', F)], drop=['NoDup']),
        'ibd_self_ratelimited': cfg(CHAIN, ibd=['n1'], drop=OBS),
        'ibd_self_unspread': cfg(CHAIN, ibd=['n1'], drop=OBS + ['NoSelfLimited'], props=('Spread',)),
    },
    'cal': {
        'getaddr_nonrelay_out': cfg(BLK, mut=['MutGetaddrAll'], drop=OBS),
        'no_token_bonus': cfg(PAIR, addrman={'n2': ['x', 'y']}, mut=['MutNoBonus']),
        'repeated_getaddr_answers': cfg(ADVIN, honest=['n1', 'n2'], addrs=['s1', 's2', 'x'], advget=2, advaddr=0,
                        mut=['MutNoOnce'], drop=OBS),
        'answer_on_outbound': cfg([('n1', 'n3', F), ('n2', 'n1', F)], honest=['n1', 'n2'], addrs=['s1', 's2', 'x'],
                           advget=1, advaddr=0, mut=['MutAnswerOut'], drop=OBS),
        'addr_on_blockrelay': cfg([('n1', 'n3', B), ('n2', 'n1', F)], honest=['n1', 'n2'], addrs=['s1', 's2', 'x'],
                         advget=0, advaddr=1, mut=['MutNoSetupCheck'], drop=OBS),
        'v2addr_to_v1peer': cfg(V1, v1=['n2'], v2only=['s1'], mut=['MutNoCompat'], only=['Format']),
        'uncapped_addr_queue': cfg(CHAIN, addrman={'n1': ['x']}, K=1, mut=['MutNoCap'], only=['QueueCap']),
        'refill_before_connect': cfg(PAIR, refill=1, mut=['MutEagerRefill'], only=['Tokens']),
        'inbound_relay_early': cfg(BLK, mut=['MutInboundEager'], only=['NoBlackHole']),
        'inbound_early_drops': cfg(CYCLE, mut=['MutInboundEager'], only=['NoDroppedQueue']),
        'answer_without_setup': cfg(PAIR, mut=['MutGetaddrNoSetup'], only=['NoBlackHole']),
        'getaddr_before_verack': cfg(PAIR, mut=['MutGetaddrEarly'], only=['NoHonestIgnored']),
        'relay_on_feeler': cfg([('n1', 'n2', FE), ('n1', 'n3', F)], addrman={'n2': ['x']}, mut=['MutFeelerRelay'],
                             only=['BlockOnly']),
        'v2self_to_v1peer': cfg(V1, v1=['n2'], v2only=['s1'], mut=['MutSelfNoCompat'], only=['Format']),
        'getaddr_marks_sent': cfg(CYCLE, mut=['MutGetaddrSent'], only=[], props=('FreshRelayed',)),
        'no_addr_ratelimit': cfg(ADVIN, honest=['n1', 'n2'], addrs=['s1', 's2', 'x'], advget=1, advaddr=1,
                             mut=['MutNoRateLimit'], only=['RateBound']),
        'self_announce_queued': cfg(PAIR, addrman={'n2': ['x']}, stale=['x'], mut=['MutSelfQueued'], only=[],
                            props=('FirstSelfAlone',)),
        'unfair_flush': cfg(PAIR, addrman={'n2': ['x'], 'n1': ['y']}, ann=2, mut=['MutNoFairFlush'], only=[],
                         props=('Quiesce',)),
    },
    'wit': {
        'v2_addr_delivered': cfg(V1, v1=['n2'], v2only=['s1'], only=['WNoV2Addr']),
        'token_bonus_used': cfg(PAIR, only=['WNoBonusFull']),
        'relay_queue_full': cfg(PAIR, addrman={'n2': ['x', 'y']}, only=['WNoQueueFull']),
        'addr_third_hand': cfg(CHAIN, only=['WNoThirdHand']),
        'getaddr_answered': cfg(PAIR, addrman={'n2': ['x'], 'n1': ['y']}, only=['WNoAnswer']),
        'block_relay_up': cfg(BLK, only=['WNoBlockUp']),
        'addrfetch_completes': cfg([('n1', 'n2', AF), ('n3', 'n2', F)], addrman={'n2': ['x', 'y']}, stale=['x'],
                           only=['WNoFetchDone']),
        'inbound_relay_enabled': cfg(PAIR, only=['WNoInboundRelay']),
    },
    'link': {
        'pair_full_relay': cfg(PAIR, K=1000, relaymax=10),
        'chain_of_three': cfg(CHAIN, K=1000, relaymax=10, drop=OBS),
        'block_full_peers': cfg([('n1', 'n2', B), ('n1', 'n3', F)], K=1000, relaymax=10, drop=OBS),
        'v1_peer_v2self': cfg([('n1', 'n2', F), ('n3', 'n1', F)], v1=['n2'], v2only=['s3'], K=1000, relaymax=10, drop=OBS),
        'lone_feeler': cfg([('n1', 'n2', FE)], K=1000, relaymax=10, drop=OBS),
        'addrfetch_to_adversary': cfg([('n1', 'n2', AF)], honest=['n1'], selfs={'n1': 'none'}, addrs=['x', 'y'], advaddr=1, K=1000,
                       relaymax=10, drop=OBS),
        'advin_addr_rate': cfg([('n3', 'n1', F)], honest=['n1'], selfs={'n1': 'none'}, addrs=['x', 'y'], advget=1, advaddr=2,
                          K=1000, relaymax=10, drop=OBS),
        'advin_refill_rate': cfg([('n3', 'n1', F)], honest=['n1'], selfs={'n1': 'none'}, addrs=['x', 'y', 'z'], advaddr=1,
                            refill=1, K=1000, relaymax=10, drop=OBS),
        'getaddr_v2addr_answer': cfg([('n3', 'n1', F)], honest=['n1'], selfs={'n1': 'none'}, addrs=['x', 'y'], v2only=['x'],
                                     addrman={'n1': ['x', 'y']}, advget=1, K=1000, relaymax=10, drop=OBS),
        'advout_block_addr': cfg([('n1', 'n3', B)], honest=['n1'], selfs={'n1': 'none'}, addrs=['x'], advaddr=1, K=1000,
                                 relaymax=10, drop=OBS),
        'pair_v2self_v1peer': cfg(PAIR, v1=['n2'], v2only=['s1'], K=1000, relaymax=10, drop=OBS),
        'advin_stale_relay': cfg([('n3', 'n1', F), ('n1', 'n2', F)], honest=['n1', 'n2'],
                                 selfs={'n1': 'none', 'n2': 'none'}, addrs=['x', 'y'], stale=['x'], advaddr=1,
                                 K=1000, relaymax=10, drop=OBS),
        'advin_known_dedup': cfg([('n3', 'n1', F)], honest=['n1'], selfs={'n1': 'none'}, addrs=['y'],
                                 addrman={'n1': ['y']}, advget=1, advaddr=1, K=1000, relaymax=10, drop=OBS),
    },
    'linkcal': {
        'getaddr_nonrelay_core': cfg([('n1', 'n2', B), ('n1', 'n3', F)], K=1000, relaymax=10, mut=['MutGetaddrAll'], only=[]),
        'addr_blockrelay_core': cfg([('n1', 'n3', B)], honest=['n1'], selfs={'n1': 'none'}, addrs=['x'], advaddr=1, K=1000,
                             relaymax=10, mut=['MutNoSetupCheck'], only=[]),
        'v2addr_v1peer_core': cfg([('n1', 'n2', F), ('n3', 'n1', F)], v1=['n2'], v2only=['s3'], K=1000, relaymax=10,
                              mut=['MutNoCompat'], only=[]),
        'before_verack_core': cfg(PAIR, K=1000, relaymax=10, mut=['MutGetaddrEarly'], only=[]),
        'no_ratelimit_core': cfg([('n3', 'n1', F)], honest=['n1'], selfs={'n1': 'none'}, addrs=['x', 'y'], advget=1,
                                 advaddr=2, K=1000, relaymax=10, mut=['MutNoRateLimit'], only=[]),
        'v2self_v1peer_core': cfg(PAIR, v1=['n2'], v2only=['s1'], K=1000, relaymax=10, mut=['MutSelfNoCompat'], only=[]),
        'getaddr_v2addr_core': cfg([('n3', 'n1', F)], honest=['n1'], selfs={'n1': 'none'}, addrs=['x', 'y'], v2only=['x'],
                                   addrman={'n1': ['x', 'y']}, advget=1, K=1000, relaymax=10, mut=['MutNoCompat'], only=[]),
    },
    'ref': {
        'pair_refines_ref': cfg(PAIR, addrman={'n2': ['x']}, stale=['x'],
                                 only=['RefTypeOK', 'RefQueueCap', 'RefHelpers'],
                                 props=('RefSpec',), mod='AddrRelayRef'),
        'block_refines_ref': cfg(BLK, addrman={'n2': ['x']},
                                  only=['RefTypeOK', 'RefQueueCap', 'RefHelpers'],
                                  props=('RefSpec',), mod='AddrRelayRef'),
        'v1_refines_ref': cfg(V1, v1=['n2'], v2only=['s1'],
                               only=['RefTypeOK', 'RefQueueCap', 'RefHelpers'],
                               props=('RefSpec',), mod='AddrRelayRef'),
        'fetch_refines_ref': cfg([('n1', 'n2', AF), ('n3', 'n2', F)], addrman={'n2': ['x', 'y']}, stale=['x'],
                                  only=['RefTypeOK', 'RefQueueCap', 'RefHelpers'],
                                  props=('RefSpec',), mod='AddrRelayRef'),
    },
}


def s(xs):
    return '{' + ', '.join('"%s"' % x for x in xs) + '}'


def fn(d, dom, default=None, val=lambda v: '"%s"' % v):
    return '(' + ' @@ '.join('"%s" :> %s' % (k, val(d[k]) if k in d else default) for k in dom) + ')'


def write(name, c):
    is_link = name in LINK
    cn = ['c%d' % (i + 1) for i in range(len(c['conns']))]
    invs = ['TypeOK'] + (SAFETY if c['only'] is None else c['only']) + list(c['add'])
    kept_invs = [i for i in invs if i not in c['drop']]
    track_obs = any(x in kept_invs or x in c['props'] for x in ('NoEcho', 'NoDup', 'RateBound', 'FirstSelfAlone'))
    defs = {
        'Nodes': s(c['nodes']), 'Honest': s(c['honest']), 'Conns': s(cn),
        'From': fn({k: v[0] for k, v in zip(cn, c['conns'])}, cn),
        'To': fn({k: v[1] for k, v in zip(cn, c['conns'])}, cn),
        'Type': fn({k: v[2] for k, v in zip(cn, c['conns'])}, cn),
        'Addrs': s(c['addrs']), 'Self': fn(c['selfs'], c['nodes'], '"none"'),
        'V2Only': s(c['v2only']), 'StaleAddrs': s(c['stale']), 'V1Nodes': s(c['v1']), 'IBDNodes': s(c['ibd']),
        'InitAddrman': fn(c['addrman'], c['nodes'], '{}', s),
        'K': c['K'], 'RelayMax': c['relaymax'], 'MaxAnn': c['ann'], 'MaxReann': c['reann'], 'MaxRefill': c['refill'],
        'MaxAdvGet': c['advget'], 'MaxAdvAddr': c['advaddr'],
        'TrackLink': 'TRUE' if is_link else 'FALSE',
        'TrackObs': 'TRUE' if track_obs else 'FALSE',
    }
    for m in MUTS:
        defs[m] = 'TRUE' if m in c['mut'] else 'FALSE'
    extra = []
    if is_link:
        acts = []
        for cname in cn:
            for d in ('o', 'i'):
                ep = '<<"%s", "%s">>' % (cname, d)
                for op in ('Recv', 'Announce', 'Flush', 'Refill', 'AdvSend', 'AdvRecv'):
                    aname = '%s_%s_%s' % (op, cname, d)
                    extra.append('%s == TRUE /\\ %s(%s)' % (aname, op, ep))
                    acts.append(aname)
        for n in c['nodes']:
            aname = 'LeaveIBD_%s' % n
            extra.append('%s == TRUE /\\ LeaveIBD("%s")' % (aname, n))
            acts.append(aname)
        extra = cfgmeta.link_tla(acts, extra)
    cfgmeta.emit_mc(D, name, c['mod'], defs, 'LinkSpec' if is_link else 'Spec', kept_invs, c['props'], extra, type_inv=None, tlc=True)


want = sys.argv[1:] or list(ROUNDS)
LINK = cfgmeta.link_rows(D)
for r, cs in ROUNDS.items():
    for name, c in cs.items():
        write(name, c)

out = ['MC_%s:%s' % (n, n) for r in want if r in ROUNDS for n in ROUNDS[r]]
print(' '.join(out))
cfgmeta.write(D, kind={'ibd_self_unspread': 'design'},
              witness={n: [i for i in OBS + ['NoSelfLimited'] if i not in c['drop']] for n, c in ROUNDS['obs'].items()})
