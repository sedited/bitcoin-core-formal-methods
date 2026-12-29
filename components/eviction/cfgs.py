import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

FIELDS = ['ng', 'ping', 'tx', 'blk', 'relay', 'rel', 'bloom', 'local', 'net', 'noban', 'inb', 'pref']
BASE = dict(ng='{0}', ping='{0}', tx='{0}', blk='{0}', relay='{TRUE}', rel='{TRUE}', bloom='{FALSE}',
            local='{FALSE}', net='{"ipv4"}', noban='{FALSE}', inb='{TRUE}', pref='{FALSE}')
ISW = ['NoBanOn', 'OutOn', 'NetOn', 'PingOn', 'TxOn', 'BroOn', 'BlkOn', 'RatioOn', 'NetRatioOn', 'PreferOn',
       'TxCapOn', 'TxRelayOn']
INV_STATIC = ['NotProtectedKind', 'NetTopK', 'PingTopK', 'TxTopK', 'BroTopK', 'BlkTopK', 'NoneWhenFew',
              'EvictWhenMany', 'RatioHalf', 'NetCap', 'NetFill', 'ShareFloor', 'OldestSafe', 'PreferRespected',
              'PickRule']
INV_ATTACK = INV_STATIC + ['PingSafeKept', 'SomeHonest', 'TxOnlyRelay']


def rec(d):
    return '[' + ', '.join('%s |-> %s' % (f, d[f]) for f in FIELDS) + ']'


def dom(over, filt=None):
    d = dict(BASE, **over)
    body = '[' + ', '.join('%s : %s' % (f, d[f]) for f in FIELDS) + ']'
    return '{r \\in %s : %s}' % (body, filt) if filt else body


def inb(n=6, k=(1, 1, 1, 1, 1), over=None, filt=None, off=(), invs=None, attack=None, maxin=0, props=(), mod='Inbound'):
    return dict(kind='in', n=n, k=k, over=over or {}, filt=filt, off=off, invs=invs, attack=attack, maxin=maxin, props=props, mod=mod)


def honest(**kw):
    d = dict(ng='1', ping='1', tx='0', blk='0', relay='TRUE', rel='TRUE', bloom='FALSE', local='FALSE',
             net='"ipv4"', noban='FALSE', inb='TRUE', pref='FALSE')
    d.update({k: str(v) for k, v in kw.items()})
    return d


H3 = {'h2': honest(ng=2, ping=3), 'h3': honest(ng=1, ping=3), 'h1': honest(ng=1, ping=1)}
ADOM = dict(ng='{3, 4}', ping='{2}', tx='{0, 1}', blk='{0, 1}')
ADOMTX = dict(ADOM, ng='{3}', blk='{0}', relay='BOOLEAN')

OSW = ['ProtectOn', 'InflightOn', 'ExclMarkedOn', 'NetProtectOn', 'BlockTimeOn', 'GetHeadersOn', 'ReArmOn',
       'AnnUniqueOn', 'ExpireOn', 'ExtraEvictOn']


MODES = {'cs': (True, False, False, False, ['ProtCount', 'ProtectedNotEvicted', 'HonestNotChainSync', 'SyncBeforeEvict'], []),
         'ex': (False, True, True, True, ['ProtCount', 'ProtectedNotEvicted'],
                ['TargetKept', 'NotWhileDownloading', 'BlockKeepsFreshest', 'NetLast']),
         'all': (True, True, True, True, ['ProtCount', 'ProtectedNotEvicted', 'HonestNotChainSync', 'SyncBeforeEvict'],
                 ['TargetKept', 'NotWhileDownloading', 'BlockKeepsFreshest', 'NetLast'])}


def outb(peers, mode, mf=2, mb=1, mp=1, mw=1, off=(), invs=None, props=None, out_link=False, mod='Outbound', spec='Spec'):
    cs, ex, other, extra, i, pr = MODES[mode]
    return dict(kind='out', peers=peers, mf=mf, mb=mb, mp=mp, mw=mw, cs=cs, ex=ex, other=other, extra=extra,
                off=off, invs=i if invs is None else invs, props=pr if props is None else props, out_link=out_link, mod=mod, spec=spec)


F, B = 'full', 'block'
CS3 = {'f1': (F, 'n1', True), 'f2': (F, 'n1', False), 'b1': (B, 'n1', True)}
P4 = {'f1': (F, 'n1', True), 'f2': (F, 'n1', False), 'f3': (F, 'n1', False), 'b1': (B, 'n1', True)}
P4B = {'f1': (F, 'n1', True), 'b1': (B, 'n1', True), 'b2': (B, 'n1', False), 'b3': (B, 'n1', True)}
P4N = {'f1': (F, 'n1', True), 'f2': (F, 'n2', False), 'f3': (F, 'n2', False), 'b1': (B, 'n1', True)}
P3F = {'f1': (F, 'n1', True), 'f2': (F, 'n1', False), 'f3': (F, 'n1', False)}
P3FN = {'f1': (F, 'n1', True), 'f2': (F, 'n2', False), 'f3': (F, 'n2', False)}
P4FN = {'f1': (F, 'n1', True), 'f2': (F, 'n2', False), 'f3': (F, 'n2', False), 'f4': (F, 'n1', False)}
P3B = {'b1': (B, 'n1', True), 'b2': (B, 'n1', False), 'b3': (B, 'n1', True)}
P2F = {'f1': (F, 'n1', True), 'f2': (F, 'n1', False)}
P2FS = {'f1': (F, 'n1', False), 'f2': (F, 'n1', False)}
P2FB = {'f1': (F, 'n1', True), 'b1': (B, 'n1', False)}

NET = dict(net='{"ipv4", "onion", "i2p"}', local='BOOLEAN')
NET5 = '(r.local => r.net \\in {"ipv4", "onion"})'

CFGS = {
    'netgroup_ping_n6': inb(6, over=dict(ng='{1, 2, 3}', ping='{1, 2, 3}')),
    'netgroup_ping_n7': inb(7, k=(1, 2, 1, 1, 1), over=dict(ng='{1, 2}', ping='{1, 2, 3}')),
    'txblock_protect_n6': inb(6, over=dict(tx='{0, 1}', blk='{0, 1}', relay='BOOLEAN')),
    'blockrelay_only_n6': inb(6, k=(1, 1, 1, 2, 1), over=dict(blk='{0, 1}', relay='BOOLEAN', rel='BOOLEAN')),
    'txrelay_bloom_protect': inb(5, over=dict(tx='{0, 1}', relay='BOOLEAN', bloom='BOOLEAN', rel='BOOLEAN')),
    'protected_kinds_n6': inb(6, over=dict(noban='BOOLEAN', inb='BOOLEAN', pref='BOOLEAN')),
    'pick_by_netgroup': inb(6, k=(0, 0, 0, 0, 0), over=dict(ng='{1, 2, 3}', pref='BOOLEAN')),
    'final_pick_protected': inb(6, k=(1, 1, 0, 0, 0), over=dict(ng='{1, 2, 3}', ping='{1, 2}')),
    'net_ratio_n8': inb(8, k=(0, 0, 0, 0, 0), over=NET, filt=NET5),
    'net_ratio_n9': inb(9, k=(0, 0, 0, 0, 0), over=NET, filt=NET5),
    'local_onion_i2p': inb(12, k=(0, 0, 0, 0, 0), over=dict(net='{"i2p", "onion"}', local='BOOLEAN'),
                      filt='(r.local <=> r.net = "onion")'),
    'local_ipv4_onion': inb(12, k=(0, 0, 0, 0, 0), over=dict(net='{"ipv4", "onion"}', local='BOOLEAN'),
                      filt='(r.local <=> r.net = "ipv4")'),
    'net_ratio_cjdns': inb(8, k=(0, 0, 0, 0, 0), over=dict(net='{"ipv4", "i2p", "cjdns", "onion"}')),
    'net_ratio_protected': inb(7, k=(1, 1, 0, 0, 0), over=dict(net='{"ipv4", "onion"}', local='BOOLEAN')),
    'attack_three_honest': inb(attack=H3, over=ADOM, maxin=5, invs=INV_ATTACK),
    'single_netgroup_attack': inb(attack=H3, over=dict(ADOM, ng='{3}'), maxin=5, invs=INV_ATTACK),
    'attack_evicts_honest': inb(attack=H3, over=ADOM, maxin=5, invs=['AllHonestStay']),
    'tx_relay_attack': inb(attack=H3, over=ADOMTX, maxin=5, invs=INV_ATTACK + ['TxCapEnforceable']),
    'inbound_evicted': inb(6, over=dict(ng='{1, 2, 3}', ping='{1, 2, 3}'), invs=['NoEvict']),
    'net_ratio_protects': inb(8, k=(0, 0, 0, 0, 0), over=NET, filt=NET5, invs=['NoRatioNet']),
    'preferred_peer_picked': inb(6, k=(0, 0, 0, 0, 0), over=dict(ng='{1, 2, 3}', pref='BOOLEAN'), invs=['NoPrefPick']),
    'netgroup_tie_broken': inb(6, k=(0, 0, 0, 0, 0), over=dict(ng='{1, 2, 3}', pref='BOOLEAN'), invs=['NoTieBreak']),
    'honest_tx_evicted': inb(attack=H3, over=ADOMTX, maxin=5, invs=['NoTxEvict']),
    'txrelay_rule_off': inb(attack=H3, over=ADOMTX, maxin=5, off=('TxRelayOn',), invs=['TxOnlyRelay']),
    'noban_protect_off': inb(6, over=dict(noban='BOOLEAN'), off=('NoBanOn',), invs=['NotProtectedKind']),
    'outbound_protect_off': inb(6, over=dict(inb='BOOLEAN'), off=('OutOn',), invs=['NotProtectedKind']),
    'netgroup_protect_off': inb(6, over=dict(ng='{1, 2, 3}', ping='{1, 2, 3}'), off=('NetOn',), invs=['NetTopK']),
    'ping_protect_off': inb(6, over=dict(ng='{1, 2, 3}', ping='{1, 2, 3}'), off=('PingOn',), invs=['PingTopK']),
    'txtime_protect_off': inb(6, over=dict(tx='{0, 1}', blk='{0, 1}', relay='BOOLEAN'), off=('TxOn',), invs=['TxTopK']),
    'blockrelay_protect_off': inb(6, k=(1, 1, 1, 2, 1), over=dict(blk='{0, 1}', relay='BOOLEAN', rel='BOOLEAN'), off=('BroOn',),
                  invs=['BroTopK']),
    'blocktime_protect_off': inb(6, over=dict(tx='{0, 1}', blk='{0, 1}', relay='BOOLEAN'), off=('BlkOn',), invs=['BlkTopK']),
    'net_ratio_off': inb(8, k=(0, 0, 0, 0, 0), over=NET, filt=NET5, off=('RatioOn',), invs=['RatioHalf', 'OldestSafe']),
    'ratio_fill_off': inb(8, k=(0, 0, 0, 0, 0), over=NET, filt=NET5, off=('NetRatioOn',), invs=['NetFill']),
    'prefer_rule_off': inb(6, k=(0, 0, 0, 0, 0), over=dict(ng='{1, 2, 3}', pref='BOOLEAN'), off=('PreferOn',),
                     invs=['PreferRespected']),
    'attack_ping_off': inb(attack=H3, over=ADOM, maxin=5, off=('PingOn',), invs=['PingSafeKept']),
    'tx_cap_off': inb(attack=H3, over=ADOMTX, maxin=5, off=('TxCapOn',), invs=['TxCapEnforceable']),
    'chain_sync_eviction': outb(CS3, 'cs', mw=2),
    'chainsync_two_protected': outb(CS3, 'cs', mp=2, mw=2),
    'extra_full_eviction': outb(P3F, 'ex', mb=0),
    'extra_blockrelay_evict': outb(P3B, 'ex', mf=0, mb=2),
    'extra_nets_n3': outb(P3FN, 'ex', mb=0),
    'extra_nets_n4': outb(P4FN, 'ex', mb=0),
    'extra_full_block': outb(P4, 'ex'),
    'chainsync_and_extra': outb(CS3, 'all', mf=1, mw=1),
    'announce_order_eviction': outb(P2F, 'ex', mf=1, mb=0, mw=2, invs=['ProtCount', 'ProtectedNotEvicted', 'AnnStrict']),
    'tip_peer_evicted': outb(P4, 'ex', invs=[], props=['TipPeerRetained']),
    'last_net_evicted': outb(P4FN, 'ex', mb=0, invs=[], props=['NetLastActive']),
    'chain_sync_evicts': outb(CS3, 'cs', mw=2, invs=['NoChainSyncEvict'], props=[]),
    'protected_peer_live': outb(CS3, 'cs', mw=2, invs=['NoProtectedLive'], props=[]),
    'extra_full_outbound': outb(P4, 'ex', invs=['NoExtraFull'], props=[]),
    'extra_blockrelay_peer': outb(P3B, 'ex', mf=0, mb=2, invs=['NoExtraBlock'], props=[]),
    'block_time_swap': outb(P3B, 'ex', mf=0, mb=2, invs=['NoBlockTimeSwap'], props=[]),
    'chainsync_protect_off': outb(CS3, 'cs', mw=2, off=('ProtectOn',), invs=['ProtectedNotEvicted'], props=[]),
    'extra_protect_off': outb(P4, 'ex', off=('ProtectOn',), invs=['ProtectedNotEvicted'], props=[]),
    'getheaders_first_off': outb(CS3, 'cs', mw=2, off=('GetHeadersOn',), invs=['HonestNotChainSync'], props=[]),
    'chainsync_rearm_off': outb(CS3, 'cs', mw=2, off=('ReArmOn',), invs=['HonestNotChainSync'], props=[]),
    'inflight_guard_off': outb(P4, 'ex', off=('InflightOn',), invs=[], props=['NotWhileDownloading']),
    'marked_exclusion_off': outb(P4, 'ex', off=('ExclMarkedOn',), invs=[], props=['TargetKept']),
    'network_protect_off': outb(P4N, 'ex', off=('NetProtectOn',), invs=[], props=['NetLast']),
    'blocktime_rule_off': outb(P4B, 'ex', mf=1, mb=2, off=('BlockTimeOn',), invs=[], props=['BlockKeepsFreshest']),
    'unique_announcement_off': outb(P2F, 'ex', mf=1, mb=0, mw=2, off=('AnnUniqueOn',), invs=['AnnStrict'], props=[]),
    'netgroup_ping_n5': inb(5, k=(1, 1, 1, 1, 1), over=dict(ng='{1, 2}', ping='{1, 2}')),
    'txblock_protect_n5': inb(5, k=(1, 1, 1, 1, 1), over=dict(tx='{0, 1}', blk='{0, 1}', relay='BOOLEAN')),
    'blockrelay_only_n5': inb(5, k=(1, 1, 1, 2, 1), over=dict(blk='{0, 1}', relay='BOOLEAN', rel='BOOLEAN')),
    'protected_kinds_n5': inb(5, k=(1, 1, 1, 1, 1), over=dict(noban='BOOLEAN', inb='BOOLEAN', pref='BOOLEAN')),
    'netgroup_protect_core': inb(5, k=(1, 1, 1, 1, 1), over=dict(ng='{1, 2}', ping='{1, 2}'), off=('NetOn',), invs=[]),
    'ping_protect_core': inb(5, k=(1, 1, 1, 1, 1), over=dict(ng='{1, 2}', ping='{1, 2}'), off=('PingOn',), invs=[]),
    'prefer_rule_core': inb(6, k=(0, 0, 0, 0, 0), over=dict(ng='{1, 2, 3}', pref='BOOLEAN'), off=('PreferOn',), invs=[]),
    'txtime_protect_core': inb(5, k=(1, 1, 1, 1, 1), over=dict(tx='{0, 1}', blk='{0, 1}', relay='BOOLEAN'), off=('TxOn',), invs=[]),
    'blockrelay_protect_core': inb(5, k=(1, 1, 1, 2, 1), over=dict(blk='{0, 1}', relay='BOOLEAN', rel='BOOLEAN'), off=('BroOn',), invs=[]),
    'blocktime_protect_core': inb(5, k=(1, 1, 1, 1, 1), over=dict(tx='{0, 1}', blk='{0, 1}', relay='BOOLEAN'), off=('BlkOn',), invs=[]),
    'net_ratio_core': inb(7, k=(1, 1, 0, 0, 0), over=dict(net='{"ipv4", "onion"}', local='BOOLEAN'), off=('RatioOn',), invs=[]),
    'ratio_fill_core': inb(7, k=(1, 1, 0, 0, 0), over=dict(net='{"ipv4", "onion"}', local='BOOLEAN'), off=('NetRatioOn',), invs=[]),
    'noban_protect_core': inb(5, k=(1, 1, 1, 1, 1), over=dict(noban='BOOLEAN'), off=('NoBanOn',), invs=[]),
    'outbound_protect_core': inb(5, k=(1, 1, 1, 1, 1), over=dict(inb='BOOLEAN'), off=('OutOn',), invs=[]),
    'chainsync_protect_full': outb(P2F, 'cs', mf=2, mb=0, mp=1, mw=1, out_link=True),
    'chainsync_rearm_both': outb(P2FB, 'cs', mf=1, mb=1, mp=1, mw=2, out_link=True),
    'chainsync_protect_core': outb(P2F, 'cs', mf=2, mb=0, mp=1, mw=1, off=('ProtectOn',), invs=[], props=[], out_link=True),
    'getheaders_first_core': outb(P2F, 'cs', mf=2, mb=0, mp=1, mw=1, off=('GetHeadersOn',), invs=[], props=[], out_link=True),
    'chainsync_rearm_core': outb(P2FB, 'cs', mf=1, mb=1, mp=1, mw=2, off=('ReArmOn',), invs=[], props=[], out_link=True),
    'inbound_ref_pick': inb(5, k=(1, 1, 0, 0, 0), over=dict(ng='{1, 2}', pref='BOOLEAN'),
                           invs=['RefTypeOK', 'RefVictimEligible', 'RefHelpers'], props=['RefSpec'], mod='InboundRef'),
    'inbound_ref_attack': inb(attack=H3, over=ADOM, maxin=5,
                             invs=['RefTypeOK', 'RefVictimEligible', 'RefHelpers'], props=['RefSpec'], mod='InboundRef'),
    'outbound_ref_chainsync': outb(CS3, 'cs', mw=2,
                           invs=['RefTypeOK', 'RefProtCount', 'RefProtectedNotEvicted', 'RefHelpers'],
                           props=['RefSpec'], mod='OutboundRef'),
    'outbound_ref_extra': outb(P3F, 'ex', mb=0,
                           invs=['RefTypeOK', 'RefProtCount', 'RefProtectedNotEvicted', 'RefHelpers'],
                           props=['RefSpec'], mod='OutboundRef'),
    'live_chainsync_evict': outb(P2FS, 'cs', mf=2, mb=0, mp=1, mw=1,
                                 props=['StalePeerEvicted', 'MarkedPeerRemoved'], spec='LiveSpec'),
    'live_extra_full': outb(P3F, 'ex', mf=2, mb=0, mp=1, mw=1,
                            props=['TargetKept', 'NotWhileDownloading', 'BlockKeepsFreshest', 'NetLast',
                                   'ExtraFullEvicted', 'MarkedPeerRemoved'], spec='LiveSpec'),
    'live_extra_block': outb(P3B, 'ex', mf=0, mb=2, mp=0, mw=1,
                             props=['TargetKept', 'NotWhileDownloading', 'BlockKeepsFreshest', 'NetLast',
                                    'ExtraBlockEvicted', 'MarkedPeerRemoved'], spec='LiveSpec'),
    'chainsync_expire_off': outb(P2FS, 'cs', mf=2, mb=0, mp=1, mw=1, off=('ExpireOn',),
                                 props=['StalePeerEvicted'], spec='LiveSpec'),
    'extra_evict_off': outb(P3F, 'ex', mf=2, mb=0, mp=1, mw=1, off=('ExtraEvictOn',),
                            props=['TargetKept', 'NotWhileDownloading', 'BlockKeepsFreshest', 'NetLast',
                                   'ExtraFullEvicted'], spec='LiveSpec'),
}


def s(xs):
    return '{' + ', '.join('"%s"' % x for x in xs) + '}'


def fn(d):
    return '(' + ' @@ '.join('"%s" :> %s' % (k, v) for k, v in d.items()) + ')'


def write_in(name, c):
    if c['attack']:
        hs = list(c['attack'])
        att = ['a%d' % i for i in range(1, c['maxin'] - len(hs) + 2)]
        peers = hs + att
        hatt = fn({h: rec(c['attack'][h]) for h in hs})
        ngs = sorted({int(c['attack'][h]['ng']) for h in hs} |
                     {int(x) for x in dict(BASE, **c['over'])['ng'].strip('{}').split(',')})
        ng = '{' + ', '.join(map(str, ngs)) + '}'
        keys = '{f \\in [%s -> %s] : \\A x, y \\in %s : x # y => f[x] # f[y]}' % (ng, ng, ng)
        seq = '<<' + ', '.join('"%s"' % h for h in hs) + '>>'
        defs = dict(Peers=s(peers), Honest=s(hs), HAtt=hatt, Attack='TRUE', MaxIn=c['maxin'], PeerSeq=seq)
    else:
        peers = ['p%d' % i for i in range(1, c['n'] + 1)]
        keys = '{[g \\in 0..20 |-> g]}'
        seq = '<<' + ', '.join('"%s"' % p for p in peers) + '>>'
        defs = dict(Peers=s(peers), Honest='{}', HAtt='<<>>', Attack='FALSE', MaxIn=c['n'], PeerSeq=seq)
    defs['Dom'] = dom(c['over'], c['filt'])
    defs['TxCap'] = c['maxin'] // 2 if c['attack'] else 0
    defs['Keys'] = keys
    for kn, kv in zip(['KNet', 'KPing', 'KTx', 'KBro', 'KBlk'], c['k']):
        defs[kn] = kv
    for w in ISW:
        defs[w] = 'FALSE' if w in c['off'] else 'TRUE'
    cfgmeta.emit_mc(D, name, c.get('mod', 'Inbound'), defs, invs=INV_STATIC if c['invs'] is None else c['invs'], props=c.get('props', ()), tlc=True)


def write_out(name, c):
    ps = c['peers']
    defs = dict(Peers=s(ps), Kind=fn({p: '"%s"' % v[0] for p, v in ps.items()}),
                Net=fn({p: '"%s"' % v[1] for p, v in ps.items()}), Honest=s(p for p, v in ps.items() if v[2]),
                MaxFull=c['mf'], MaxBlock=c['mb'], MaxProtect=c['mp'], MaxWork=c['mw'],
                StartExtra='TRUE' if c['extra'] else 'FALSE', ChainSyncOn='TRUE' if c['cs'] else 'FALSE',
                ExtraOn='TRUE' if c['ex'] else 'FALSE', OtherOn='TRUE' if c['other'] else 'FALSE')
    for w in OSW:
        defs[w] = 'FALSE' if w in c['off'] else 'TRUE'
    extra = ()
    if c.get('out_link'):
        acts = ['Mine', 'StaleCheck', 'ExtraEvict', 'Expire']
        tla = []
        for p in ps:
            for op in ['Connect', 'Request', 'Deliver', 'Abort', 'Age', 'StartSync', 'Consider', 'Other', 'RemovePeer']:
                tla.append('%s_%s == TRUE /\\ %s("%s")' % (op, p, op, p))
                acts.append('%s_%s' % (op, p))
            tla.append('Headers_%s == TRUE /\\ \\E w \\in 0..MaxWork : Headers("%s", w)' % (p, p))
            acts.append('Headers_%s' % p)
        extra = cfgmeta.link_tla(acts, tla)
    cfgmeta.emit_mc(D, name, 'Outbound' if c.get('out_link') else c.get('mod', 'Outbound'), defs,
                    'LinkSpec' if c.get('out_link') else c.get('spec', 'Spec'), c['invs'], c['props'], extra, tlc=True)


W = {n: [i for i in c['invs'] or [] if i.startswith('No') and i not in INV_ATTACK] for n, c in CFGS.items()}
W.update({n: list(CFGS[n]['invs']) + list(CFGS[n]['props']) for n in ('attack_evicts_honest', 'tip_peer_evicted', 'last_net_evicted')})
cfgmeta.run(D, CFGS, lambda n, c: (write_in if c['kind'] == 'in' else write_out)(n, c),
            kind={'attack_evicts_honest': 'design', 'tip_peer_evicted': 'design', 'last_net_evicted': 'design'},
            mut={n: c['off'] for n, c in CFGS.items()}, witness=W)
