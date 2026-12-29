import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')
SAFE = ['NoWrongBlock', 'NoPunishHonest', 'NoAmbiguousUse', 'InflightOK']
SWITCHES = ['DupCheckOn', 'CollidedMarkOn', 'EarlyExitOn', 'MerkleCheckOn', 'WitnessCheckOn', 'FailedBenignOn',
            'FallbackOn', 'CapOn', 'BlockMutCheckOn', 'NullGuardOn', 'OptPunishOn',
            'UnsolDropOn', 'SenderOnlyClearOn', 'EqWorkCheckOn', 'ExWrapOn']
ALL_SCENS = ['distinct', 'xt1', 't1t2', 'wt2']
DEFAULT_OFF = []


def s(xs):
    return '{' + ', '.join('"%s"' % x for x in xs) + '}'


def cfg(peers=('h',), honest=('h',), hb=('h',), out=('h',), scens=ALL_SCENS, req=('cmpct', 'block'), adv=0, env=0,
        fetch=0, chan=2, extra=1, cap=3, off=(), on=(), inv=SAFE, props=(), live=False, eq_work=False):
    lines = ['SPECIFICATION ' + ('LiveSpec' if live else 'Spec'), 'CONSTANTS',
             '    Peers = ' + s(peers), '    Honest = ' + s(honest), '    HB = ' + s(hb), '    Outbound = ' + s(out),
             '    Scens = ' + s(scens), '    ReqKinds = ' + s(req), '    AdvBudget = %d' % adv,
             '    EnvBudget = %d' % env, '    FetchBudget = %d' % fetch, '    MaxChan = %d' % chan,
             '    MaxExtra = %d' % extra, '    MaxInflight = %d' % cap,
             '    EqualWork = %s' % ('TRUE' if eq_work else 'FALSE')]
    lines += ['    %s = %s' % (w, 'TRUE' if w in on else 'FALSE' if w in off or w in DEFAULT_OFF else 'TRUE')
              for w in SWITCHES]
    lines += ['INVARIANTS'] + ['    ' + i for i in ('TypeOK',) + tuple(inv)]
    if props:
        lines += ['PROPERTIES'] + ['    ' + p for p in props]
    lines.append('CHECK_DEADLOCK FALSE')
    return '\n'.join(lines) + '\n'


ADV = dict(peers=('h', 'a'), honest=('h',), hb=('h', 'a'), adv=2, extra=0)
TWO = dict(peers=('h', 'g'), honest=('h', 'g'), hb=('h', 'g'))
LIVE = dict(req=(), inv=(), props=('Delivered',), live=True)


def wit(inv=(), props=(), **kw):
    return cfg(inv=inv, props=props, **kw)


CFGS = {
    'honest_recon': cfg(env=1),
    'honest_recon_extra2': cfg(env=1, extra=2),
    'adv_inbound_cap3': cfg(out=('a',), **ADV),
    'adv_outbound_honest': cfg(out=('h',), **ADV),
    'adv_mempool_churn': cfg(out=('a',), env=1, **dict(ADV, adv=1)),
    'adv_inbound_cap1': cfg(out=('a',), cap=1, **ADV),
    'two_inbound_cap3': cfg(out=(), env=1, **TWO),
    'two_outbound_cap3': cfg(out=('g',), env=1, **TWO),
    'two_inbound_cap2': cfg(out=(), env=1, cap=2, **TWO),
    'two_outbound_cap2': cfg(out=('g',), env=1, cap=2, **TWO),
    'two_inbound_cap1': cfg(out=(), env=1, cap=1, **TWO),
    'ambiguous_global_use': cfg(env=1, inv=('NoAmbiguousUseGlobal',)),
    'global_use_noexit': cfg(env=1, off=('EarlyExitOn',), inv=('NoAmbiguousUseGlobal',)),
    'fetch_mempool_churn': cfg(req=('cmpct',), env=1, fetch=1),
    'fetch_static_mempool': cfg(req=('cmpct',), env=0, fetch=1),
    'fetch_static_one': cfg(req=('cmpct',), env=0, fetch=1, scens=('distinct',)),
    'fetch_churn_one': cfg(req=('cmpct',), env=1, fetch=1, scens=('distinct',)),
    'single_peer_delivery': cfg(**LIVE),
    'single_peer_churn': cfg(env=1, **LIVE),
    'two_peer_cap3': cfg(env=1, out=('g',), **dict(TWO, **LIVE)),
    'two_peer_cap1': cfg(env=1, out=(), cap=1, **dict(TWO, **LIVE)),
    'duplicate_detect_off': cfg(env=1, off=('DupCheckOn',)),
    'collided_mark_off': cfg(env=1, off=('CollidedMarkOn',)),
    'merkle_verify_off': cfg(out=('a',), off=('MerkleCheckOn',), **ADV),
    'witness_verify_off': cfg(env=1, off=('WitnessCheckOn',)),
    'failed_punished': cfg(env=1, off=('FailedBenignOn',)),
    'fallback_off': cfg(off=('FallbackOn',), **LIVE),
    'inflight_cap_off': cfg(out=('h', 'g'), cap=1, off=('CapOn',), **TWO),
    'block_mutation_off': cfg(out=('a',), off=('BlockMutCheckOn',), **ADV),
    'null_guard_off': cfg(out=('a',), off=('NullGuardOn',), inv=(), **dict(ADV, adv=3)),
    'invalid_cmpct_unpunished': cfg(out=('a',), cap=1, off=('OptPunishOn',), inv=(), props=('InvalidPunished',), **ADV),
    'unsol_blocktxn_kept': cfg(out=('h',), off=('UnsolDropOn',), inv=(), props=('NoUnsolicitedPb',),
                         **dict(ADV, hb=('h',), adv=1)),
    'clear_all_inflight': cfg(peers=('h', 'a'), hb=('h',), adv=2, scens=('distinct',), off=('SenderOnlyClearOn',), **LIVE),
    'adv_delivery_cap1': cfg(peers=('h', 'a'), hb=('h', 'a'), adv=1, cap=1, scens=('distinct',), **LIVE),
    'invalid_cmpct_punished': cfg(out=('a',), cap=1, inv=(), props=('InvalidPunished',), **ADV),
    'unsol_blocktxn_dropped': cfg(out=('h',), inv=(), props=('NoUnsolicitedPb',), **dict(ADV, hb=('h',), adv=1)),
    'adv_delivery_clear': cfg(peers=('h', 'a'), hb=('h',), adv=2, scens=('distinct',), **LIVE),
    'adv_delivery_cap3': cfg(peers=('h', 'a'), hb=('h', 'a'), adv=1, scens=('distinct',), **LIVE),
    'block_reconstructed': wit(inv=('WitHave',)),
    'peer_punished': wit(inv=('WitPunish',), out=('a',), **ADV),
    'fallback_full_block': wit(inv=('WitFallback',)),
    'short_id_collision': wit(inv=('WitCollided',)),
    'temporary_inflight_slot': wit(props=('NotTemp',), out=(), cap=1, **TWO),
    'temporary_slot_unused': wit(props=('NotTempNoUse',), out=(), cap=1, **TWO),
    'reserved_outbound_slot': wit(props=('NotReserved',), out=(), cap=2, **TWO),
    'syncing_peer': wit(props=('NotSyncing',), out=('a',), **ADV),
    'request_reset': wit(props=('NotReqReset',)),
    'init_failed': wit(props=('NotInitFailed',)),
    'stale_blocktxn': wit(props=('NotStaleTxn',)),
    'equal_work_cmpct': cfg(scens=('distinct',), req=('cmpct',), eq_work=True),
}

REF_CFGS = {
    'refinement_honest': cfg(scens=('distinct',), env=1,
                                inv=('RefTypeOK', 'RefInflightBound', 'RefNoWrongBlock', 'RefHaveClearsInflight', 'RefHelpers'),
                                props=('RefSpec',)),
    'refinement_equal_work': cfg(scens=('distinct',), req=('cmpct',), eq_work=True,
                                inv=('RefTypeOK', 'RefInflightBound', 'RefNoWrongBlock', 'RefHaveClearsInflight', 'RefHelpers'),
                                props=('RefSpec',)),
}


def cl_cfg(peers, honest, hb, out, scens=('distinct',), req=(), adv=0, env=0, fetch=0,
           chan=1, extra=0, cap=3, off=(), inv=SAFE, init_mp=None, init_ex=None, eq_work=False):
    return dict(peers=peers, honest=honest, hb=hb, out=out, scens=scens, req=req,
                adv=adv, env=env, fetch=fetch, chan=chan, extra=extra, cap=cap,
                off=off, inv=inv, init_mp=init_mp, init_ex=init_ex, eq_work=eq_work)


CL_MULTI = dict(peers=('h', 'g', 'a'), honest=('h', 'g'), hb=('h', 'g'), out=('h',),
                req=('cmpct', 'block'), adv=1, fetch=1, init_mp=('<<>>', '<<"t1">>'))
CL_FIRST = dict(peers=('h', 'a'), honest=('h',), hb=('h', 'a'), out=('h',),
                req=('cmpct',), adv=2, init_mp=('<<>>', '<<"t1", "w">>'))
CL_OUT = dict(peers=('p1', 'p2', 'p3', 'p4'), honest=('p1', 'p2', 'p3', 'p4'),
              hb=('p1', 'p2', 'p3', 'p4'), out=('p4',), init_mp=('<<>>',))
CL_CAP = dict(peers=('p1', 'p2', 'p3', 'a'), honest=('p1', 'p2', 'p3'),
              hb=('p1', 'p2', 'p3', 'a'), out=('p1', 'p2', 'p3'),
              adv=1, init_mp=('<<>>',))
CL_COLL = dict(peers=('h',), honest=('h',), hb=('h',), out=('h',),
               scens=('xt1', 't1t2', 'wt2'), extra=1)
CL_EQWORK = dict(peers=('h',), honest=('h',), hb=('h',), out=('h',),
                 req=('cmpct',), init_mp=('<<>>', '<<"t1", "t2">>'), eq_work=True)
CL_EXTRA = dict(peers=('h',), honest=('h',), hb=('h',), out=('h',),
                env=2, extra=3, init_mp=('<<>>',), init_ex=('<<"t1", "t2", "x">>',))

CL_CFGS = {
    'multi_peer_announce': cl_cfg(**dict(CL_MULTI, fetch=0)),
    'multi_peer_fetch': cl_cfg(**dict(CL_MULTI, peers=('h', 'g'), adv=0)),
    'first_inflight_adversary': cl_cfg(**CL_FIRST),
    'outbound_slot_reserved': cl_cfg(**CL_OUT),
    'inflight_over_cap': cl_cfg(**CL_CAP),
    'short_id_collisions': cl_cfg(**CL_COLL),
    'equal_work_core': cl_cfg(**CL_EQWORK),
    'extra_pool_core': cl_cfg(**CL_EXTRA),
    'collided_mark_core': cl_cfg(**CL_COLL, off=('CollidedMarkOn',), inv=()),
    'duplicate_detect_core': cl_cfg(**CL_FIRST, off=('DupCheckOn',), inv=()),
    'merkle_verify_core': cl_cfg(**CL_FIRST, off=('MerkleCheckOn',), inv=()),
    'witness_verify_core': cl_cfg(**CL_FIRST, off=('WitnessCheckOn',), inv=()),
    'failed_punished_core': cl_cfg(**CL_FIRST, off=('FailedBenignOn',), inv=()),
    'fallback_core': cl_cfg(**CL_FIRST, off=('FallbackOn',), inv=()),
    'block_mutation_core': cl_cfg(**CL_FIRST, off=('BlockMutCheckOn',), inv=()),
    'unsol_kept_core': cl_cfg(**CL_MULTI, off=('UnsolDropOn',), inv=()),
    'clearall_inflight_core': cl_cfg(**CL_FIRST, off=('SenderOnlyClearOn',), inv=()),
    'inflight_cap_core': cl_cfg(**CL_CAP, off=('CapOn',), inv=()),
    'cmpct_unpunished_core': cl_cfg(**CL_CAP, off=('OptPunishOn',), inv=()),
    'eqwork_verify_off': cl_cfg(**CL_EQWORK, off=('EqWorkCheckOn',), inv=()),
    'extra_wrap_core': cl_cfg(**CL_EXTRA, off=('ExWrapOn',), inv=()),
}


def emit_cl(name, c):
    defs = {
        'Peers': s(c['peers']), 'Honest': s(c['honest']), 'HB': s(c['hb']),
        'Outbound': s(c['out']), 'Scens': s(c['scens']), 'ReqKinds': s(c['req']),
        'AdvBudget': str(c['adv']), 'EnvBudget': str(c['env']), 'FetchBudget': str(c['fetch']),
        'MaxChan': str(c['chan']), 'MaxExtra': str(c['extra']), 'MaxInflight': str(c['cap']),
        'EqualWork': 'TRUE' if c['eq_work'] else 'FALSE',
    }
    for w in SWITCHES:
        defs[w] = 'FALSE' if w in c['off'] else 'TRUE'
    init_conds = ['Init']
    if c['init_mp'] is not None:
        init_conds.append('mempool \\in {%s}' % ', '.join(c['init_mp']))
    if c['init_ex'] is not None:
        init_conds.append('extra \\in {%s}' % ', '.join(c['init_ex']))
        init_conds.append('exIt = 0')
    extra = ['LinkInit == %s' % ' /\\ '.join(init_conds)]
    acts = []
    for p in c['peers']:
        for op in ['RecvCmpct', 'RecvBlockTxn', 'RecvBlock', 'HbAnnounce', 'Serve', 'AdvSend', 'FetchBlock']:
            extra.append('%s_%s == TRUE /\\ %s("%s")' % (op, p, op, p))
            acts.append('%s_%s' % (op, p))
        for k in ('cmpct', 'block'):
            extra.append('Request_%s_%s == TRUE /\\ Request("%s", "%s")' % (p, k, p, k))
            acts.append('Request_%s_%s' % (p, k))
    for t in ('t1', 't2', 'x', 'w'):
        for op in ['MpAdd', 'MpDel', 'ExAdd']:
            extra.append('%s_%s == TRUE /\\ %s("%s")' % (op, t, op, t))
            acts.append('%s_%s' % (op, t))
    cfgmeta.emit_mc(D, name, 'CmpctBlock', defs, 'LinkSpec', c['inv'], extra_tla=cfgmeta.link_tla(acts, extra, 'LinkInit'), tlc=True)


MAX = {
    'two_peer_cap3': 'MaxInFlightCmpct,MaxExtraPool,MaxPartialBlocks',
}


def emit_any(name, c):
    if name in CL_CFGS:
        emit_cl(name, c)
        return None
    with open(D + name + '.cfg', 'w') as f:
        f.write(c)
    return '%s:%s' % ('CmpctBlockRef' if name in REF_CFGS else 'CmpctBlock', name)


MUT = {n: [w for w in SWITCHES if '    %s = FALSE\n' % w in t] for n, t in CFGS.items()}
MUT.update({n: list(c['off']) for n, c in CL_CFGS.items()})
cfgmeta.run(D, {**CFGS, **REF_CFGS, **CL_CFGS}, emit_any, max_map=MAX,
            kind={'adv_delivery_cap1': 'design'}, prop={'adv_delivery_cap1': 'liveness'},
            mut=dict(MUT, global_use_noexit=''), fix={'global_use_noexit': 'EarlyExitOn=FALSE'},
            witness={n: [l.strip() for l in t.split('INVARIANTS\n')[1].splitlines()
                         if l.startswith(('    Wit', '    Not'))] for n, t in CFGS.items()})
