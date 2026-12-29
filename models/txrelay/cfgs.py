import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')
SAFE = ['NoInvalidRelay', 'InvOnce', 'NoEcho', 'ReqOnce', 'NoFee', 'OneInFlight', 'HonestServes', 'NoUnannouncedServe', 'DelayBound']

LINE = (['n1', 'n2', 'n3'], [('n1', 'n2'), ('n2', 'n3')])
TRI = (['n1', 'n2', 'n3'], [('n1', 'n2'), ('n2', 'n3'), ('n3', 'n1')])
PAIR = (['n1', 'n2'], [('n1', 'n2')])
PAIRIN = (['n1', 'n2'], [('n2', 'n1')])
SOLO = (['n1'], [])


def s(xs):
    return '{' + ', '.join('"%s"' % x for x in xs) + '}'


def tup(xs):
    return '{' + ', '.join('<<%s>>' % ', '.join('"%s"' % y for y in x) for x in xs) + '}'


def fn(d):
    return '(' + ' @@ '.join('"%s" :> "%s"' % kv for kv in d.items()) + ')'


def cfg(top, adv=(), aout=(), txs=None, bad=(), par=None, low=(), ff=(), txid=(), fresh=(), noban=False, rebro=False, kin=2,
        kout=1, g=3, np_=1, td=1, budget=0, agemax=20, bound=20, mut='none', advgd=False, blktxs=(), inv=SAFE, props=(), live=False, link=False):
    h, out = top
    txs = txs or {'t1': 'n1'}
    par = par or {}
    out = list(out) + list(aout)
    defs = {
        'H': s(h), 'A': s(adv), 'Out': tup(out), 'Txs': s(txs), 'Bad': s(bad),
        'Par': fn({t: par.get(t, 'none') for t in txs}), 'Origin': fn(txs), 'Low': s(low), 'FF': tup(ff),
        'TxidL': tup(txid), 'Fresh': tup(fresh), 'NoBan': 'TRUE' if noban else 'FALSE', 'Rebro': 'TRUE' if rebro else 'FALSE', 'Kin': kin, 'Kout': kout,
        'G': g, 'NP': np_, 'TD': td, 'Budget': budget, 'AgeMax': agemax, 'Bound': bound, 'Mut': '"%s"' % mut,
        'AdvGD': 'TRUE' if advgd else 'FALSE', 'BlkTxs': s(blktxs),
    }
    return (defs, list(inv), list(props), 'link' if link else live)


ADV1 = dict(adv=['a'], aout=[('n2', 'a'), ('n1', 'a')])
ADV2 = dict(adv=['a', 'b'], aout=[('n2', 'a'), ('n2', 'b'), ('n1', 'a'), ('n1', 'b')])
ADV1IN = dict(adv=['a'], aout=[('a', 'n2'), ('n1', 'a')])
PREF = (['n1', 'n2', 'n3'], [('n2', 'n1'), ('n2', 'n3')])
SPY = dict(adv=['a'], aout=[('n1', 'a'), ('n2', 'a'), ('n3', 'a')])
ORPH = dict(txs={'t1': 'n1', 't2': 'n1'}, par={'t2': 't1'})
ORPH2 = dict(txs={'t1': 'n1', 't2': 'n1', 't3': 'n1'}, par={'t2': 't1', 't3': 't2'})
BADTX = dict(txs={'t1': 'n1', 'x': 'a'}, bad=['x'])
ADVGD = dict(adv=['a'], aout=[('n1', 'a')], txs={'t1': 'n1', 't3': 'n1'}, blktxs=['t1'], advgd=True)

LK = dict(g=1, np_=1, td=1, kin=1, kout=1, agemax=6, bound=6, inv=[], link=True)


def lk(top, **k):
    d = dict(LK)
    d.update(k)
    return cfg(top, **d)


CFGS = {
    'line_core': lk(LINE),
    'triangle_core': lk(TRI),
    'line_orphan_core': lk(LINE, **ORPH),
    'line_adversary_core': lk(LINE, budget=2, **ADV1),
    'pair_adversary_core': lk(PAIR, budget=2, **ADV1),
    'hub_inbound_adversary': lk(PREF, budget=2, **ADV1IN),
    'pair_inbound_adversary': lk(PAIRIN, budget=2, **ADV1IN),
    'line_invalid_core': lk(LINE, budget=1, adv=['a'], aout=[('n2', 'a'), ('n1', 'a')], **BADTX),
    'pair_invalid_core': lk(PAIR, budget=1, adv=['a'], aout=[('n2', 'a')], **BADTX),
    'orphan_noban_core': lk(LINE, noban=True, **ORPH),
    'noban_ignored': lk(LINE, noban=True, mut='nonoban'),
    'never_expires_core': lk(LINE, budget=2, mut='noexpire', **ADV1),
    'inv_unfiltered_core': lk(TRI, mut='nofilter'),
    'sender_unknown_core': lk(TRI, mut='noaddknown'),
    'invalid_relayed_core': lk(LINE, budget=1, mut='relayinvalid', adv=['a'], aout=[('n2', 'a'), ('n1', 'a')], **BADTX),
    'pair_invalid_relayed': lk(PAIR, budget=1, mut='relayinvalid', adv=['a'], aout=[('n2', 'a')], txs={'x': 'a'}, bad=['x']),
    'solo_adversary_getdata': lk(SOLO, budget=3, **ADVGD),
    'unannounced_served_core': lk(SOLO, budget=2, mut='serve_unannounced', **ADVGD),
    'pair_adv_orphan_core': lk(PAIR, budget=1, **ADV1, **ORPH),
    'orph_ann_cal': lk(PAIR, budget=1, mut='noorphann', **ADV1, **ORPH),
    'pair_bad_orphan_core': lk(PAIR, budget=1, adv=['a'], aout=[('n2', 'a')], txs={'t1': 'n1', 'xb': 'a'}, bad=['xb'], par={'xb': 't1'}),
    'pair_rej_parent_core': lk(SOLO, budget=2, adv=['a'], aout=[('n1', 'a')], txs={'x': 'a', 'xc': 'a'}, bad=['x'], par={'xc': 'x'}),
    'line_txid_core': lk(LINE, txid=[('n2', 'n3')], txs={'t1': 'n3'}),
    'pair_txid_core': lk(PAIR, txid=[('n1', 'n2')], txs={'t1': 'n1'}),
    'txid_delay_ignored': lk(LINE, txid=[('n2', 'n3')], txs={'t1': 'n3'}, mut='notxiddelay'),
    'ann_ret_cal': lk(TRI, mut='ann_ret_false'),

    'pair': cfg(PAIR),
    'pair_inbound': cfg(PAIRIN),
    'pair_orphan_chain': cfg(PAIR, **ORPH2),
    'line': cfg(LINE),
    'triangle': cfg(TRI),
    'triangle_rebroadcast': cfg(TRI, rebro=True),
    'line_orphan': cfg(LINE, **ORPH),
    'triangle_orphan': cfg(TRI, **ORPH),
    'line_txid_relay': cfg(LINE, txid=[('n1', 'n2')]),
    'line_feefilter': cfg(LINE, txs={'t1': 'n1', 't2': 'n1'}, low=['t2'], ff=[('n2', 'n3')]),
    'line_adversary': cfg(LINE, budget=3, **ADV1),
    'line_inbound_adversary': cfg(LINE, budget=3, **ADV1IN),
    'line_invalid': cfg(LINE, budget=3, adv=['a'], aout=[('n2', 'a')], **BADTX),
    'line_adversary_orphan': cfg(LINE, budget=3, **ADV1, **ORPH),
    'line_two_adversaries': cfg(LINE, budget=4, **ADV2),
    'triangle_spy': cfg(TRI, budget=1, **SPY),
    'pair_noban': cfg(PAIR, noban=True),
    'line_noban': cfg(LINE, noban=True),
    'triangle_noban': cfg(TRI, noban=True),
    'rebroadcast_noban': cfg(TRI, noban=True, rebro=True),
    'orphan_noban': cfg(LINE, noban=True, **ORPH),
    'line_adversary_noban': cfg(LINE, noban=True, budget=3, **ADV1),
    'inbound_adversary_noban': cfg(LINE, noban=True, budget=3, **ADV1IN),
    'pair_adversary_getdata': cfg(PAIR, budget=2, **ADVGD),
    'pair_bad_orphan': cfg(PAIR, budget=1, adv=['a'], aout=[('n2', 'a')], txs={'t1': 'n1', 'xb': 'a'}, bad=['xb'], par={'xb': 't1'}),
    'pair_bad_orphan_relayed': cfg(PAIR, budget=1, adv=['a'], aout=[('n2', 'a')], txs={'t1': 'n1', 'xb': 'a'}, bad=['xb'], par={'xb': 't1'}, mut='relayinvalid', inv=['NoInvalidRelay']),
    'delay_line': cfg(LINE, inv=['DelayBound'], bound=4),
    'delay_adversary_g3': cfg(LINE, budget=2, inv=['DelayBound'], bound=7, **ADV1),
    'delay_inbound_adversary': cfg(LINE, budget=2, inv=['DelayBound'], bound=7, **ADV1IN),
    'delay_adversary_g5': cfg(LINE, budget=2, g=5, inv=['DelayBound'], bound=9, **ADV1),
    'delay_two_adversaries': cfg(LINE, budget=2, inv=['DelayBound'], bound=10, **ADV2),
    'delay_hub_outbound': cfg(PREF, inv=['DelayBound'], bound=7),
    'delay_hub_inbound': cfg(PREF, budget=2, inv=['DelayBound'], bound=7, **ADV1IN),
    'delay_line_noban': cfg(LINE, noban=True, inv=['DelayBound'], bound=0),
    'delivery_line': cfg(LINE, live=True, props=['Delivery']),
    'delivery_line_orphan': cfg(LINE, live=True, props=['Delivery'], **ORPH),
    'delivery_one_adversary': cfg(LINE, budget=2, live=True, props=['Delivery'], **ADV1),
    'delivery_line_noban': cfg(LINE, noban=True, live=True, props=['Delivery']),
    'delivery_never_expires': cfg(LINE, budget=2, mut='noexpire', live=True, props=['Delivery'], **ADV1),
    'delivery_no_reconsider': cfg(LINE, mut='noreconsider', live=True, props=['Delivery'], **ORPH),
    'delivery_no_rebroadcast': cfg(LINE, fresh=[('n1', 'n2')], rebro=True, mut='norebro', live=True, props=['Delivery']),
    'inv_unfiltered': cfg(TRI, rebro=True, mut='nofilter', inv=['InvOnce']),
    'sender_unknown': cfg(TRI, mut='noaddknown', inv=['NoEcho']),
    'parallel_requests': cfg(TRI, mut='noq', inv=['OneInFlight']),
    'never_expires': cfg(LINE, budget=2, mut='noexpire', inv=['DelayBound'], bound=11, **ADV1),
    'invalid_relayed': cfg(LINE, budget=2, mut='relayinvalid', inv=['NoInvalidRelay'], adv=['a'], aout=[('n2', 'a')], **BADTX),
    'feefilter_ignored': cfg(LINE, txs={'t1': 'n1', 't2': 'n1'}, low=['t2'], ff=[('n2', 'n3')], mut='nofee', inv=['NoFee']),
    'unannounced_served': cfg(SOLO, budget=2, mut='serve_unannounced', inv=['NoUnannouncedServe'], **ADVGD),
    'fresh_peer_misses': cfg(LINE, fresh=[('n1', 'n2')], inv=['WNoMiss']),
    'delivery_fresh_peer': cfg(LINE, fresh=[('n1', 'n2')], rebro=True, live=True, props=['Delivery']),
    'tx_delivered': cfg(LINE, inv=['WNoDeliver']),
    'tx_delivered_noban': cfg(LINE, noban=True, inv=['WNoDeliver']),
    'orphan_held': cfg(LINE, inv=['WNoOrphan'], **ORPH),
    'invalid_rejected': cfg(LINE, budget=1, inv=['WNoReject'], adv=['a'], aout=[('n2', 'a')], **BADTX),
    'request_expires': cfg(LINE, budget=1, inv=['WNoExpire'], **ADV1),
    'notfound_received': cfg(LINE, budget=2, inv=['WNoNotfound'], **ADV1),
    'spy_hears_origin': cfg(TRI, inv=['WOriginFirst'], **SPY),
    'spy_hears_other': cfg(TRI, inv=['WOriginNotFirst'], **SPY),
    'adversary_gets_tx': cfg(SOLO, budget=1, inv=['WNoAdvTx'], **ADVGD),
    'adversary_notfound': cfg(SOLO, budget=1, inv=['WNoAdvNotfound'], **ADVGD),
    'adversary_block_tx': cfg(SOLO, budget=1, inv=['WNoAdvBlockTx'], **ADVGD),
}

DOS_SAFE = ['NoEchoToSender', 'OrphanNotRelayed', 'BoundedInvFlushed', 'DisconnectClearsOrphan']
DOS_CFGS = {
    'dos_paths': ('none', DOS_SAFE),
    'orphan_resolved': ('none', ['WNoOrphanResolve']),
    'trickle_delayed': ('none', ['WNoTrickleDelay']),
    'orphan_relayed': ('orphanrelay', ['OrphanNotRelayed']),
    'dos_paths_core': ('none', []),
    'no_trickle': ('notrickle', []),
    'known_filter_off': ('noknown', []),
    'orphan_relayed_core': ('orphanrelay', []),
    'rejected_relayed': ('relaybad', []),
    'inv_flush_unbounded': ('nobucket', []),
    'feefilter_unpaced': ('nofeefilter_pace', []),
}

MAX = {
    'line_core': 'MaxInvQueued,MaxOrphanHeld,MaxOrphanEntries,MaxSent,MaxHeard,MaxInFlight,MaxChannelMsgs,MaxRequested',
    'triangle_core': 'MaxInvQueued,MaxOrphanHeld,MaxOrphanEntries,MaxSent,MaxHeard,MaxInFlight,MaxChannelMsgs,MaxRequested',
    'line_orphan_core': 'MaxInvQueued,MaxOrphanHeld,MaxOrphanEntries,MaxSent,MaxHeard,MaxInFlight,MaxChannelMsgs,MaxRequested',
    'line_adversary_core': 'MaxInvQueued,MaxOrphanHeld,MaxOrphanEntries,MaxSent,MaxHeard,MaxInFlight,MaxChannelMsgs,MaxRequested',
    'hub_inbound_adversary': 'MaxInvQueued,MaxOrphanHeld,MaxOrphanEntries,MaxSent,MaxHeard,MaxInFlight,MaxChannelMsgs,MaxRequested',
    'line_invalid_core': 'MaxInvQueued,MaxOrphanHeld,MaxOrphanEntries,MaxSent,MaxHeard,MaxInFlight,MaxChannelMsgs,MaxRequested',
    'orphan_noban_core': 'MaxInvQueued,MaxOrphanHeld,MaxOrphanEntries,MaxSent,MaxHeard,MaxInFlight,MaxChannelMsgs,MaxRequested',
    'line': 'MaxInvQueued,MaxOrphanHeld,MaxOrphanEntries,MaxSent,MaxHeard,MaxInFlight,MaxChannelMsgs,MaxRequested',
    'line_orphan': 'MaxInvQueued,MaxOrphanHeld,MaxOrphanEntries,MaxSent,MaxHeard,MaxInFlight,MaxChannelMsgs,MaxRequested',
    'line_adversary_orphan': 'MaxInvQueued,MaxOrphanHeld,MaxOrphanEntries,MaxSent,MaxHeard,MaxInFlight,MaxChannelMsgs,MaxRequested',
    'line_two_adversaries': 'MaxInvQueued,MaxOrphanHeld,MaxOrphanEntries,MaxSent,MaxHeard,MaxInFlight,MaxChannelMsgs,MaxRequested',
}


def write(name, c):
    if name in DOS_CFGS:
        mut, invs = c
        cfgmeta.emit_mc(D, name, 'TxRelayDoS', {'Mut': '"%s"' % mut}, invs=invs, tlc=True)
        return
    defs, inv, props, live = c
    cfgmeta.emit_mc(D, name, 'TxRelayLink' if live == 'link' else 'TxRelay', defs,
                    {'link': 'LinkSpec', True: 'LiveSpec', False: 'Spec'}[live], inv, props, tlc=True)


cfgmeta.run(D, {**CFGS, **DOS_CFGS}, write)
