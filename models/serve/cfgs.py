import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')
SAFE = ['HistTarget', 'DlServed', 'LimDepth', 'NoStale', 'CmpctRecent', 'TxnRecent', 'Caps', 'GetAddrOnce', 'MempoolOK', 'NfCapOK']

BLK = {
    'tip': (0, False, True, True, True),
    'b5': (5, False, True, True, False),
    'b10': (10, False, True, True, False),
    'b11': (11, False, True, True, False),
    'b290': (290, False, True, True, False),
    'b291': (291, False, True, True, False),
    'h': (300, True, True, True, False),
    'hp': (300, True, True, False, False),
    'fk': (1, False, True, True, False),
    'ofk': (5000, True, False, True, False),
}
ALL_BLK = dict(BLK, ufk=(0, False, False, True, False))
LINKB = ['tip', 'b5', 'b10', 'b11', 'b290', 'b291', 'h']
KINDS = ['blk', 'wblk', 'fblk', 'cblk']
ALLMSG = ['getdata', 'getheaders', 'getblocks', 'getblocktxn', 'getcf', 'notfound', 'getaddr', 'mempool', 'filterload', 'reconnect']

CORE = dict(w=4000024, nw=1000024, cmp=100208, mk=1940000, txn=4000059, tx=100000, hdrb=27, hdr=81, inv=36, addr=49027,
            mp=1800027, cf=330000, cfhb=92, cfh=32, cfc=29820)
ZERO = {k: 0 for k in CORE}
NFSZ = {'nf1': 1, 'nf5016': 5016, 'nf5017': 5017}
CAP = dict(hdr=2000, inv=500, cf=1000, cfh=2000)

FIX_MUTS = {'repdedup'}


class F(dict):
    pass


def v(x):
    if isinstance(x, bool):
        return 'TRUE' if x else 'FALSE'
    if isinstance(x, int):
        return str(x)
    if isinstance(x, str):
        return '"%s"' % x
    if isinstance(x, F):
        return '(' + ' @@ '.join('%s :> %s' % (v(k), v(y)) for k, y in x.items()) + ')'
    if isinstance(x, dict):
        return '[' + ', '.join('%s |-> %s' % (k, v(y)) for k, y in x.items()) + ']'
    return '{' + ', '.join(v(y) for y in x) + '}'


def cfg(peers=('a', 'b'), dl=(), nb=(), mp=(), inb=('a', 'b'), lim=False, bloom=False, filt=False, idx=False,
        blk=LINKB, kinds=KINDS, msgs=('getdata',), loc=(0, 300), gd=1, cfb=('tip', 'h'), nc=('one', 'cap', 'over', 'neg'),
        nf=(), nfcap=5016, t=0, c=4, bu=3, lazy=False,
        sb=0, m=2, nbg=0, bgu=1, maxtk=0, freshtk=1, sz=None, cap=None, rdcfc=930, track_rep=False, mut='none', inv=SAFE, link=False, props=(), live=False):
    defs = {
        'P': list(peers), 'Dl': list(dl), 'NB': list(nb), 'Mp': list(mp), 'Inb': list(inb), 'Lim': lim, 'Bloom': bloom,
        'Filt': filt, 'Idx': idx, 'Blk': list(blk),
        'Dep': F((b, ALL_BLK[b][0]) for b in blk), 'Old': F((b, ALL_BLK[b][1]) for b in blk),
        'Allow': F((b, ALL_BLK[b][2]) for b in blk), 'Have': F((b, ALL_BLK[b][3]) for b in blk),
        'Mem': F((b, ALL_BLK[b][4]) for b in blk),
        'Kinds': list(kinds), 'Msgs': list(msgs), 'Loc': list(loc), 'GD': gd, 'CfB': [b for b in cfb if b in blk], 'Nc': list(nc),
        'Nf': list(nf), 'NfSz': F((k, NFSZ[k]) for k in (nf or ['nf1'])), 'NfCap': nfcap,
        'T': t, 'C': c, 'BU': bu, 'Lazy': lazy, 'SB': sb, 'M': m, 'NBg': nbg, 'BgU': bgu, 'MaxTk': maxtk,
        'FreshTk': freshtk, 'Sz': sz or ZERO, 'Cap': cap or CAP, 'LimD': 290, 'CmpctD': 5, 'TxnD': 10, 'PruneD': 282,
        'RdCfc': rdcfc, 'TrackRep': track_rep, 'Mut': mut,
    }
    return defs, list(inv), link, list(props), live


LK = dict(inv=[], link=True, m=2, nc=('one', 'neg'))


def lk(**k):
    d = dict(LK)
    d.update(k)
    return cfg(**d)


SC = dict(sz=CORE, c=3, bu=4000000, lazy=True, sb=1000000)
B1 = dict(peers=['a'], inb=['a'], m=1, **SC)
CF_BURST = dict(peers=['a'], filt=True, idx=True, lazy=True, sb=0, t=260, bu=60, bgu=20, nbg=1, maxtk=0, m=2, rdcfc=0,
                msgs=['getcf'], blk=['tip', 'h'], nc=['one', 'cap', 'neg'], cap=dict(hdr=2000, inv=500, cf=5, cfh=5),
                sz=dict(ZERO, cf=1, cfhb=1, cfc=1))

CFGS = {
    'mixed_messages': lk(dl=['b'], msgs=['getdata', 'getheaders', 'getblocktxn', 'getcf'], loc=[0, 5, 300]),
    'target_peers_core': lk(dl=['b'], t=13, nbg=2, maxtk=2, msgs=['getdata', 'getblocktxn'], blk=['tip', 'b5', 'b291', 'h']),
    'target_peers_getdata': lk(dl=['b'], t=13, nbg=1, maxtk=1, m=1, msgs=['getdata'], kinds=['blk', 'wblk', 'fblk', 'cblk'], blk=['tip', 'b5', 'b291', 'h']),
    'target_peers_blocktxn': lk(dl=['b'], t=13, nbg=1, maxtk=0, m=1, msgs=['getblocktxn'], blk=['tip', 'b5', 'b291', 'h']),
    'target_peers_mix': lk(dl=['b'], t=13, nbg=1, maxtk=0, m=2, msgs=['getdata', 'getblocktxn'], kinds=['wblk', 'cblk'], blk=['b5', 'h']),
    'target_reset': lk(peers=['a'], t=13, nbg=3, maxtk=6, m=1, msgs=['getdata'], kinds=['wblk', 'cblk'], blk=['b5', 'h']),
    'limited_serving_core': lk(nb=['b'], lim=True, msgs=['getdata', 'getblocktxn'], kinds=['wblk', 'cblk'], blk=['b10', 'b290', 'b291', 'h']),
    'bloom_serving': lk(bloom=True, mp=['b'], nb=['b'], t=2, nbg=2, maxtk=1, msgs=['getdata', 'filterload', 'mempool'],
                  kinds=['fblk', 'blk'], blk=['tip', 'b291', 'h']),
    'bloom_fblk': lk(bloom=True, nb=['b'], t=13, nbg=1, maxtk=0, m=2, msgs=['getdata', 'filterload'],
                  kinds=['fblk', 'blk'], blk=['tip', 'b291', 'h']),
    'bloom_mempool': lk(bloom=True, mp=['b'], nb=['b'], t=2, nbg=2, maxtk=1, m=2, msgs=['filterload', 'mempool'],
                  kinds=['fblk'], blk=['tip']),
    'bloom_mempool_getdata': lk(bloom=True, mp=['b'], nb=['b'], t=2, nbg=1, maxtk=0, m=2, msgs=['getdata', 'mempool'],
                  kinds=['fblk', 'blk'], blk=['tip', 'h']),
    'mempool_without_bloom': lk(nb=['b'], mp=['b'], msgs=['getdata', 'filterload', 'mempool'], kinds=['fblk'], blk=['tip']),
    'cfilter_requests': lk(filt=True, msgs=['getcf'], blk=['tip', 'h']),
    'blocktxn_depths': lk(peers=['a'], t=13, nbg=1, maxtk=0, m=2, msgs=['getblocktxn'], blk=['tip', 'b5', 'b10', 'b11', 'h']),
    'cfilter_burst': lk(**CF_BURST),
    'send_buffer_pause': lk(peers=['a'], lazy=True, sb=750, m=3, msgs=['getdata'], kinds=['wblk', 'ublk'], blk=['b5'], sz=dict(ZERO, w=300)),
    'notfound_sizes_core': lk(peers=['a'], m=2, msgs=['notfound'], blk=['tip'], nf=['nf1', 'nf5016', 'nf5017']),
    'repeated_requests': lk(peers=['a'], m=2, msgs=['getdata'], kinds=['ktx', 'utx', 'blk', 'cmp'], blk=['tip', 'b5', 'h'], track_rep=True),
    'stale_fork_blocks': lk(peers=['a'], m=2, filt=True, msgs=['getdata', 'getcf'], kinds=['blk', 'wblk', 'cblk'],
                        blk=['tip', 'fk', 'ofk', 'ufk'], cfb=['tip', 'fk', 'ofk', 'ufk'], nc=['one']),
    'target_ignored_core': lk(dl=['b'], t=13, nbg=2, maxtk=2, msgs=['getdata'], blk=['b5', 'h'], mut='notarget'),
    'limited_offbyone_core': lk(lim=True, msgs=['getdata'], kinds=['wblk'], blk=['b290', 'b291'], mut='limoff1'),
    'deep_cmpctblock_core': lk(msgs=['getdata'], kinds=['cblk'], blk=['b5', 'b10'], mut='cmpctdeep'),
    'deep_blocktxn_core': lk(peers=['a'], m=1, msgs=['getblocktxn'], blk=['b10', 'b11'], mut='txndeep'),
    'blocktxn_from_cache': lk(peers=['a'], m=1, msgs=['getblocktxn'], blk=['tip', 'b5', 'b10'], mut='txncache'),
    'blocktxn_counts_target': lk(peers=['a'], t=13, nbg=1, maxtk=0, m=2, msgs=['getblocktxn'], blk=['tip', 'b5', 'b10'], mut='txntarget'),
    'cfilter_send_pause': lk(mut='cfpause', **CF_BURST),
    'send_pause_ignored': lk(peers=['a'], lazy=True, sb=750, m=4, msgs=['getdata'], kinds=['wblk'], blk=['b5'], sz=dict(ZERO, w=300), mut='nopause'),
    'cfilters_count_target': lk(mut='cftarget', **CF_BURST),
    'notfound_disconnects': lk(peers=['a'], m=1, msgs=['notfound'], blk=['tip'], nf=['nf5017'], mut='nfdisc'),
    'notfound_uncapped_core': lk(peers=['a'], m=1, msgs=['notfound'], blk=['tip'], nf=['nf5017'], mut='nfnocap'),
    'tx_request_deduped': lk(peers=['a'], m=2, msgs=['getdata'], kinds=['ktx'], blk=['tip'], track_rep=True, mut='repdedup'),
    'stale_block_served': lk(peers=['a'], m=1, msgs=['getdata'], kinds=['wblk'], blk=['tip', 'fk', 'ofk', 'ufk'], mut='allowstale'),

    'all_messages_full': cfg(dl=['b'], inb=['a'], blk=list(BLK), msgs=ALLMSG, loc=[0, 300, 2500], nf=['nf1', 'nf5016', 'nf5017'], bloom=True, filt=True, idx=True),
    'limited_serving': cfg(nb=['b'], inb=['a'], lim=True, blk=list(BLK), msgs=['getdata', 'getblocks', 'getblocktxn'], loc=[100, 300]),
    'target_peers': cfg(dl=['b'], t=10, nbg=3, maxtk=3, blk=['tip', 'b5', 'b291', 'h'], msgs=['getdata', 'mempool', 'getblocktxn'],
                 bloom=True, mp=['b'], m=3, bgu=2),
    'target_lazy_reads': cfg(dl=['b'], t=20000000, nbg=1, bgu=4000000, maxtk=2, blk=['b5', 'h'], kinds=['wblk'], gd=2, m=2, **SC),
    'lazy_queue_live': cfg(peers=['a'], inb=['a'], lazy=True, sb=200, sz=dict(ZERO, w=300, inv=36, addr=100), blk=['b5', 'h'], kinds=['wblk'], gd=2, m=2, msgs=['getdata', 'getblocks', 'getaddr'], loc=[0, 100], live=True, props=['GetDataQueueDrains', 'DeferredDrains', 'SendBufDrains']),
    'target_lazy_live': cfg(dl=['b'], t=20000000, nbg=1, bgu=4000000, maxtk=1, blk=['b5', 'h'], kinds=['wblk'], gd=2, m=2, live=True, props=['GetDataQueueDrains', 'SendBufDrains'], **SC),
    'proc_stalls_live': cfg(peers=['a'], inb=['a'], lazy=True, sb=500, sz=dict(ZERO, w=300), blk=['b5'], kinds=['wblk'], gd=2, m=1, msgs=['getdata'], mut='stall_proc', live=True, props=['GetDataQueueDrains']),
    'send_stalls_live': cfg(peers=['a'], inb=['a'], lazy=False, sz=dict(ZERO, inv=36, addr=100), blk=['b5'], msgs=['getblocks', 'getaddr'], loc=[100], m=1, mut='stall_send', live=True, props=['DeferredDrains']),
    'flush_stalls_live': cfg(peers=['a'], inb=['a'], lazy=True, sb=200, sz=dict(ZERO, w=300), blk=['b5'], kinds=['wblk'], gd=2, m=1, msgs=['getdata'], mut='stall_flush', live=True, props=['GetDataQueueDrains', 'SendBufDrains']),
    'notfound_sizes': cfg(peers=['a'], m=2, msgs=['notfound'], blk=['tip'], nf=['nf1', 'nf5016', 'nf5017']),
    'target_ignored': cfg(t=10, nbg=3, maxtk=2, blk=['b5', 'h'], kinds=['wblk'], mut='notarget', inv=['HistTarget']),
    'download_perm_ignored': cfg(dl=['b'], t=10, nbg=3, maxtk=2, blk=['b5', 'h'], kinds=['wblk'], mut='nodl', inv=['DlServed']),
    'limited_offbyone': cfg(lim=True, blk=['b290', 'b291'], kinds=['wblk'], mut='limoff1', inv=['LimDepth']),
    'deep_cmpctblock': cfg(blk=['b5', 'b10'], kinds=['cblk'], mut='cmpctdeep', inv=['CmpctRecent']),
    'deep_blocktxn': cfg(blk=['b10', 'b11'], msgs=['getblocktxn'], mut='txndeep', inv=['TxnRecent']),
    'headers_uncapped': cfg(msgs=['getheaders'], loc=[2500], mut='hdrcap', inv=['Caps']),
    'cfilter_uncapped': cfg(msgs=['getcf'], filt=True, idx=True, mut='cfcap', inv=['Caps']),
    'getaddr_twice': cfg(msgs=['getaddr'], mut='addrmulti', inv=['GetAddrOnce']),
    'mempool_unpermitted': cfg(msgs=['mempool'], mut='mpany', inv=['MempoolOK']),
    'notfound_uncapped': cfg(peers=['a'], m=1, msgs=['notfound'], blk=['tip'], nf=['nf5017'], mut='nfnocap', inv=['NfCapOK']),
    'target_disconnects': cfg(t=10, nbg=3, maxtk=1, blk=['h'], kinds=['wblk'], inv=['WNoTargetDisc']),
    'download_peer_historic': cfg(dl=['b'], t=10, nbg=3, maxtk=1, blk=['h'], kinds=['wblk'], inv=['WNoDlHist']),
    'recent_past_target': cfg(t=10, nbg=3, maxtk=1, blk=['b5'], kinds=['wblk'], inv=['WNoRecentUnderTarget']),
    'limited_disconnects': cfg(lim=True, blk=['b291'], kinds=['wblk'], inv=['WNoLimDisc']),
    'filtered_reads_disk': cfg(bloom=True, blk=['h'], kinds=['fblk'], inv=['WNoFreeRead']),
    'historic_overshoots': cfg(peers=['a', 'b'], t=20000000, maxtk=0, blk=['h'], kinds=['wblk'], gd=2, m=2, inv=['WNoQueuedHist'], **SC),
    'uncached_blocktxn': cfg(peers=['a'], t=10, nbg=3, maxtk=1, blk=['tip', 'b5', 'b10', 'b11'], msgs=['getblocktxn'], inv=['WNoTxnUncached']),
    'cfilter_pause_bypassed': cfg(peers=['a'], filt=True, idx=True, lazy=True, sb=1000000, sz=CORE, blk=['tip', 'h'], msgs=['getcf'], nc=['cap'], m=1, inv=['WNoCfPauseBypass']),
    'cfilter_past_target': cfg(peers=['a'], filt=True, idx=True, t=10, nbg=3, maxtk=1, blk=['h'], msgs=['getcf'], nc=['cap'], inv=['WNoCfUnderTarget']),
    'notfound_silent_drop': cfg(peers=['a'], m=1, msgs=['notfound'], blk=['tip'], nf=['nf5017'], inv=['WNoNfSilentDrop']),
    'repeated_tx_served': cfg(peers=['a'], inb=['a'], m=2, msgs=['getdata'], kinds=['ktx'], blk=['tip'], sz=CORE, track_rep=True, inv=['NoUnboundedRepeatServe']),
    'repeated_block_served': cfg(peers=['a'], inb=['a'], m=2, msgs=['getdata'], kinds=['blk'], blk=['b5'], sz=CORE, track_rep=True, inv=['NoUnboundedRepeatServe']),
    'repeated_cmpct_served': cfg(peers=['a'], inb=['a'], m=2, msgs=['getdata'], kinds=['cmp'], blk=['b5'], sz=CORE, track_rep=True, inv=['NoUnboundedRepeatServe']),
    'repeat_exhausts_target': cfg(peers=['a', 'b'], inb=['a', 'b'], m=3, t=300000, c=1, bu=100000, msgs=['getdata'], kinds=['ktx', 'wblk'], blk=['tip', 'h'],
                           sz=dict(ZERO, w=100000, tx=100000), track_rep=True, inv=['NoRepeatTargetExhaust']),
    'requests_deduped': cfg(peers=['a', 'b'], inb=['a', 'b'], m=2, t=300000, c=1, bu=100000, msgs=['getdata'], kinds=['ktx', 'utx', 'blk', 'cmp', 'wblk'],
                              blk=['tip', 'b5', 'h'], sz=dict(ZERO, w=100000, nw=50000, cmp=10000, tx=100000, inv=36), track_rep=True, mut='repdedup',
                              inv=SAFE + ['NoUnboundedRepeatServe', 'NoRepeatTargetExhaust']),

    'getdata_one_peer': cfg(blk=['tip', 'b5', 'h'], gd=2, inv=[], **B1),
    'getdata_under_target': cfg(blk=['tip', 'b5', 'h'], gd=2, t=20000000, nbg=1, bgu=4000000, maxtk=2, inv=[], **B1),
    'other_messages': cfg(blk=['tip', 'b10', 'h'], msgs=['getheaders', 'getblocktxn', 'getcf', 'getaddr', 'mempool', 'getblocks'],
                   loc=[2500], filt=True, idx=True, bloom=True, inv=[], **B1),
    'filtered_block_read': cfg(blk=['h'], kinds=['fblk'], bloom=True, gd=2, inv=[], **B1),
    'overshoot_p2': cfg(peers=['a', 'b'], blk=['h', 'b5'], kinds=['wblk'], gd=2, m=2, t=20000000, nbg=1, bgu=4000000, maxtk=1,
                   inv=[], **SC),
    'overshoot_dl_p2': cfg(peers=['a', 'b'], dl=['b'], blk=['h', 'b5'], kinds=['wblk'], gd=2, m=2, t=20000000, nbg=1,
                      bgu=4000000, maxtk=1, inv=[], **SC),
    'overshoot_p3': cfg(peers=['a', 'b', 'c'], blk=['h'], kinds=['wblk'], gd=2, m=2, t=20000000, nbg=1, bgu=4000000, maxtk=1,
                   inv=[], **SC),
}

MAX = {
    'getdata_one_peer': 'MsgBytes,MsgReads,PeerBytes,PeerReads,TickBytes',
    'getdata_under_target': 'HistBytes,ExemptBytes,HistOver,PeerBytes,CycBytes',
    'other_messages': 'MsgBytes,MsgReads,PeerBytes,PeerReads',
    'filtered_block_read': 'MsgBytes,MsgReads,PeerReads',
    'overshoot_p2': 'HistBytes,HistOver,ExemptBytes,TotBytes,CycBytes',
    'overshoot_dl_p2': 'HistBytes,HistOver,ExemptBytes,TotBytes,CycBytes',
    'overshoot_p3': 'HistBytes,HistOver,TotBytes,CycBytes',
}

WITNESS_CFGS = (
    'repeated_block_served',
    'repeated_cmpct_served',
    'repeated_tx_served',
    'repeat_exhausts_target',
)


def write(name, c):
    defs, inv, link, props, live = c
    cfgmeta.emit_mc(D, name, 'Serve', {k: v(x) for k, x in defs.items()}, 'LiveSpec' if live else 'Spec', inv, props, tlc=True)


if __name__ == '__main__':
    fixed = {n: c[0]['Mut'] for n, c in CFGS.items() if c[0]['Mut'] in FIX_MUTS and not c[2]}
    cfgmeta.run(D, CFGS, write, max_map=MAX, meta_all_only=True, kind={'tx_request_deduped': 'fix_cal'},
                fix=fixed, mut={n: '' for n in fixed}, witness={n: CFGS[n][1] for n in WITNESS_CFGS})
