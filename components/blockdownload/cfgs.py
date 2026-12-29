import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')
SAFETY = ['InFlightConnected', 'CountsMatch', 'PerPeerLimit', 'ParLimit', 'NoHaveInFlight', 'WindowBound',
          'StallJustified', 'BestKnown', 'NoGoodStalled']
MUTS = ['MutNoFinalize', 'MutNoInFlightCheck', 'MutNoHaveCheck', 'MutNoWindow', 'MutNoStallReset', 'MutNoDlTimeout',
        'MutNoRemoveAll', 'MutWrongStaller', 'MutKeepQueue', 'MutNoPerPeer', 'MutNoParLimit', 'MutLagWindow',
        'MutFetchNoConn', 'MutAnnNoDirect', 'MutNoResolveUnk']
LINK_MUTS = ['MutFetchFail']
GS = ['NoGoodStalled']

def cfg(peers, N=4, W=2, per=2, par=2, best=None, near=False, direct=0, cmpct=0, unsol=0, mut=(), drop=GS,
        props=(), inv=None, has=None, ann=0, reject=0, max_inv=0, ghosts=False, fetch=False, unready=(),
        fix_fetch=False, mod='BlockDownload', spec='Spec',
        skip_dup_check=False, inline_w=False):
    return dict(peers=peers, N=N, W=W, per=per, par=par, best=best or {}, near=near, direct=direct, cmpct=cmpct,
                unsol=unsol, mut=mut, drop=list(drop) + (['WindowBound'] if direct or (near and ann) else []), props=props, inv=inv,
                has=has or {}, ann=ann, reject=reject, max_inv=max_inv, ghosts=ghosts, fetch=fetch, unready=unready,
                fix_fetch=fix_fetch, mod=mod, spec=spec,
                skip_dup_check=skip_dup_check, inline_w=inline_w)

G, S, X = 'good', 'silent', 'slow'
LIVE = ('Complete', 'HaveMonotonic', 'TipMonotonic', 'StallOnlyWhenBeyondWindow')

ROUNDS = {
    'b1': {
        'two_good_peers': cfg({'g1': G, 'g2': G}, props=LIVE),
        'good_silent_peer': cfg({'g1': G, 's1': S}, props=LIVE),
        'good_slow_peer': cfg({'g1': G, 'x1': X}, props=LIVE + ('StallAtWindowEnd',)),
        'good_slow_silent': cfg({'g1': G, 'x1': X, 's1': S}, N=5, props=LIVE),
        'slow_silent_only': cfg({'x1': X, 'x2': X, 's1': S}, N=5),
        'short_best_chain': cfg({'g1': G, 'x1': X, 's1': S}, N=5, best={'x1': 3, 's1': 4}, props=LIVE),
        'window_one_block': cfg({'g1': G, 'x1': X, 's1': S}, N=4, W=1, per=1, props=LIVE),
        'three_per_peer': cfg({'g1': G, 'x1': X, 's1': S}, N=6, W=3, per=3, props=LIVE),
        'unsolicited_blocks': cfg({'g1': G, 'x1': X, 's1': S}, N=5, unsol=2, props=LIVE),
        'direct_fetch_tip': cfg({'g1': G, 'x1': X, 's1': S}, N=5, near=True, direct=2, props=LIVE),
        'compact_near_tip': cfg({'g1': G, 'x1': X, 'x2': X}, N=4, near=True, cmpct=3, props=LIVE),
        'compact_far_tip': cfg({'g1': G, 'x1': X, 'x2': X}, N=4, near=False, cmpct=3, props=LIVE),
        'three_slow_compact': cfg({'x1': X, 'x2': X, 'x3': X, 's1': S}, N=3, par=3, near=True, cmpct=4),
        'all_three_peers': cfg({'g1': G, 'x1': X, 's1': S}, N=5, near=True, direct=1, cmpct=2, unsol=1, props=LIVE),
        'four_peers': cfg({'g1': G, 'g2': G, 'x1': X, 's1': S}, N=6, W=3, per=2),
        'four_peers_live': cfg({'g1': G, 'g2': G, 'x1': X, 's1': S}, N=6, W=3, per=2, props=LIVE),
        'all_four_live': cfg({'g1': G, 'x1': X, 'x2': X, 's1': S}, N=5, near=True, direct=1, cmpct=2, unsol=1,
                           props=LIVE),
        'five_peers_long': cfg({'g1': G, 'x1': X, 'x2': X, 's1': S, 's2': S}, N=8, W=3, per=2),
        'all_four_wide': cfg({'g1': G, 'x1': X, 'x2': X, 's1': S}, N=6, W=3, per=2, near=True, direct=1, cmpct=2,
                          unsol=1),
    },
    'obs': {
        'good_peer_staller': cfg({'g1': G, 'x1': X}, drop=()),
        'no_timeout_n5': cfg({'g1': G, 's1': S}, N=5, mut=['MutNoDlTimeout'], props=LIVE),
    },
    'cal': {
        'block_not_finalized': cfg({'g1': G, 'x1': X}, mut=['MutNoFinalize']),
        'ignores_in_flight': cfg({'g1': G, 'x1': X}, mut=['MutNoInFlightCheck']),
        'ignores_have_data': cfg({'g1': G, 'x1': X}, mut=['MutNoHaveCheck']),
        'ignores_window': cfg({'g1': G, 'x1': X}, mut=['MutNoWindow']),
        'stall_not_reset': cfg({'g1': G, 'x1': X, 's1': S}, N=5, mut=['MutNoStallReset']),
        'no_timeout_n2': cfg({'g1': G, 's1': S}, N=2, mut=['MutNoDlTimeout'], props=LIVE),
        'leaves_other_requests': cfg({'g1': G, 'x1': X, 's1': S}, unsol=1, mut=['MutNoRemoveAll']),
        'wrong_staller': cfg({'x1': X, 'x2': X, 'x3': X}, N=4, near=True, cmpct=2, mut=['MutWrongStaller']),
        'disconnect_keeps_queue': cfg({'g1': G, 'x1': X}, mut=['MutKeepQueue']),
        'no_peer_limit': cfg({'g1': G, 'x1': X}, N=5, W=3, mut=['MutNoPerPeer']),
        'no_parallel_limit': cfg({'x1': X, 'x2': X, 'x3': X}, N=4, near=True, cmpct=3, mut=['MutNoParLimit']),
        'window_lags_tip': cfg({'g1': G, 'x1': X}, mut=['MutLagWindow'], inv=[], props=('StallAtWindowEnd',)),
        'fetch_disconnected_peer': cfg({'g1': G, 'x1': X}, fetch=True, mut=['MutFetchNoConn'],
                             inv=['InFlightConnected', 'CountsMatch']),
    },
    'wit': {
        'peer_stalled': cfg({'g1': G, 'x1': X, 's1': S}, N=5, inv=['NeverStalled']),
        'shared_block_stalled': cfg({'x1': X, 'x2': X, 'x3': X}, N=4, near=True, cmpct=2, inv=['NeverStalledShared']),
        'parallel_compact': cfg({'x1': X, 'x2': X, 'x3': X}, N=4, near=True, cmpct=2, inv=['NeverParallel']),
        'peer_queue_full': cfg({'g1': G, 'x1': X}, inv=['NeverFull']),
        'window_full': cfg({'g1': G, 'x1': X}, inv=['NeverWindowFull']),
        'download_completes': cfg({'g1': G, 'x1': X, 's1': S}, N=5, inv=['NeverDone']),
        'fetch_beyond_window': cfg({'g1': G, 'x1': X}, N=5, near=True, direct=1, inv=['WindowBound']),
        'best_known_raised': cfg({'g1': G, 'x1': X, 's1': S}, N=5, best={'x1': 2, 's1': 3}, has={'x1': 5, 's1': 5}, ann=1,
                        inv=['NeverRaised']),
        'request_above_best': cfg({'g1': G, 'x1': X, 's1': S}, N=5, best={'x1': 2, 's1': 3}, has={'x1': 5, 's1': 5}, ann=1,
                           inv=['NeverAboveBest']),
        'block_rejected': cfg({'g1': G, 'x1': X}, reject=1, ghosts=True, inv=['NeverRejected']),
        'partial_direct_fetch': cfg({'g1': G, 'x1': X}, N=5, near=True, direct=1, ghosts=True,
                               inv=['NeverPartialDirect']),
        'stall_cleared': cfg({'g1': G, 'x1': X, 'x2': X}, N=4, cmpct=3, inv=[], props=('StallClearOnProgress',)),
        'stall_clear_blocking': cfg({'g1': G, 'x1': X, 'x2': X}, N=4, near=True, cmpct=3, inv=[], props=('StallNotClearedWhileBlocking',)),
    },
    'b2': {
        'announce_raises_best': cfg({'g1': G, 'x1': X, 's1': S}, N=5, best={'x1': 2, 's1': 3}, has={'x1': 5, 's1': 5}, ann=2,
                       near=True, cmpct=1, props=LIVE),
        'inv_raises_best': cfg({'g1': G, 'x1': X}, N=4, best={'g1': 0, 'x1': 1}, has={'g1': 4, 'x1': 4}, ann=1, max_inv=1),
        'rejected_blocks': cfg({'g1': G, 'x1': X, 's1': S}, N=5, reject=2, props=LIVE),
        'all_announce_reject': cfg({'g1': G, 'x1': X, 's1': S}, N=5, best={'x1': 3}, has={'x1': 5}, near=True, direct=1,
                      cmpct=2, unsol=1, ann=1, reject=1, props=LIVE),
        'fetch_from_peer': cfg({'g1': G, 'x1': X}, fetch=True, drop=GS + ['WindowBound', 'PerPeerLimit']),
        'fetch_unready_bug': cfg({'g1': G, 'x1': X}, N=2, best={'g1': 2, 'x1': 0}, fetch=True, unready=('x1',),
                                 inv=['InFlightConnected', 'CountsMatch', 'NoStrandedInFlight']),
        'fetch_unready_fixed': cfg({'g1': G, 'x1': X}, N=2, best={'g1': 2, 'x1': 0}, fetch=True, unready=('x1',),
                                   fix_fetch=True, inv=['InFlightConnected', 'CountsMatch', 'NoStrandedInFlight']),
    },
    'link': {
        'good_slow_core': cfg({'g1': G, 'x1': X}, N=3, W=1024, per=16, par=3),
        'unsolicited_core': cfg({'g1': G, 'x1': X}, N=3, W=1024, per=16, par=3, unsol=1),
        'direct_fetch_core': cfg({'g1': G, 'x1': X}, N=3, W=1024, per=16, par=3, best={'g1': 0, 'x1': 0}, has={'g1': 3, 'x1': 3}, near=True, direct=1),
        'header_raises_best': cfg({'g1': G, 'x1': X}, N=3, W=1024, per=16, par=3, best={'g1': 1, 'x1': 1}, has={'g1': 3, 'x1': 3}, ann=1),
        'inv_availability_core': cfg({'g1': G, 'x1': X}, N=3, W=1024, per=16, par=3, best={'g1': 0, 'x1': 1}, has={'g1': 3, 'x1': 3}, ann=1, max_inv=1),
        'fetch_peer_core': cfg({'g1': G, 'x1': X}, N=2, W=1024, per=16, par=3, fetch=True, drop=GS + ['WindowBound', 'PerPeerLimit']),
        'fetch_unready_core': cfg({'g1': G, 'x1': X}, N=2, W=1024, per=16, par=3, best={'g1': 2, 'x1': 0}, fetch=True, unready=('x1',), inv=['InFlightConnected', 'CountsMatch']),
        'sixteen_per_peer': cfg({'g1': G, 's1': S}, N=18, W=1024, per=16, par=3),
        'window_two_blocks': cfg({'g1': G, 'x1': X}, N=3, W=2, per=16, par=3),
        'compact_three_slow': cfg({'x1': X, 'x2': X, 'x3': X}, N=2, W=1024, per=16, par=3, near=True, cmpct=2),
        'rejected_blocks_core': cfg({'g1': G, 'x1': X}, N=3, W=1024, per=16, par=3, reject=1),
        'announce_direct_core': cfg({'g1': G, 'x1': X}, N=3, W=1024, per=16, par=3, best={'g1': 1, 'x1': 1}, has={'g1': 3, 'x1': 3}, near=True, direct=1, ann=1),
        'compact_window_edge': cfg({'s0': S, 's1': S, 's2': S}, N=3, W=2, per=16, par=3, best={'s0': 3, 's1': 1, 's2': 1}, has={'s0': 3, 's1': 1, 's2': 1}, near=True, cmpct=1),
    },
    'linkcal': {
        'not_finalized_core': cfg({'g1': G, 'x1': X}, N=3, W=1024, per=16, par=3, mut=['MutNoFinalize'], inv=[]),
        'have_data_core': cfg({'g1': G, 'x1': X}, N=3, W=1024, per=16, par=3, mut=['MutNoHaveCheck'], inv=[]),
        'in_flight_core': cfg({'g1': G, 'x1': X}, N=3, W=1024, per=16, par=3, mut=['MutNoInFlightCheck'], inv=[]),
        'keeps_queue_core': cfg({'g1': G, 'x1': X}, N=3, W=1024, per=16, par=3, mut=['MutKeepQueue'], inv=[]),
        'other_requests_core': cfg({'g1': G, 'x1': X}, N=3, W=1024, per=16, par=3, unsol=1, mut=['MutNoRemoveAll'], inv=[]),
        'peer_limit_core': cfg({'g1': G, 's1': S}, N=18, W=1024, per=16, par=3, mut=['MutNoPerPeer'], inv=[]),
        'ignores_window_core': cfg({'g1': G, 'x1': X}, N=3, W=2, per=16, par=3, mut=['MutNoWindow'], inv=[]),
        'lags_tip_core': cfg({'g1': G, 'x1': X}, N=3, W=2, per=16, par=3, mut=['MutLagWindow'], inv=[]),
        'not_reset_core': cfg({'g1': G, 'x1': X}, N=2, W=1, per=16, par=3, mut=['MutNoStallReset'], inv=[]),
        'wrong_staller_core': cfg({'s0': S, 's1': S, 's2': S}, N=3, W=2, per=16, par=3, best={'s0': 3, 's1': 2, 's2': 1}, has={'s0': 3, 's1': 2, 's2': 1}, near=True, cmpct=1, mut=['MutWrongStaller'], inv=[]),
        'parallel_limit_core': cfg({'s1': S, 's2': S, 's3': S, 's4': S}, N=2, W=1024, per=16, par=3, near=True, cmpct=4, mut=['MutNoParLimit'], inv=[]),
        'announce_nodirect_core': cfg({'g1': G, 'x1': X}, N=3, W=1024, per=16, par=3, best={'g1': 1, 'x1': 1}, has={'g1': 3, 'x1': 3}, near=True, direct=1, ann=1, mut=['MutAnnNoDirect'], inv=[]),
        'fetch_disconnected_core': cfg({'g1': G, 'x1': X}, N=2, W=1024, per=16, par=3, fetch=True, mut=['MutFetchNoConn'], inv=[]),
        'fetch_return_core': cfg({'g1': G, 'x1': X}, N=2, W=1024, per=16, par=3, fetch=True, mut=['MutFetchFail'], inv=[]),
        'fetch_unready_fixed_core': cfg({'g1': G, 'x1': X}, N=2, W=1024, per=16, par=3, best={'g1': 2, 'x1': 0}, fetch=True, unready=('x1',), fix_fetch=True, inv=[]),
        'inv_no_resolve_core': cfg({'g1': G, 'x1': X}, N=3, W=1024, per=16, par=3, best={'g1': 0, 'x1': 1}, has={'g1': 3, 'x1': 3}, ann=1, max_inv=1, mut=['MutNoResolveUnk'], inv=[]),
    },
    'ref': {
        'good_slow_refines': cfg({'g1': G, 'x1': X}, N=4, W=2, per=2, par=2,
                                      inv=['RefTypeOK', 'RefInFlightConnected', 'RefNoHaveInFlight', 'RefPerPeerLimit', 'RefParLimit', 'RefHelpers'],
                                      props=('RefSpec',), mod='BlockDownloadRef'),
        'compact_refines_ref': cfg({'g1': G, 'x1': X, 'x2': X}, N=4, W=2, per=2, par=2, near=True, cmpct=2, reject=1, ann=1,
                                      inv=['RefTypeOK', 'RefInFlightConnected', 'RefNoHaveInFlight', 'RefPerPeerLimit', 'RefParLimit', 'RefHelpers'],
                                      props=('RefSpec',), mod='BlockDownloadRef'),
    },
}

for _r in ('link', 'linkcal'):
    for _c in ROUNDS[_r].values():
        _c['mod'], _c['spec'] = 'BlockDownloadLink', 'LinkSpec'

def s(xs):
    return '{' + ', '.join('"%s"' % x for x in xs) + '}'

def write(name, c):
    ps = list(c['peers'])
    defs = {
        'Peers': s(ps), 'Good': s(p for p in ps if c['peers'][p] == G),
        'Silent': s(p for p in ps if c['peers'][p] == S),
        'Unready': s(c['unready']),
        'Best': '(' + ' @@ '.join('"%s" :> %d' % (p, c['best'].get(p, c['N'])) for p in ps) + ')',
        'N': c['N'], 'PerPeer': c['per'], 'MaxPar': c['par'],
        'NearTip': 'TRUE' if c['near'] else 'FALSE',
        'MaxDirect': c['direct'], 'MaxCmpct': c['cmpct'], 'MaxUnsol': c['unsol'],
        'Has': '(' + ' @@ '.join('"%s" :> %d' % (p, c['has'].get(p, c['best'].get(p, c['N']))) for p in ps) + ')',
        'MaxAnn': c['ann'], 'MaxReject': c['reject'], 'MaxInv': c['max_inv'], 'Ghosts': 'TRUE' if c['ghosts'] else 'FALSE',
        'FetchOn': 'TRUE' if c['fetch'] else 'FALSE',
        'FixFetchRollback': 'TRUE' if c['fix_fetch'] else 'FALSE',
    }
    if not c['inline_w']:
        defs['W'] = c['W']
    for m in MUTS:
        defs[m] = 'TRUE' if m in c['mut'] else 'FALSE'
    if c['mod'] == 'BlockDownloadLink':
        for m in LINK_MUTS:
            defs[m] = 'TRUE' if m in c['mut'] else 'FALSE'
    invs = c['inv'] if c['inv'] is not None else [i for i in SAFETY if i not in c['drop']]
    cfgmeta.emit_mc(D, name, c['mod'], defs, c['spec'], invs, c['props'], tlc=True,
                    extra_consts=['W = %d' % c['W']] if c['inline_w'] else ())

MAX = {
    'four_peers': 'MaxInFlightBlocks,MaxInFlightEntries,MaxStalledPeers',
}

if __name__ == '__main__':
    if sys.argv[1:2] == ['--max']:
        print(MAX[sys.argv[2]])
        sys.exit(0)
    want = sys.argv[1:] or list(ROUNDS)
    for r, cs in ROUNDS.items():
        for name, c in cs.items():
            write(name, c)
    print(' '.join('MC_%s:%s' % (n, n) for r in want for n in ROUNDS[r]))
    W = {n: list(c['inv'] or []) + list(c['props']) for n, c in ROUNDS['wit'].items()}
    W.update({n: [i for i in GS if i not in c['drop']] for n, c in ROUNDS['obs'].items()})
    cfgmeta.write(D, kind={'good_slow_core': 'link_cal', 'fetch_unready_fixed_core': 'fix_cal'}, witness=W)
