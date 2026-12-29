import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')
MAX = {
    'adv_presync': 'MaxRedlBuf,MaxCommitments,MaxSyncBytes',
}
if __name__ == '__main__' and sys.argv[1:2] == ['--max']:
    print(MAX[sys.argv[2]])
    sys.exit(0)
BASE = dict(P=3, B=2, M=2, Cmax=2, Wmin=9, MinCW=9, NH0=5, NHmax=6, NL=8, FH=2, NF=6, TipH=0)
CODE = dict(CommitCheckOn=True, SkipAfterTargetOn=True, MaxCommitOn=True, RequestOnTransitionOn=True,
            PresyncContinuityOn=True, SendHeadersGateOn=True, AncestorGateOn=True, NearTipWorkOn=True)
SAFE = ['OnlyHonestStored', 'MemoryBound', 'ExactMemoryBound']
LONG = dict(NH0=7, NHmax=8, Wmin=13, MinCW=13, Cmax=3)
SYNCED = dict(TipH=5, NH0=5, NHmax=5)
NEARTIP = dict(TipH=149, NH0=149, NHmax=149, NL=7, NF=7, Cmax=50)
OFFLINE = dict(TipH=2, NH0=5, NHmax=5)
T1 = dict(TipH=1)
REACH = {'NeverRedl', 'NeverBufFull', 'NeverCommFull', 'NeverStored', 'NeverOverrun', 'NeverRestart', 'NeverRE',
         'NeverSynced', 'NeverProtected', 'NeverOldChain', 'NeverHeadersTimeout', 'NeverEvicted',
         'NoInboundTimeoutBypass', 'PNoInboundBypassAfterTimeout', 'PNoOutTimeout'}
CFGS = {
    'adv_presync': ('adv', 'none', {}, {}),
    'commit_verify_off': ('adv', 'none', {}, {'CommitCheckOn': False}),
    'redownload_buffer_one': ('adv', 'none', {'B': 1}, {}),
    'commit_cap_off': ('adv', 'none', {}, {'MaxCommitOn': False}),
    'presync_continuity_off': ('adv', 'none', {}, {'PresyncContinuityOn': False}),
    'adv_synced': ('adv', 'none', SYNCED, {}, SAFE + ['NeverRedl']),
    'adv_neartip': ('adv', 'none', NEARTIP, {}, SAFE + ['NeverRedl']),
    'neartip_work_off': ('adv', 'none', NEARTIP, {'NearTipWorkOn': False}),
    'honest_sync': ('honest', 'none', {}, {}),
    'headers_announce': ('honest', 'headers', {}, {}),
    'inv_announce': ('honest', 'inv', {}, {}),
    'deep_fork': ('honest', 'headers', {'MinCW': 3}, {}),
    'sendheaders_gate_off': ('honest', 'headers', {}, {'SendHeadersGateOn': False}),
    'after_target_off': ('honest', 'inv', {}, {'SkipAfterTargetOn': False}),
    'transition_request_off': ('honest', 'none', {}, {'RequestOnTransitionOn': False}),
    'adv_reaches_redownload': ('adv', 'none', {}, {}, ['NeverRedl']),
    'redownload_buffer_full': ('adv', 'none', {}, {}, ['NeverBufFull']),
    'commitments_full': ('adv', 'none', {}, {}, ['NeverCommFull']),
    'adv_headers_stored': ('adv', 'none', {}, {}, ['NeverStored']),
    'offline_redownload': ('adv', 'none', OFFLINE, {}, ['NeverRedl']),
    'honest_redownload': ('honest', 'none', {}, {}, ['NeverRedl']),
    'inv_announce_overrun': ('honest', 'inv', {}, {}, ['NeverOverrun']),
    'inv_restart': ('honest', 'inv', {}, {}, ['NeverRestart']),
    'deep_restart': ('honest', 'headers', {'MinCW': 3}, {}, ['NeverRestart']),
    'inv_long_c3': ('honest', 'inv', LONG, {}),
    'inv_restart_long': ('honest', 'inv', LONG, {}, ['NeverRestart']),
    'deep_restart_long': ('honest', 'headers', dict(LONG, MinCW=3), {}, ['NeverRestart']),
    'adv_intent_invariants': ('adv', 'none', {}, {}, ['CommitDrainBound', 'NoStaleSyncAfterTarget', 'StoredChainConnected', 'RedlBufferConnected']),
    'honest_intent_invariants': ('honest', 'inv', LONG, {}, ['CommitDrainBound', 'NoStaleSyncAfterTarget', 'StoredChainConnected', 'RedlBufferConnected']),
    'adv_p2b1_intent': ('adv', 'none', dict(T1, P=2, B=1, Cmax=3), {}, ['CommitDrainBound', 'NoStaleSyncAfterTarget', 'StoredChainConnected', 'RedlBufferConnected']),
}

TBASE = dict(N=4, M=4, F=0, B=1, HRT=1, CST=4, HDT=9, MaxProtect=4, Delay=1, BlockInterval=3, AdvBudget=0,
             MaxRenewals=2, Mut='"none"')
TSW = ['Refill', 'RenewOn', 'KeepTimestampOn', 'PeerProgressOn']
TSAFE = ['AntiDoS', 'ProtectCount', 'SyncCount']
TLIVE = ['EventuallySynced', 'EvictionsStop']
TWO, ONE = ['p1', 'p2'], ['p1']
SLOWISH = dict(CST=2)
SLOW = dict(Delay=2, HDT=18)
ADV = dict(N=3, M=2, F=1, MaxProtect=1, BlockInterval=2)
INB = dict(N=3, M=2, F=1, MaxProtect=1, BlockInterval=2, Delay=3, HDT=2, HRT=1, AdvBudget=6)
TCFGS = {
    'timers_adversarial_peer': (TWO, ONE, TWO, dict(ADV, AdvBudget=4), [], TSAFE),
    'timers_no_honest': (ONE, [], ONE, ADV, [], TSAFE),
    'timers_inbound_peer': (TWO, ONE, ONE, INB, [], TSAFE),
    'timers_fast_peers': (TWO, TWO, TWO, {}, [], TSAFE),
    'fast_double_getheaders': (TWO, TWO, TWO, {}, [], ['SingleGetHeadersInFlight']),
    'fast_sync_aborted': (TWO, TWO, TWO, {}, [], ['NoHonestSyncAborted']),
    'fast_evicted_serving': (TWO, TWO, TWO, {}, [], ['NoEvictionWhileServing', 'HeadersTimeoutGoverns']),
    'fast1_double_getheaders': (ONE, ONE, ONE, {}, [], ['SingleGetHeadersInFlight', 'NoHonestSyncAborted', 'NoEvictionWhileServing']),
    'fast_timestamp_kept': (TWO, TWO, TWO, {}, ['KeepTimestampOn'],
                     ['SingleGetHeadersInFlight', 'NoHonestSyncAborted', 'NoEvictionWhileServing']),
    'slowish_preempted': (TWO, TWO, TWO, SLOWISH, [], ['HeadersTimeoutGoverns']),
    'slowish_renewed': (TWO, TWO, TWO, SLOWISH, ['RenewOn'], ['NoEvictionWhileServing', 'HeadersTimeoutGoverns']),
    'slowish_renewed_kept': (TWO, TWO, TWO, SLOWISH, ['RenewOn', 'KeepTimestampOn'],
                              ['NoEvictionWhileServing', 'HeadersTimeoutGoverns']),
    'slow_sync_aborted': (TWO, TWO, TWO, SLOW, [], ['NoHonestSyncAborted']),
    'slow_timestamp_kept': (TWO, TWO, TWO, SLOW, ['KeepTimestampOn'], ['NoHonestSyncAborted']),
    'fast_synced': (TWO, TWO, TWO, {}, ['Refill'], TLIVE),
    'slowish_synced': (TWO, TWO, TWO, SLOWISH, ['Refill'], TLIVE),
    'fast1_synced': (ONE, ONE, ONE, dict(HRT=2), ['Refill'], TLIVE),
    'slowish1_synced': (ONE, ONE, ONE, dict(SLOWISH, HRT=2), ['Refill'], TLIVE),
    'slowish1_renewed_synced': (ONE, ONE, ONE, dict(SLOWISH, HRT=2), ['Refill', 'RenewOn'], TLIVE),
    'slow_presync_evicted': (TWO, TWO, TWO, SLOW, [], ['NoEvictionWhileServing']),
    'slow_renewed_restart': (TWO, TWO, TWO, SLOW, ['RenewOn'], ['NoEvictionWhileServing']),
    'slow_progress_capped': (TWO, TWO, TWO, SLOW, ['RenewOn', 'PeerProgressOn'], ['NoEvictionWhileServing']),
    'slow_allfixes_capped': (TWO, TWO, TWO, SLOW, ['RenewOn', 'PeerProgressOn', 'KeepTimestampOn'],
                          ['NoEvictionWhileServing']),
    'antidos_limit_broken': (TWO, ONE, TWO, dict(ADV, AdvBudget=4, Mut='"antidos"'), [], ['AntiDoS']),
    'protect_cap_broken': (TWO, TWO, TWO, dict(MaxProtect=1, Mut='"protcap"'), [], ['ProtectCount']),
    'sync_count_undecremented': (TWO, ONE, TWO, dict(ADV, AdvBudget=4, Mut='"syncdec"'), [], ['SyncCount']),
    'inflight_tracking_off': (TWO, TWO, TWO, dict(Mut='"noinflight"'), [], ['SingleGetHeadersInFlight']),
    'headers_requests_stop': (ONE, ONE, ONE, dict(HRT=2, Mut='"nomore"'), ['Refill'], TLIVE),
    'peer_in_redownload': (TWO, TWO, TWO, {}, [], ['NeverRE']),
    'headers_fully_synced': (TWO, TWO, TWO, {}, [], ['NeverSynced']),
    'peer_protected': (TWO, TWO, TWO, {}, [], ['NeverProtected']),
    'old_chain_detected': (TWO, TWO, TWO, SLOWISH, [], ['NeverOldChain']),
    'headers_timeout_fires': (TWO, TWO, TWO, dict(Delay=4, HDT=2), [], ['NeverHeadersTimeout']),
    'adversary_evicted': (TWO, ONE, TWO, dict(ADV, AdvBudget=4), [], ['NeverEvicted']),
    'inbound_timeout_bypassed': (TWO, ONE, ONE, INB, [], ['NoInboundTimeoutBypass']),
}


def tset(xs):
    return '{' + ', '.join(f'"{x}"' for x in xs) + '}'


LCFGS = {
    'adv_presync_core': ('adv', 'none', T1, {}),
    'honest_sync_core': ('honest', 'none', T1, {}),
    'inv_announce_core': ('honest', 'inv', T1, {}),
    'headers_announce_core': ('honest', 'headers', T1, {}),
    'deep_fork_core': ('honest', 'headers', dict(T1, MinCW=5, Wmin=5), {}),
    'adv_presync_p2b1': ('adv', 'none', dict(T1, P=2, B=1, Cmax=3), {}),
    'adv_p3b3_core': ('adv', 'none', dict(T1, P=3, B=3, Cmax=2), {}),
    'adv_synced_core': ('adv', 'none', SYNCED, {}),
    'adv_neartip_core': ('adv', 'none', NEARTIP, {}),
    'adv_offline_24h': ('adv', 'none', OFFLINE, {}),
    'commit_verify_core': ('adv', 'none', T1, {'CommitCheckOn': False}),
    'transition_req_core': ('honest', 'none', T1, {'RequestOnTransitionOn': False}),
    'after_target_core': ('honest', 'inv', T1, {'SkipAfterTargetOn': False}),
    'commit_cap_core': ('adv', 'none', T1, {'MaxCommitOn': False}),
    'ancestor_gate_off': ('adv', 'none', SYNCED, {'AncestorGateOn': False}),
    'neartip_work_core': ('adv', 'none', NEARTIP, {'NearTipWorkOn': False}),
    'unk_not_cleared_core': ('honest', 'inv', T1, {'ClearUnkOn': False}),
}

PCFGS = {
    'peer_synced_node': (6, True, 6, 1, 'none', ['PNoForkStored', 'PSyncedNeverRedl', 'PNoOutTimeout'], False),
    'peer_ibd': (0, False, 6, 2, 'none', ['PNoForkStored'], False),
    'peer_offline_24h': (2, False, 6, 2, 'none', ['PNoForkStored'], False),
    'peer_single_outbound': (0, False, 6, 1, 'none', ['PNoForkStored', 'PNoOutTimeout'], False),
    'ibd_inbound_bypass': (0, False, 6, 2, 'none', ['PNoInboundBypassAfterTimeout'], False),
    'offline_inbound_bypass': (2, False, 6, 2, 'none', ['PNoInboundBypassAfterTimeout'], False),
    'outbound_headers_timeout': (0, False, 6, 2, 'none', ['PNoOutTimeout'], False),
    'peer_ibd_core': (0, False, 6, 2, 'none', [], False),
    'peer_offline_core': (2, False, 6, 2, 'none', [], False),
    'peer_synced_core': (6, True, 6, 1, 'none', [], False),
    'single_outbound_core': (0, False, 6, 1, 'none', [], False),
    'unconnecting_headers': (0, False, 6, 1, 'none', [], True),
    'peer_ancestor_off': (6, True, 6, 1, 'no_ancestor', [], False),
    'inbound_headers_timeout': (0, False, 6, 2, 'inbound_timeout', [], False),
    'antidos_work_zero': (6, True, 6, 1, 'zero_antidos', [], False),
    'pref_download_ungated': (0, False, 6, 1, 'no_pref_gate', [], False),
    'getheaders_unthrottled': (0, False, 6, 2, 'no_gh_throttle', [], False),
    'unconn_no_getheaders': (0, False, 6, 1, 'unconn_no_gh', [], True),
    'empty_headers_noreset': (0, False, 6, 1, 'no_empty_reset', [], False),
    'redownload_not_stored': (0, False, 6, 1, 'no_redl_store', [], False),
    'out_lowwork_nodisc': (2, False, 6, 2, 'out_lowwork_nodisc', [], False),
    'out_protect_off': (6, True, 6, 1, 'out_protect_off', [], False),
    'peer_ibd_intent': (0, False, 6, 2, 'none', ['PNoStaleRedlAfterDisconnect', 'PSyncCountConsistent'], True),
    'peer_offline_intent': (2, False, 6, 2, 'none', ['PNoStaleRedlAfterDisconnect', 'PSyncCountConsistent'], False),
}

RCFGS = {
    'refinement_adversarial': ('adv', 'none', {}),
    'refinement_honest': ('honest', 'inv', {}),
}

PRCFGS = {
    'peer_refinement_ibd': (0, False, 6, 2, 'none', False),
    'peer_refinement_synced': (6, True, 6, 1, 'none', False),
}

if __name__ == '__main__':
    for name, (mode, ann, size, sw, *wit) in CFGS.items():
        live = mode == 'honest' and not wit
        consts = [f'Mode = "{mode}"', f'AnnMode = "{ann}"']
        consts += [f'{k} = {v}' for k, v in dict(BASE, **size).items()]
        consts += [f'{k} = {"TRUE" if v else "FALSE"}' for k, v in dict(CODE, **sw).items()]
        cfgmeta.emit_cfg(D, name, 'LiveSpec' if live else 'Spec', consts,
                         wit[0] if wit else SAFE + (['NoAskOverflow'] if live else []),
                         ['Synced'] if live else (), indent='    ')

    for name, (peers, honest, outbound, size, on, props) in TCFGS.items():
        live = [p for p in props if p in TLIVE]
        consts = [f'Peers = {tset(peers)}', f'Honest = {tset(honest)}', f'Outbound = {tset(outbound)}', f'FullRelay = {tset(outbound)}']
        consts += [f'{k} = {v}' for k, v in dict(TBASE, **size).items()]
        consts += [f'{k} = {"TRUE" if k in on else "FALSE"}' for k in TSW]
        cfgmeta.emit_cfg(D, name, 'FairSpec' if live else 'Spec', consts, [p for p in props if p not in TLIVE], live, deadlock=True, indent='    ')

    for name, (mode, ann, size, sw) in LCFGS.items():
        consts = [f'Mode = "{mode}"', f'AnnMode = "{ann}"']
        consts += [f'{k} = {v}' for k, v in dict(BASE, **size).items()]
        consts += [f'{k} = {"TRUE" if v else "FALSE"}' for k, v in {**CODE, 'ClearUnkOn': True, **sw}.items()]
        cfgmeta.emit_cfg(D, name, 'LSpec', consts, type_inv='LTypeOK', indent='    ')

    for name, (tip_h, synced, wmin_h, nout, mut, invs, unconn) in PCFGS.items():
        consts = [f'TipH = {tip_h}', f'Synced = {"TRUE" if synced else "FALSE"}', f'WminH = {wmin_h}', f'NOut = {nout}',
                  f'Mut = "{mut}"', f'UnconnOn = {"TRUE" if unconn else "FALSE"}']
        cfgmeta.emit_cfg(D, name, 'PSpec', consts, invs, type_inv='PTypeOK', indent='    ')

    REF_INVS = ['RefTypeOK', 'RefMemoryBound', 'RefPreBelowTarget', 'RefHelpers']
    for name, (mode, ann, size) in RCFGS.items():
        consts = [f'Mode = "{mode}"', f'AnnMode = "{ann}"']
        consts += [f'{k} = {v}' for k, v in dict(BASE, **size).items()]
        consts += [f'{k} = {"TRUE" if v else "FALSE"}' for k, v in CODE.items()]
        cfgmeta.emit_cfg(D, name, 'Spec', consts, REF_INVS, ['RefSpec'], indent='    ')

    for name, (tip_h, synced, wmin_h, nout, mut, unconn) in PRCFGS.items():
        consts = [f'TipH = {tip_h}', f'Synced = {"TRUE" if synced else "FALSE"}', f'WminH = {wmin_h}', f'NOut = {nout}',
                  f'Mut = "{mut}"', f'UnconnOn = {"TRUE" if unconn else "FALSE"}']
        cfgmeta.emit_cfg(D, name, 'PSpec', consts, REF_INVS, ['RefSpec'], type_inv='PTypeOK', indent='    ')

    mods = ([f'HeadersSync:{n}' for n in CFGS] + [f'HeadersSyncTimers:{n}' for n in TCFGS]
            + [f'HeadersSyncLink:{n}' for n in LCFGS] + [f'HeadersSyncPeer:{n}' for n in PCFGS]
            + [f'HeadersSyncRef:{n}' for n in RCFGS] + [f'HeadersSyncPeerRef:{n}' for n in PRCFGS])
    print(' '.join(mods))
    props = [(n, c[-1]) for n, c in CFGS.items() if len(c) > 4] + [(n, c[5]) for n, c in TCFGS.items()] \
        + [(n, c[5]) for n, c in PCFGS.items()]
    cfgmeta.write(D, kind={'after_target_off': 'equivalent', 'sendheaders_gate_off': 'equivalent',
                           'slow_allfixes_capped': 'fix_violates', 'slow_progress_capped': 'fix_violates',
                           'slow_renewed_restart': 'fix_violates', 'slow_timestamp_kept': 'fix_violates',
                           'slowish_renewed': 'fix_violates', 'deep_restart': 'unreachable',
                           'inv_restart': 'unreachable'},
                  mut=dict({n: ','.join(k for k, v in c[3].items() if not v) for n, c in {**CFGS, **LCFGS}.items()},
                           redownload_buffer_one='B=1'),
                  fix={n: ','.join(k for k in c[4] if k != 'Refill') for n, c in TCFGS.items()},
                  witness={n: ','.join(i for i in ps if i in REACH) for n, ps in props},
                  module=dict(x.split(':')[::-1] for x in mods))
