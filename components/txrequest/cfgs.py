import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

CFGS = {
    'served_eventually': ('TxRequest', 'SPECIFICATION LiveSpec\nCONSTANTS\n    Peers = {p1, p2}\n    Hashes = {h1}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = FALSE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    OneSelected\nPROPERTIES\n    CandidateServed\n    RequestEnds\nCHECK_DEADLOCK FALSE\n'),
    'no_reselect_live': ('TxRequest', 'SPECIFICATION LiveSpec\nCONSTANTS\n    Peers = {p1, p2}\n    Hashes = {h1}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = FALSE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = FALSE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nPROPERTIES\n    CandidateServed\nCHECK_DEADLOCK FALSE\n'),
    'old_uncompleted': ('TxRequest', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2, p3}\n    Hashes = {h1}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = FALSE\n    ArbitraryReq = TRUE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    OneSelected\n    BestIsMax\n    SelectedIfSelectable\n    NoOnlyCompleted\n    TimeOK\n    RequestOnce\nSYMMETRY PeerSym\nCHECK_DEADLOCK FALSE\n'),
    'completed_kept': ('TxRequest', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2, p3}\n    Hashes = {h1}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = FALSE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = FALSE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    OneSelected\n    BestIsMax\n    SelectedIfSelectable\n    NoOnlyCompleted\n    TimeOK\n    RequestOnce\nSYMMETRY PeerSym\nCHECK_DEADLOCK FALSE\n'),
    'best_undemoted': ('TxRequest', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2, p3}\n    Hashes = {h1}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = FALSE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = TRUE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    OneSelected\n    BestIsMax\n    SelectedIfSelectable\n    NoOnlyCompleted\n    TimeOK\n    RequestOnce\nSYMMETRY PeerSym\nCHECK_DEADLOCK FALSE\n'),
    'back_undemoted': ('TxRequest', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2, p3}\n    Hashes = {h1}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = TRUE\n    TimeBack = TRUE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = FALSE\nINVARIANTS\n    OneSelected\n    BestIsMax\n    SelectedIfSelectable\n    NoOnlyCompleted\n    TimeOK\n    RequestOnce\nSYMMETRY PeerSym\nCHECK_DEADLOCK FALSE\n'),
    'any_requested': ('TxRequest', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2, p3}\n    Hashes = {h1}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = FALSE\n    TimeBack = FALSE\n    ReqOnlyBestOn = FALSE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    OneSelected\n    BestIsMax\n    SelectedIfSelectable\n    NoOnlyCompleted\n    TimeOK\n    RequestOnce\nSYMMETRY PeerSym\nCHECK_DEADLOCK FALSE\n'),
    'no_reselect': ('TxRequest', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2, p3}\n    Hashes = {h1}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = FALSE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = FALSE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    OneSelected\n    BestIsMax\n    SelectedIfSelectable\n    NoOnlyCompleted\n    TimeOK\n    RequestOnce\nSYMMETRY PeerSym\nCHECK_DEADLOCK FALSE\n'),
    'no_swap': ('TxRequest', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2, p3}\n    Hashes = {h1}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = FALSE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = FALSE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    OneSelected\n    BestIsMax\n    SelectedIfSelectable\n    NoOnlyCompleted\n    TimeOK\n    RequestOnce\nSYMMETRY PeerSym\nCHECK_DEADLOCK FALSE\n'),
    'three_peers': ('TxRequest', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2, p3}\n    Hashes = {h1}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = FALSE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    OneSelected\n    BestIsMax\n    SelectedIfSelectable\n    NoOnlyCompleted\n    TimeOK\n    RequestOnce\nSYMMETRY PeerSym\nCHECK_DEADLOCK FALSE\n'),
    'clock_back': ('TxRequest', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2, p3}\n    Hashes = {h1}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = TRUE\n    TimeBack = TRUE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    OneSelected\n    BestIsMax\n    SelectedIfSelectable\n    NoOnlyCompleted\n    TimeOK\n    RequestOnce\nSYMMETRY PeerSym\nCHECK_DEADLOCK FALSE\n'),
    'two_hashes': ('TxRequest', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2}\n    Hashes = {h1, h2}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = TRUE\n    TimeBack = TRUE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    OneSelected\n    BestIsMax\n    SelectedIfSelectable\n    NoOnlyCompleted\n    TimeOK\n    RequestOnce\nSYMMETRY PeerSym\nCHECK_DEADLOCK FALSE\n'),
    'best_ready': ('TxRequest', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2, p3}\n    Hashes = {h1}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = FALSE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    WBestAndReady\nSYMMETRY PeerSym\nCHECK_DEADLOCK FALSE\n'),
    'request_completed': ('TxRequest', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2, p3}\n    Hashes = {h1}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = FALSE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    WCompleted\nSYMMETRY PeerSym\nCHECK_DEADLOCK FALSE\n'),
    'best_picked': ('TxRequest', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2, p3}\n    Hashes = {h1}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = FALSE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    WPickBest\nSYMMETRY PeerSym\nCHECK_DEADLOCK FALSE\n'),
    'beside_completed': ('TxRequest', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2, p3}\n    Hashes = {h1}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = FALSE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    WReqAndCompleted\nSYMMETRY PeerSym\nCHECK_DEADLOCK FALSE\n'),
    'hash_requested': ('TxRequest', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2, p3}\n    Hashes = {h1}\n    MaxT = 2\n    Interval = 2\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = FALSE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    WRequested\nSYMMETRY PeerSym\nCHECK_DEADLOCK FALSE\n'),
    'refines_three_peers': ('TxRequestRef', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2, p3}\n    Hashes = {h1}\n    MaxT = 1\n    Interval = 1\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = FALSE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    RefTypeOK\n    RefOneInFlight\n    RefNoOnlyCompleted\n    RefReqBool\n    RefStateMap\n    RefBounds\n    RefHelpers\nPROPERTIES\n    RefSpec\nCHECK_DEADLOCK FALSE\n'),
    'refines_clock_back': ('TxRequestRef', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2}\n    Hashes = {h1, h2}\n    MaxT = 0\n    Interval = 1\n    Delays = {0}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = TRUE\n    TimeBack = TRUE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\nINVARIANTS\n    RefTypeOK\n    RefOneInFlight\n    RefNoOnlyCompleted\n    RefReqBool\n    RefStateMap\n    RefBounds\n    RefHelpers\nPROPERTIES\n    RefSpec\nCHECK_DEADLOCK FALSE\n'),
    'forget_type': ('TxRequest', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2, p3}\n    Hashes = {h1}\n    MaxT = 1\n    Interval = 1\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = FALSE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\n    ForgetTypeOn = TRUE\n    ForgetTypeOnlyOn = TRUE\nINVARIANTS\n    OneSelected\n    BestIsMax\n    SelectedIfSelectable\n    NoOnlyCompleted\n    TimeOK\n    RequestOnce\nSYMMETRY PeerSym\nCHECK_DEADLOCK FALSE\n'),
    'forget_type_live': ('TxRequest', 'SPECIFICATION LiveSpec\nCONSTANTS\n    Peers = {p1, p2}\n    Hashes = {h1}\n    MaxT = 1\n    Interval = 1\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = FALSE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\n    ForgetTypeOn = TRUE\n    ForgetTypeOnlyOn = TRUE\nINVARIANTS\n    OneSelected\nPROPERTIES\n    CandidateServed\n    RequestEnds\nCHECK_DEADLOCK FALSE\n'),
    'refines_forget_type': ('TxRequestRef', 'SPECIFICATION Spec\nCONSTANTS\n    Peers = {p1, p2}\n    Hashes = {h1}\n    MaxT = 1\n    Interval = 1\n    Delays = {0, 1}\n    ReselectOn = TRUE\n    SwapOn = TRUE\n    DeleteCompletedOn = TRUE\n    DemoteOldBestOn = TRUE\n    CompleteOldReqOn = TRUE\n    ArbitraryReq = FALSE\n    TimeBack = FALSE\n    ReqOnlyBestOn = TRUE\n    DemoteOnBackOn = TRUE\n    ForgetTypeOn = TRUE\n    ForgetTypeOnlyOn = TRUE\nINVARIANTS\n    RefTypeOK\n    RefOneInFlight\n    RefNoOnlyCompleted\n    RefReqBool\n    RefStateMap\n    RefBounds\n    RefHelpers\nPROPERTIES\n    RefSpec\nCHECK_DEADLOCK FALSE\n'),
}

for _k, (_m, _t) in list(CFGS.items()):
    if 'ForgetTypeOn' not in _t:
        CFGS[_k] = (_m, _t.replace('    DemoteOnBackOn = TRUE\n', '    DemoteOnBackOn = TRUE\n    ForgetTypeOn = FALSE\n    ForgetTypeOnlyOn = TRUE\n').replace('    DemoteOnBackOn = FALSE\n', '    DemoteOnBackOn = FALSE\n    ForgetTypeOn = FALSE\n    ForgetTypeOnlyOn = TRUE\n'))

TR_SAFE = ['OneSelected', 'BestIsMax', 'SelectedIfSelectable', 'NoOnlyCompleted', 'TimeOK', 'RequestOnce']


def _s(xs):
    return '{' + ', '.join('"%s"' % x for x in xs) + '}'


def _tr_link_cfg(peers, hashes, max_t=1, interval=1, delays=(0, 1),
                 reselect=True, swap=True, delete_completed=True, demote_old_best=True,
                 complete_old_req=True, arb_req=False, time_back=False,
                 req_only_best=True, demote_on_back=True, forget_type=False,
                 forget_type_only=True, invs=None):
    b = lambda x: 'TRUE' if x else 'FALSE'
    defs = {
        'Peers': _s(peers),
        'Hashes': _s(hashes),
        'MaxT': str(max_t),
        'Interval': str(interval),
        'Delays': '{' + ', '.join(str(x) for x in delays) + '}',
        'ReselectOn': b(reselect),
        'SwapOn': b(swap),
        'DeleteCompletedOn': b(delete_completed),
        'DemoteOldBestOn': b(demote_old_best),
        'CompleteOldReqOn': b(complete_old_req),
        'ArbitraryReq': b(arb_req),
        'TimeBack': b(time_back),
        'ReqOnlyBestOn': b(req_only_best),
        'DemoteOnBackOn': b(demote_on_back),
        'ForgetTypeOn': b(forget_type),
        'ForgetTypeOnlyOn': b(forget_type_only),
    }
    return (peers, hashes, defs, list(TR_SAFE if invs is None else invs))


TR_LINK_CFGS = {
    'three_peers_core': _tr_link_cfg(['p1', 'p2', 'p3'], ['h1'], max_t=0, interval=1, delays=(0,)),
    'clock_back_core': _tr_link_cfg(['p1', 'p2'], ['h1'], max_t=1, interval=1, delays=(0, 1), arb_req=True, time_back=True),
    'two_hashes_core': _tr_link_cfg(['p1', 'p2'], ['h1', 'h2'], max_t=0, interval=1, delays=(0,), arb_req=False, time_back=False),
    'forget_type_core': _tr_link_cfg(['p1', 'p2'], ['h1'], max_t=0, interval=1, delays=(0,), forget_type=True),
    'forget_type_all_core': _tr_link_cfg(['p1', 'p2'], ['h1'], max_t=0, interval=1, delays=(0,), forget_type=True, forget_type_only=False, invs=[]),
    'no_reselect_core': _tr_link_cfg(['p1', 'p2'], ['h1'], max_t=1, interval=1, delays=(0,), reselect=False, invs=[]),
    'no_swap_core': _tr_link_cfg(['p1', 'p2'], ['h1'], max_t=1, interval=1, delays=(0, 1), swap=False, invs=[]),
    'completed_kept_core': _tr_link_cfg(['p1', 'p2'], ['h1'], max_t=1, interval=1, delays=(0,), delete_completed=False, invs=[]),
    'best_undemoted_core': _tr_link_cfg(['p1', 'p2'], ['h1'], max_t=1, interval=1, delays=(0,), arb_req=True, demote_old_best=False, invs=[]),
    'old_uncompleted_core': _tr_link_cfg(['p1', 'p2'], ['h1'], max_t=1, interval=1, delays=(0,), arb_req=True, complete_old_req=False, invs=[]),
    'any_requested_core': _tr_link_cfg(['p1', 'p2'], ['h1'], max_t=1, interval=1, delays=(0, 1), req_only_best=False, invs=[]),
    'back_undemoted_core': _tr_link_cfg(['p1', 'p2'], ['h1'], max_t=1, interval=1, delays=(0, 1), time_back=True, demote_on_back=False, invs=[]),
}


def emit_tr_link(name, spec):
    peers, hashes, defs, invs = spec
    extra = []
    acts = ['LTick', 'LBack']
    for p in peers:
        extra.extend(['Disc_%s == TRUE /\\ LDisc("%s")' % (p, p), 'GetRequestable_%s == TRUE /\\ GetRequestable("%s")' % (p, p)])
        acts.extend(['Disc_%s' % p, 'GetRequestable_%s' % p])
        for h in hashes:
            extra.extend([
                'Inv_%s_%s == TRUE /\\ \\E pref \\in BOOLEAN, d \\in Delays, w \\in Types : LInv("%s", "%s", pref, d, w)' % (p, h, p, h),
                'Resp_%s_%s == TRUE /\\ LResp("%s", "%s")' % (p, h, p, h),
                'ArbReq_%s_%s == TRUE /\\ LArbReq("%s", "%s")' % (p, h, p, h),
            ])
            acts.extend(['Inv_%s_%s' % (p, h), 'Resp_%s_%s' % (p, h), 'ArbReq_%s_%s' % (p, h)])
    for h in hashes:
        extra.append('Forget_%s == TRUE /\\ LForget("%s")' % (h, h))
        acts.append('Forget_%s' % h)
        if defs['ForgetTypeOn'] == 'TRUE':
            for w_idx, w_val in [('0', 'FALSE'), ('1', 'TRUE')]:
                extra.append('ForgetType_%s_%s == TRUE /\\ LForgetType("%s", %s)' % (h, w_idx, h, w_val))
                acts.append('ForgetType_%s_%s' % (h, w_idx))
    cfgmeta.emit_mc(D, name, 'TxRequestLink', defs, 'LinkSpec', invs,
                    extra_tla=cfgmeta.link_tla(acts, extra, 'LinkInit', 'lvars'), type_inv='LinkTypeOK', tlc=True)


def emit_any(name, c):
    if name in TR_LINK_CFGS:
        emit_tr_link(name, c)
        return None
    module, text = c
    if '\nINVARIANTS\n' in text:
        text = text.replace('\nINVARIANTS\n', '\nINVARIANTS\n    TypeOK\n')
    else:
        text = re.sub(r'\n(PROPERTIES|SYMMETRY|CHECK_DEADLOCK)', r'\nINVARIANTS\n    TypeOK\n\1', text, count=1)
    with open(D + name + '.cfg', 'w') as f:
        f.write(text)
    return '%s:%s' % (module, name)


if __name__ == '__main__':
    off = {n: [k for k in re.findall(r'(\w+On) = FALSE', t) if k != 'ForgetTypeOn'] for n, (_, t) in CFGS.items()}
    off.update({n: [k for k, v in c[2].items() if k.endswith('On') and v == 'FALSE' and k != 'ForgetTypeOn'] for n, c in TR_LINK_CFGS.items()})
    cfgmeta.run(D, {**CFGS, **TR_LINK_CFGS}, emit_any, mut=off)
