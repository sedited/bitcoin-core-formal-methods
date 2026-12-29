import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')


def cfg(spec, rt, g=2, rst=0, retry=True, check=True, mut='none', inv=(), props=()):
    t = 'SPECIFICATION %s\nCONSTANTS\n    RT = "%s"\n    G = %d\n    MaxRst = %d\n' % (spec, rt, g, rst)
    t += '    V1RetryOn = %s\n    RecvEmptyCheckOn = %s\n    Mut = "%s"\n' % (
        'TRUE' if retry else 'FALSE', 'TRUE' if check else 'FALSE', mut)
    t += 'INVARIANTS\n' + ''.join('    %s\n' % i for i in ('TypeOK',) + tuple(inv))
    if props:
        t += 'PROPERTIES\n' + ''.join('    %s\n' % p for p in props)
    return ('V2Handshake', t + 'CHECK_DEADLOCK FALSE\n')


def framing_cfg(max_msgs=3, allow_decoy=False, allow_faults=False, chunk_bytes=0, rekey_step=False, mut='none'):
    t = 'SPECIFICATION Spec\nCONSTANTS\n    MaxMsgs = %d\n' % (max_msgs,)
    t += '    AllowDecoy = %s\n    AllowFaults = %s\n    ChunkBytes = %d\n    RekeyStep = %s\n    Mut = "%s"\n' % (
        'TRUE' if allow_decoy else 'FALSE',
        'TRUE' if allow_faults else 'FALSE',
        chunk_bytes,
        'TRUE' if rekey_step else 'FALSE',
        mut)
    t += 'INVARIANTS\n    TypeOK\n    WirePacked\n    NoAppDataBeforeReady\n    Conservation\n    ResConsistent\n    ExactAuthenticDelivery\n    ErrorIsTerminal\n    NoFalseAccept\n    SendBufferBounded\n'
    return ('V2Framing', t + 'CHECK_DEADLOCK FALSE\n')


CFGS = {
    'v1_peer_connects': cfg('LiveSpec', 'v1', props=['Connects']),
    'v1_no_reconnect': cfg('LiveSpec', 'v1', retry=False, props=['Connects']),
    'v1first_connects': cfg('LiveSpec', 'v1first', props=['Connects']),
    'v2_peer_connects': cfg('LiveSpec', 'v2', inv=['NoDowngradeWithoutReset'], props=['Connects']),
    'v2_peer_reset': cfg('Spec', 'v2', rst=1, inv=['NoDowngradeWithoutReset', 'DowngradeOnlyBeforeFirstByte']),
    'v2_reset_unguarded': cfg('Spec', 'v2', rst=1, check=False, inv=['DowngradeOnlyBeforeFirstByte']),
    'v2_reset_downgrades': cfg('Spec', 'v2', rst=1, inv=['NoDowngrade']),
    'v2peer_rejects_v2': cfg('LiveSpec', 'v2', mut='rejectv2', inv=['NoDowngradeWithoutReset']),
    'v2_handshake_completes': cfg('Spec', 'v2', inv=['NotOk2']),
    'v1_fallback_completes': cfg('Spec', 'v1', inv=['NotOk1']),
    'v1fallback_after_reset': cfg('Spec', 'v2', rst=1, inv=['NotOk1']),
    'v1first_fails': cfg('Spec', 'v1first', inv=['NotFailed']),
    'v1first_past_key': cfg('Spec', 'v1first', inv=['NotPastKey']),
    'v1first_fails_late': cfg('Spec', 'v1first', inv=['NotFailedAfterBytes']),
    'reset_fails_late': cfg('Spec', 'v2', rst=1, inv=['NotFailedAfterBytes']),
    'v2_responder_reset': cfg('Spec', 'v2', g=1, rst=1),
    'v1_responder_reset': cfg('Spec', 'v1', g=1, rst=1),
    'v1first_responder_reset': cfg('Spec', 'v1first', g=1, rst=1),
    'v2_responder_unguarded': cfg('Spec', 'v2', g=1, rst=1, check=False),
    'v1_responder_rejected': cfg('Spec', 'v1', g=1, rst=1, mut='h2'),
    'v2_responder_rejects': cfg('Spec', 'v2', g=1, rst=0, mut='rejectv2'),
    'v2_early_done': cfg('Spec', 'v2', g=1, rst=0, mut='early_done'),
    'v2_message_framing': framing_cfg(max_msgs=3),
    'v2_framing_decoy_rekey': framing_cfg(max_msgs=2, allow_decoy=True, allow_faults=False, chunk_bytes=1, rekey_step=True),
    'v2_framing_faults': framing_cfg(max_msgs=2, allow_decoy=True, allow_faults=True, chunk_bytes=1, rekey_step=False),
    'v2_framing_bad_deliver': framing_cfg(max_msgs=1, mut='bad_deliver'),
    'v2_framing_tamper_ok': framing_cfg(max_msgs=1, allow_faults=True, chunk_bytes=1, mut='tamper_recov'),
}

REACH = {'v2_handshake_completes', 'v1_fallback_completes', 'v1fallback_after_reset', 'v1first_fails', 'v1first_past_key',
         'v1first_fails_late', 'reset_fails_late', 'v2_reset_downgrades'}

cfgmeta.run(D, CFGS, kind={'v2_responder_unguarded': 'equivalent', 'v1first_connects': 'design'}, prop={'v1first_connects': 'liveness'},
            mut={n: [x for x in re.findall(r'Mut = "(\w+)"', t) if x != 'none'] + [k for k in ('V1RetryOn', 'RecvEmptyCheckOn') if '%s = FALSE' % k in t]
                 for n, (m, t) in CFGS.items()},
            witness={n: [i for i in re.findall(r'^    (\w+)$', CFGS[n][1], re.M) if i != 'TypeOK'] for n in REACH},
            module={n: m for n, (m, t) in CFGS.items()})
