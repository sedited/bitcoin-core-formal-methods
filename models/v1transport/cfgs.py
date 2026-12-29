import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE_INVS = (
    'TypeOK',
    'HeaderPosBound',
    'DataPosBound',
    'ValidHeaderOnlyInData',
    'ResetAfterError',
    'ConsumptionBound',
    'RejectConsistent',
    'CountsBound',
    'SendStateConsistent',
    'SendMoreExact',
)


def transport_cfg(bad_hdr=True, bad_msg=True, multi=True, send=False,
                  max_msgs=2, max_errs=1, max_tx=0, mut='none', inv=SAFE_INVS):
    t = 'SPECIFICATION Spec\nCONSTANTS\n'
    t += '    EnableBadHdr = %s\n' % ('TRUE' if bad_hdr else 'FALSE')
    t += '    EnableBadMsg = %s\n' % ('TRUE' if bad_msg else 'FALSE')
    t += '    EnableMulti = %s\n' % ('TRUE' if multi else 'FALSE')
    t += '    EnableSend = %s\n' % ('TRUE' if send else 'FALSE')
    t += '    MaxMsgs = %d\n' % max_msgs
    t += '    MaxErrs = %d\n' % max_errs
    t += '    MaxTx = %d\n' % max_tx
    t += '    Mut = "%s"\n' % mut
    t += 'INVARIANTS\n' + ''.join('    %s\n' % i for i in inv)
    t += 'CHECK_DEADLOCK FALSE\n'
    return ('V1Transport', t)


CFGS = {
    'recv_framing': transport_cfg(bad_hdr=True, bad_msg=True, multi=True, send=False, max_msgs=2, max_errs=1, max_tx=0),
    'send_framing': transport_cfg(bad_hdr=False, bad_msg=False, multi=False, send=True, max_msgs=2, max_errs=0, max_tx=2),
    'no_magic_check': transport_cfg(bad_hdr=True, bad_msg=False, multi=False, send=False, max_msgs=1, max_errs=1, max_tx=0, mut='no_magic'),
    'no_size_check': transport_cfg(bad_hdr=True, bad_msg=False, multi=False, send=False, max_msgs=1, max_errs=1, max_tx=0, mut='no_size'),
    'no_cksum_check': transport_cfg(bad_hdr=False, bad_msg=True, multi=False, send=False, max_msgs=1, max_errs=0, max_tx=0, mut='no_cksum'),
    'no_cmd_check': transport_cfg(bad_hdr=False, bad_msg=True, multi=False, send=False, max_msgs=1, max_errs=0, max_tx=0, mut='no_cmd'),
    'over_consume_chunk': transport_cfg(bad_hdr=False, bad_msg=False, multi=True, send=False, max_msgs=2, max_errs=0, max_tx=0, mut='over_consume'),
    'no_reset_on_err': transport_cfg(bad_hdr=True, bad_msg=False, multi=False, send=False, max_msgs=1, max_errs=1, max_tx=0, mut='no_reset'),
    'send_busy_overwrite': transport_cfg(bad_hdr=False, bad_msg=False, multi=False, send=True, max_msgs=1, max_errs=0, max_tx=1, mut='send_overwrite'),
    'bad_send_more': transport_cfg(bad_hdr=False, bad_msg=False, multi=False, send=True, max_msgs=1, max_errs=0, max_tx=1, mut='bad_more'),
    'no_magic_core': transport_cfg(bad_hdr=True, bad_msg=False, multi=False, send=False, max_msgs=1, max_errs=1, max_tx=0, mut='no_magic', inv=('TypeOK',)),
    'no_size_core': transport_cfg(bad_hdr=True, bad_msg=False, multi=False, send=False, max_msgs=1, max_errs=1, max_tx=0, mut='no_size', inv=('TypeOK',)),
    'no_cksum_core': transport_cfg(bad_hdr=False, bad_msg=True, multi=False, send=False, max_msgs=1, max_errs=0, max_tx=0, mut='no_cksum', inv=('TypeOK',)),
    'no_cmd_core': transport_cfg(bad_hdr=False, bad_msg=True, multi=False, send=False, max_msgs=1, max_errs=0, max_tx=0, mut='no_cmd', inv=('TypeOK',)),
    'over_consume_core': transport_cfg(bad_hdr=False, bad_msg=False, multi=True, send=False, max_msgs=2, max_errs=0, max_tx=0, mut='over_consume', inv=('TypeOK',)),
    'no_reset_core': transport_cfg(bad_hdr=True, bad_msg=False, multi=False, send=False, max_msgs=1, max_errs=1, max_tx=0, mut='no_reset', inv=('TypeOK',)),
    'send_overwrite_core': transport_cfg(bad_hdr=False, bad_msg=False, multi=False, send=True, max_msgs=1, max_errs=0, max_tx=1, mut='send_overwrite', inv=('TypeOK',)),
    'bad_more_core': transport_cfg(bad_hdr=False, bad_msg=False, multi=False, send=True, max_msgs=1, max_errs=0, max_tx=1, mut='bad_more', inv=('TypeOK',)),
    'reach_partial_hdr': transport_cfg(bad_hdr=False, bad_msg=False, multi=False, send=False, max_msgs=1, max_errs=0, max_tx=0, inv=('TypeOK', 'W_PartialHeader')),
    'reach_partial_data': transport_cfg(bad_hdr=False, bad_msg=False, multi=False, send=False, max_msgs=1, max_errs=0, max_tx=0, inv=('TypeOK', 'W_PartialData')),
    'reach_zero_len': transport_cfg(bad_hdr=False, bad_msg=False, multi=False, send=False, max_msgs=1, max_errs=0, max_tx=0, inv=('TypeOK', 'W_ZeroLenComplete')),
    'reach_bad_magic': transport_cfg(bad_hdr=True, bad_msg=False, multi=False, send=False, max_msgs=1, max_errs=1, max_tx=0, inv=('TypeOK', 'W_BadMagic')),
    'reach_oversize': transport_cfg(bad_hdr=True, bad_msg=False, multi=False, send=False, max_msgs=1, max_errs=1, max_tx=0, inv=('TypeOK', 'W_Oversize')),
    'reach_max_len_probe': transport_cfg(bad_hdr=True, bad_msg=False, multi=False, send=False, max_msgs=1, max_errs=0, max_tx=0, inv=('TypeOK', 'W_MaxLenProbe')),
    'reach_bad_cksum': transport_cfg(bad_hdr=False, bad_msg=True, multi=False, send=False, max_msgs=1, max_errs=0, max_tx=0, inv=('TypeOK', 'W_BadChecksum')),
    'reach_bad_cmd': transport_cfg(bad_hdr=False, bad_msg=True, multi=False, send=False, max_msgs=1, max_errs=0, max_tx=0, inv=('TypeOK', 'W_BadCommand')),
    'reach_multi_boundary': transport_cfg(bad_hdr=False, bad_msg=False, multi=True, send=False, max_msgs=2, max_errs=0, max_tx=0, inv=('TypeOK', 'W_MultiMsgBoundary')),
    'reach_valid_roundtrip': transport_cfg(bad_hdr=False, bad_msg=False, multi=False, send=False, max_msgs=2, max_errs=0, max_tx=0, inv=('TypeOK', 'W_ValidRoundtrip')),
    'reach_send_roundtrip': transport_cfg(bad_hdr=False, bad_msg=False, multi=False, send=True, max_msgs=2, max_errs=0, max_tx=2, inv=('TypeOK', 'W_SendRoundtrip')),
}

REACH = {
    'reach_partial_hdr',
    'reach_partial_data',
    'reach_zero_len',
    'reach_bad_magic',
    'reach_oversize',
    'reach_max_len_probe',
    'reach_bad_cksum',
    'reach_bad_cmd',
    'reach_multi_boundary',
    'reach_valid_roundtrip',
    'reach_send_roundtrip',
}

cfgmeta.run(D, CFGS,
            mut={n: [x for x in re.findall(r'Mut = "(\w+)"', t) if x != 'none'] for n, (m, t) in CFGS.items()},
            witness={n: [i for i in re.findall(r'^    (\w+)$', CFGS[n][1], re.M) if i != 'TypeOK'] for n in REACH},
            module={n: m for n, (m, t) in CFGS.items()})
