import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'TransientNeverWritesDisk',
    'ControlAliveImpliesSock',
    'SessionMatchesControlSock',
    'SessionImpliesKeyAndAddr',
    'PersistentKeySurvives',
    'PersistentCreateFailSavesKey',
    'InvalidIdTearsDown',
    'AcceptI2PErrTearsDown',
    'StreamErrPreservesSession',
    'ProxyErrorSemantics',
]

def cfg(transient=False, max_sessions=2, max_recreates=1, mut='none', invs=SAFE, mod='I2PSession', live=False, props=()):
    defs = dict(
        Transient='TRUE' if transient else 'FALSE',
        MaxSessions=max_sessions,
        MaxRecreates=max_recreates,
        Mut='"%s"' % mut,
    )
    return dict(mod=mod, defs=defs, invs=list(invs), live=live, props=list(props))

CFGS = {
    'persistent_session': cfg(transient=False, max_sessions=2, max_recreates=1),
    'transient_session': cfg(transient=True, max_sessions=2, max_recreates=1),
    'three_sessions': cfg(transient=False, max_sessions=3, max_recreates=1),
    'transient_key_written': cfg(transient=True, max_sessions=1, max_recreates=0, mut='transient_writes_disk'),
    'bad_port_session': cfg(transient=False, max_sessions=1, max_recreates=0, mut='bad_port_creates_session'),
    'port_proxy_error': cfg(transient=False, max_sessions=1, max_recreates=0, mut='bad_port_proxy_err'),
    'accept_invalid_keeps': cfg(transient=False, max_sessions=1, max_recreates=0, mut='accept_invalid_id_keep'),
    'connect_invalid_keeps': cfg(transient=False, max_sessions=1, max_recreates=0, mut='connect_invalid_id_keep'),
    'accept_error_keeps': cfg(transient=False, max_sessions=1, max_recreates=0, mut='accept_i2p_err_keep'),
    'unreachable_proxy_error': cfg(transient=False, max_sessions=1, max_recreates=0, mut='cant_reach_proxy_err'),
    'lookup_hides_error': cfg(transient=False, max_sessions=1, max_recreates=0, mut='lookup_fail_no_proxy_err'),
    'stream_error_drops': cfg(transient=False, max_sessions=1, max_recreates=0, mut='stream_err_disconnect'),
    'create_loses_key': cfg(transient=False, max_sessions=1, max_recreates=0, mut='create_fail_no_save_key'),
    'persistent_key_reused': cfg(transient=False, max_sessions=2, max_recreates=1, invs=['WNoPersistentReuse']),
    'control_drop_recovery': cfg(transient=False, max_sessions=2, max_recreates=0, invs=['WNoControlDropRecovery']),
    'accept_succeeds': cfg(transient=False, max_sessions=1, max_recreates=0, invs=['WNoAcceptOk']),
    'persistent_core': cfg(transient=False, max_sessions=2, max_recreates=1, invs=[]),
    'transient_core': cfg(transient=True, max_sessions=2, max_recreates=1, invs=[]),
    'key_written_core': cfg(transient=True, max_sessions=1, max_recreates=0, mut='transient_writes_disk', invs=[]),
    'port_session_core': cfg(transient=False, max_sessions=1, max_recreates=0, mut='bad_port_creates_session', invs=[]),
    'port_proxy_core': cfg(transient=False, max_sessions=1, max_recreates=0, mut='bad_port_proxy_err', invs=[]),
    'accept_invalid_core': cfg(transient=False, max_sessions=1, max_recreates=0, mut='accept_invalid_id_keep', invs=[]),
    'connect_invalid_core': cfg(transient=False, max_sessions=1, max_recreates=0, mut='connect_invalid_id_keep', invs=[]),
    'accept_error_core': cfg(transient=False, max_sessions=1, max_recreates=0, mut='accept_i2p_err_keep', invs=[]),
    'unreachable_core': cfg(transient=False, max_sessions=1, max_recreates=0, mut='cant_reach_proxy_err', invs=[]),
    'lookup_hides_core': cfg(transient=False, max_sessions=1, max_recreates=0, mut='lookup_fail_no_proxy_err', invs=[]),
    'stream_drops_core': cfg(transient=False, max_sessions=1, max_recreates=0, mut='stream_err_disconnect', invs=[]),
    'loses_key_core': cfg(transient=False, max_sessions=1, max_recreates=0, mut='create_fail_no_save_key', invs=[]),
    'persistent_refines_ref': cfg(transient=False, max_sessions=2, max_recreates=1,
                                    invs=['RefTypeOK', 'RefTransientNoDisk', 'RefHelpers'],
                                    mod='I2PSessionRef', props=['RefSpec']),
    'transient_refines_ref': cfg(transient=True, max_sessions=2, max_recreates=1,
                                   invs=['RefTypeOK', 'RefTransientNoDisk', 'RefHelpers'],
                                   mod='I2PSessionRef', props=['RefSpec']),
    'persistent_session_live': cfg(transient=False, max_sessions=2, max_recreates=1, invs=SAFE, live=True,
                                   props=['InterruptedListeningExits', 'DeadControlRecovers']),
    'transient_session_live': cfg(transient=True, max_sessions=2, max_recreates=1, invs=SAFE, live=True,
                                  props=['InterruptedListeningExits', 'DeadControlRecovers']),
    'accept_intr_stalls': cfg(transient=False, max_sessions=2, max_recreates=0, mut='accept_ignores_interrupt',
                              invs=SAFE, live=True, props=['InterruptedListeningExits']),
    'reuse_dead_ctrl_stalls': cfg(transient=False, max_sessions=2, max_recreates=0, mut='reuse_dead_ctrl',
                                  invs=SAFE, live=True, props=['DeadControlRecovers']),
}

cfgmeta.run(D, CFGS)
