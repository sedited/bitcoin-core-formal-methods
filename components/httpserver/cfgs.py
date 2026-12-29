import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')


def b(v):
    return 'TRUE' if v else 'FALSE'


def r(cl=False, sz=1, out='ok', v=1):
    return '[cl |-> %s, sz |-> %d, out |-> "%s", v |-> %d]' % (b(cl), sz, out, v)


def seq(xs):
    return '<< ' + ', '.join(xs) + ' >>'


FIXES = ['FixCloseStop', 'FixKaLock', 'FixThrowClose', 'FixParseFlush', 'FixFreshIdle', 'FixListenSpin', 'FixSilent']
BASE = dict(NW=1, SplitOn=False, MaxConn=2, QDepth=2, KCap=1, SendCap=1, ShutdownOn=True, TimeoutOn=False,
            DeadlineOn=True, AbortOn=False, ResetOn=False, SendBlockOn=False, SlowOn=False,
            OldSendReady=False, Mut='"none"')
SAFE = ['InOrderInv', 'ReadyImpliesData', 'OneInFlight', 'CleanStop', 'Alive']
ERRS = ['NoExecAfterClose', 'NoSentAfterClose', 'NoCloseKept', 'NoTruncated', 'NoPriorTruncated', 'NoSpin']
ALL = SAFE + ['NoErrors']
REQ_FIX = ['FixCloseStop', 'FixKaLock', 'FixThrowClose', 'FixParseFlush', 'FixListenSpin']

KA = [[r(sz=2), r()]]
CLOSE = [[r(cl=True), r()]]
RACE = [[r(sz=2), r(cl=True)]]
THROW = [[r(out='throw'), r()]]
PARSE = [[r(sz=2), r(out='bad')]]

CFGS = {
    'keepalive_two': dict(scripts=KA, NW=2, SplitOn=True, AbortOn=True, TimeoutOn=True, invs=SAFE + ERRS[:5]),
    'keepalive_three': dict(scripts=[[r(sz=2), r(), r(sz=2)]], NW=2, SendCap=0, TimeoutOn=True, invs=SAFE + ERRS[:5]),
    'old_send_ready': dict(scripts=[[r(sz=2), r()]], OldSendReady=True, SendCap=1, invs=['ReadyImpliesData']),
    'pipelined_close_executed': dict(scripts=CLOSE, invs=['NoExecAfterClose']),
    'pipelined_close_answered': dict(scripts=CLOSE, invs=['NoSentAfterClose']),
    'keepalive_race_stop': dict(scripts=RACE, NW=2, fix=['FixCloseStop'], invs=['NoTruncated']),
    'throwing_then_close': dict(scripts=THROW, invs=['NoExecAfterClose']),
    'throwing_close_stop': dict(scripts=THROW, fix=['FixCloseStop'], invs=['NoCloseKept']),
    'parse_error_truncates': dict(scripts=PARSE, invs=['NoPriorTruncated']),
    'listener_spins': dict(scripts=[[r()]], invs=['NoSpin']),
    'idle_blocks_shutdown': dict(scripts=[[]], DeadlineOn=False, live=['ShutdownCompletes']),
    'silent_never_settles': dict(scripts=[[r(out='silent'), r()]], ShutdownOn=False, TimeoutOn=True, live=['Settles']),
    'pipelined_close': dict(scripts=CLOSE, fix=REQ_FIX, invs=ALL),
    'keepalive_race': dict(scripts=RACE, NW=2, fix=REQ_FIX, invs=ALL),
    'throwing_handler': dict(scripts=THROW, fix=REQ_FIX, invs=ALL),
    'parse_error': dict(scripts=PARSE, fix=REQ_FIX, invs=ALL),
    'listener_at_limit': dict(scripts=[[r()]], fix=['FixListenSpin'], invs=['NoSpin']),
    'idle_shutdown': dict(scripts=[[]], DeadlineOn=False, fix=['FixFreshIdle'], live=['ShutdownCompletes']),
    'silent_handler_settles': dict(scripts=[[r(out='silent'), r()]], ShutdownOn=False, TimeoutOn=True, fix=['FixSilent'],
                         live=['Settles']),
}


def mut(x):
    return '"%s"' % x


KA2 = [[r(sz=2), r()]]
CAL = {
    'busy_read': dict(scripts=KA2, NW=2, Mut=mut('busy'), invs=['OneInFlight']),
    'busy_read_reordered': dict(scripts=KA2, NW=2, Mut=mut('busy'), invs=['InOrderInv']),
    'worker_no_reference': dict(scripts=KA2, AbortOn=True, Mut=mut('noref'), invs=['Alive']),
    'conns_kept': dict(scripts=[[]], Mut=mut('noclear'), invs=['CleanStop']),
    'late_queue': dict(scripts=[[r()]], Mut=mut('lateq'), invs=['InOrderInv', 'CleanStop']),
    'busy_disconnect': dict(scripts=[[r(sz=2)]], fix=REQ_FIX, Mut=mut('discbusy'), invs=['NoTruncated']),
    'unlimited_conns': dict(scripts=[[], []], MaxConn=1, Mut=mut('nolimit'), invs=['ConnLimit']),
    'unthrottled_receive': dict(scripts=[[r(), r(), r()]], Mut=mut('recvalways'), props=['RecvThrottled']),
    'no_send_cap': dict(scripts=[[r(sz=2), r(), r(sz=2)]], SendCap=0, Mut=mut('nosendcap'), invs=['SendBound']),
    'queue_strong_reference': dict(scripts=KA2, AbortOn=True, TimeoutOn=True, Mut=mut('strongref'), props=['WeakRefDrop']),
}
CFGS.update({
    'connection_limit': dict(scripts=[[], []], MaxConn=1, invs=SAFE + ERRS[:5] + ['ConnLimit']),
    'receive_throttled': dict(scripts=[[r(), r(), r()]], props=['RecvThrottled']),
    'send_buffer_bound': dict(scripts=[[r(sz=2), r(), r(sz=2)]], SendCap=0, invs=['SendBound']),
    'weak_reference_dropped': dict(scripts=KA2, AbortOn=True, TimeoutOn=True, props=['WeakRefDrop']),
})
W = dict(fix=REQ_FIX, TimeoutOn=True)
REACH = {
    'all_requests_answered': dict(scripts=KA2, invs=['Reach_Answered'], **W),
    'shutdown_all_answered': dict(scripts=KA2, invs=['Reach_Done'], **W),
    'complete_request_held': dict(scripts=[[r(sz=2), r(), r()]], SendCap=0, invs=['Reach_Held'], **W),
    'partial_request': dict(scripts=KA2, SplitOn=True, invs=['Reach_Partial'], **W),
    'worker_sending': dict(scripts=KA2, invs=['Reach_OSend'], **W),
    'send_ready_drain': dict(scripts=KA2, invs=['Reach_IODrain'], **W),
    'helper_worker_runs': dict(scripts=KA2, invs=['Reach_Helper'], **W),
    'return_after_erase': dict(scripts=KA2, AbortOn=True, invs=['Reach_RetLife'], **W),
    'return_beside_holder': dict(scripts=KA2, NW=2, AbortOn=True, invs=['Reach_RetLock'], **W),
    'forced_disconnect': dict(scripts=[[]], invs=['Reach_Forced'], fix=REQ_FIX),
    'disconnect_all': dict(scripts=KA2, invs=['Reach_All'], **W),
    'timeout_disconnect': dict(scripts=KA2, invs=['Reach_Timeout'], **W),
    'queued_work_dropped': dict(scripts=KA2, AbortOn=True, invs=['Reach_Dropped'], **W),
}
CFGS['connection_lifetime'] = dict(scripts=[[r(sz=2), r(cl=True)]], NW=2, AbortOn=True, TimeoutOn=True, fix=REQ_FIX,
                               invs=ALL)
LINK = {
    'single_request_shutdown': dict(scripts=[[r()]], NW=1, SendCap=4, KCap=2, ShutdownOn=True, invs=[]),
    'split_request_abort': dict(scripts=[[r(sz=2)]], NW=1, SplitOn=True, AbortOn=True, SendCap=4, KCap=1, ShutdownOn=False, invs=[]),
    'malformed_request': dict(scripts=[[r(out='bad')]], NW=1, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'connection_close_request': dict(scripts=[[r(cl=True)]], NW=1, TimeoutOn=True, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'connection_limit_core': dict(scripts=[[], []], NW=1, MaxConn=1, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'keepalive_two_core': dict(scripts=[[r(), r()]], NW=1, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'request_body_split': dict(scripts=[[r()]], NW=1, SplitOn=True, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'split_request_close': dict(scripts=[[r(cl=True)]], NW=1, SplitOn=True, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'keepalive_then_close': dict(scripts=[[r(v=0), r(cl=True, v=0)]], NW=1, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'no_content_reply': dict(scripts=[[r(out='nocontent'), r(cl=True)]], NW=1, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'partial_send_ready_core': dict(scripts=[[r(sz=2), r()]], NW=1, SendCap=1, KCap=2, ShutdownOn=False, invs=[]),
    'queue_full_reject': dict(scripts=[[r()]], NW=1, QDepth=0, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'content_too_large': dict(scripts=[[r(out='toolarge')]], NW=1, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'recv_reset_abort': dict(scripts=[[r()]], NW=1, AbortOn=True, ResetOn=True, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'send_close_wouldblock': dict(scripts=[[r(sz=2, cl=True)]], NW=1, SendCap=1, KCap=1, SendBlockOn=True, ShutdownOn=False, invs=[]),
    'send_buf_boundary': dict(scripts=[[r(out='big'), r()]], NW=1, SendCap=1, KCap=0, ShutdownOn=False, invs=[]),
    'slow_request_timeout': dict(scripts=[[r()]], NW=1, SlowOn=True, TimeoutOn=True, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'methods_and_versions': dict(scripts=[[r(v=9), r(cl=True)]], NW=1, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'bad_version_len': dict(scripts=[[r(out='bad', v=2)]], NW=1, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'bad_version_minor': dict(scripts=[[r(out='bad', v=3)]], NW=1, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'chunked_too_large': dict(scripts=[[r(out='toolarge', v=2)]], NW=1, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'split_req_line': dict(scripts=[[r(out='frag')]], NW=1, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'split_chunk_size': dict(scripts=[[r(out='cfrag')]], NW=1, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'split_chunk_crlf': dict(scripts=[[r(out='nocontent', cl=True)]], NW=1, SplitOn=True, SendCap=4, KCap=2, ShutdownOn=False, invs=[]),
    'pipelined_slow_deadline': dict(scripts=[[r(sz=2), r()]], NW=1, SlowOn=True, TimeoutOn=True, SendCap=1, KCap=1, ShutdownOn=False,
                                    invs=['DeadlineScoped', 'NoZombieResources', 'NoFramingLeakAfterError']),
    'pipe_toolarge_ka': dict(scripts=[[r(sz=2), r(out='toolarge')]], NW=1, SendCap=1, KCap=1, ShutdownOn=False,
                             invs=['DeadlineScoped', 'NoZombieResources', 'NoFramingLeakAfterError']),
    'pipelined_bad_keepalive': dict(scripts=[[r(out='bad'), r()]], NW=1, SendCap=4, KCap=2, ShutdownOn=False,
                                    invs=['DeadlineScoped', 'NoZombieResources', 'NoFramingLeakAfterError']),
    'pipelined_reset_abort': dict(scripts=[[r(out='nocontent'), r(cl=True)]], NW=1, QDepth=1,
                                  SendCap=1, KCap=1, SendBlockOn=False, AbortOn=True, ResetOn=True, ShutdownOn=False,
                                  invs=['DeadlineScoped', 'NoZombieResources', 'NoFramingLeakAfterError']),
}
LINK_CAL = {
    'unlimited_conns_core': dict(scripts=[[], []], NW=1, MaxConn=1, SendCap=4, KCap=2, ShutdownOn=False,
                          Mut=mut('nolimit'), invs=[]),
    'conns_kept_core': dict(scripts=[[]], NW=1, SendCap=4, KCap=2, ShutdownOn=True, DeadlineOn=True,
                          Mut=mut('noclear'), invs=[]),
    'busy_disconnect_core': dict(scripts=[[]], NW=1, SendCap=4, KCap=2, ShutdownOn=True, DeadlineOn=True,
                           Mut=mut('discbusy'), invs=[]),
    'unthrottled_receive_core': dict(scripts=[[r(), r()]], NW=1, SendCap=4, KCap=2, ShutdownOn=False,
                             Mut=mut('recvalways'), invs=[]),
    'old_send_ready_core': dict(scripts=[[r(sz=2), r()]], NW=1, SendCap=1, KCap=2, ShutdownOn=False,
                            OldSendReady=True, invs=[]),
    'busy_read_core': dict(scripts=[[r(), r()]], NW=1, SendCap=4, KCap=2, ShutdownOn=False,
                       Mut=mut('busy'), invs=[]),
    'reject_wrong_status': dict(scripts=[[r()]], NW=1, SendCap=4, KCap=2, ShutdownOn=True,
                                Mut=mut('badrej'), invs=[]),
    'reject_drop_reply': dict(scripts=[[r()]], NW=1, SendCap=4, KCap=2, ShutdownOn=True,
                              Mut=mut('drop503'), invs=[]),
    'reset_ev_none_core': dict(scripts=[[r(), r(cl=True)]], NW=1, SendCap=4, KCap=2, AbortOn=True, ResetOn=True,
                               ShutdownOn=False, Mut=mut('noerr'), invs=[]),
}
CFGS.update(CAL)
CFGS.update(REACH)
CFGS.update(LINK)
CFGS.update(LINK_CAL)
CFGS.update({
    'refines_single_request': dict(scripts=[[r()]], NW=1, SendCap=4, KCap=2, ShutdownOn=True,
                                mod='HTTPServerRef', invs=['RefTypeOK', 'RefConnLimit', 'RefHelpers'], props=['RefSpec']),
    'refines_conn_limit': dict(scripts=[[], []], NW=1, MaxConn=1, SendCap=4, KCap=2, ShutdownOn=False,
                                mod='HTTPServerRef', invs=['RefTypeOK', 'RefConnLimit', 'RefHelpers'], props=['RefSpec']),
    'refines_keepalive': dict(scripts=[[r(), r()]], NW=1, SendCap=4, KCap=2, ShutdownOn=False,
                             mod='HTTPServerRef', invs=['RefTypeOK', 'RefConnLimit', 'RefHelpers'], props=['RefSpec']),
    'intent_deadline_pipe': dict(scripts=[[r(sz=2), r()]], NW=1, SlowOn=True, TimeoutOn=True, SendCap=1, KCap=1,
                                 ShutdownOn=False, fix=REQ_FIX,
                                 invs=ALL + ['DeadlineScoped', 'NoZombieResources', 'NoFramingLeakAfterError']),
    'intent_framing_leak': dict(scripts=[[r(sz=2), r(out='toolarge')]], NW=2, MaxConn=1,
                                SendCap=1, KCap=1, AbortOn=True, ResetOn=True, SendBlockOn=False, TimeoutOn=True,
                                fix=REQ_FIX,
                                invs=SAFE + ERRS[:5] + ['DeadlineScoped', 'NoZombieResources', 'NoFramingLeakAfterError']),
    'intent_reject_reset': dict(scripts=[[r(out='nocontent')], [r(out='big')]], NW=1,
                                MaxConn=2, QDepth=1, SendCap=1, KCap=1, SendBlockOn=False, AbortOn=True,
                                ResetOn=True, TimeoutOn=False, fix=REQ_FIX,
                                invs=SAFE + ERRS[:5] + ['DeadlineScoped', 'NoZombieResources', 'NoFramingLeakAfterError']),
    'intent_slow_reaped': dict(scripts=[[r()]], NW=1, SlowOn=True, TimeoutOn=True, ShutdownOn=False,
                               fix=REQ_FIX, live=['SlowClientReaped']),
})


def write(name, c):
    over = dict(c)
    mod = over.pop('mod', 'HTTPServer')
    scripts = over.pop('scripts')
    fix = over.pop('fix', [])
    invs = over.pop('invs', [])
    live = over.pop('live', [])
    props = live + over.pop('props', [])
    d = dict(BASE)
    d.update(over)
    defs = dict(NC=len(scripts), Script=seq(seq(s) if s else '<<>>' for s in scripts),
                Pipe=seq(['TRUE'] * len(scripts)))
    for k, v in d.items():
        defs[k] = b(v) if isinstance(v, bool) else str(v)
    for f in FIXES:
        defs[f] = b(f in fix)
    cfgmeta.emit_mc(D, name, mod, defs, 'LSpec' if live else 'Spec', invs, props, deadlock=None, tlc=True)


cfgmeta.run(D, CFGS, write, kind={'keepalive_race_stop': 'fix_violates', 'throwing_close_stop': 'fix_violates'},
            prop={'idle_blocks_shutdown': 'liveness', 'silent_never_settles': 'liveness'},
            witness={n: c['invs'] for n, c in REACH.items()},
            mut={n: 'OldSendReady' for n, c in CFGS.items() if c.get('OldSendReady')})
