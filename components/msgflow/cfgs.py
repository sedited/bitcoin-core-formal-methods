import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')
SAFE = ['RecvBound', 'SendBound', 'RecvPauseExact', 'SendPauseExact', 'OnePerRound', 'HonestWaitBound', 'GdBound']
ACT = ['OneMsgStep']
LIVE = ['PausedResolves', 'HonestDone']


def b(x):
    return 'TRUE' if x else 'FALSE'


def q(xs):
    return ', '.join('"%s"' % x for x in xs)


def cfg(n=2, adv=(2,), rb=1, sb=1, chunk=2, room=1, ab=3, amsgs=('gnb', 'p', 'L'), script='gp', core=False,
        rbp=1, sbp=1, big=2, wb=2, wn=1, omax=1, to=True, mut='none', inv=SAFE, props=ACT, live=False, tm=False, tt=0, pi=0, hc=0, k=0, spec=None,
        fa=False, qw=0, fn=False, fm=False, fs=False, ts=0, qq=False, hd=0, sw=0, sn=0, er='none', rc=0, ml=0, mod='MsgFlow'):
    t = 'SPECIFICATION %s\nCONSTANTS\n' % (spec or ('LiveSpec' if live else 'Spec'))
    c = [('N', n), ('Adv', '{%s}' % ', '.join(map(str, adv))), ('RB', rb), ('SB', sb), ('Chunk', chunk),
         ('Room', room), ('AB', ab), ('AMsgs', '{%s}' % q(amsgs)), ('HS', '"%s"' % script),
         ('CorePeer', 'TRUE' if core else 'FALSE'), ('RBP', rbp), ('SBP', sbp), ('Big', big), ('WB', wb),
         ('WN', wn), ('OMax', omax), ('TO', 'TRUE' if to else 'FALSE'), ('Mut', '"%s"' % mut),
         ('TM', 'TRUE' if tm else 'FALSE'), ('TT', tt), ('PI', pi), ('HC', hc), ('K', k),
         ('FA', b(fa)), ('QW', qw), ('FN', b(fn)), ('FM', b(fm)), ('FS', b(fs)), ('TS', ts), ('Q', b(qq)), ('HD', hd),
         ('SW', sw), ('SN', sn), ('ER', '"%s"' % er), ('RC', rc), ('ML', ml)]
    t += ''.join('    %s = %s\n' % kv for kv in c)
    t += 'INVARIANTS\n' + ''.join('    %s\n' % i for i in ['TypeOK'] + list(inv))
    if props:
        t += 'PROPERTIES\n' + ''.join('    %s\n' % p for p in props)
    return (mod, t + 'CHECK_DEADLOCK FALSE\n')


def live(**k):
    k.setdefault('props', ACT + LIVE)
    return cfg(live=True, **k)


ORPH = ('gnb', 'p', 'o', 'r')
CFGS = {
    'adversary_getdata_ping': cfg(),
    'adversary_large_buffers': cfg(rb=2, sb=2, ab=4),
    'adversary_kernel_room': cfg(room=2, chunk=3),
    'adversary_large_msgs': cfg(big=3, chunk=3, wn=0),
    'two_adversaries': cfg(n=3, adv=(2, 3), ab=2),
    'adversary_two_honest': cfg(n=3, adv=(3,), ab=3),
    'adversary_orphans': cfg(amsgs=ORPH, script='gpo', omax=2),
    'orphans_and_getdata': cfg(n=2, adv=(1, 2), amsgs=('gbb', 'o', 'r'), script='none', ab=2, omax=1),
    'honest_bulk': cfg(core=True, script='bulk', ab=2),
    'getdata_ping_live': live(ab=2),
    'kernel_room_live': live(ab=2, room=2),
    'orphans_live': live(ab=2, amsgs=ORPH, script='gpo'),
    'two_adversaries_live': live(n=3, adv=(2, 3), ab=1, amsgs=('gnb', 'L')),
    'honest_bulk_live': live(n=1, adv=(), core=True, script='bulk', ab=0),
    'getdata_ignores_pause': cfg(amsgs=('gbb', 'p'), mut='nogdpause', inv=['SendBound'], props=[]),
    'msgs_per_round': cfg(mut='allmsgs', inv=['OnePerRound'], props=[]),
    'msgs_round_wait': cfg(n=3, adv=(2, 3), ab=3, amsgs=('p',), mut='allmsgs', inv=['HonestWaitBound'], props=[]),
    'msgs_round_step': cfg(mut='allmsgs', inv=[], props=['OneMsgStep']),
    'recv_pause_off': cfg(mut='recvoff', inv=['RecvBound'], props=[]),
    'recv_pause_threshold': cfg(mut='recvge', inv=['RecvPauseExact'], props=[]),
    'send_pause_threshold': cfg(mut='sendge', inv=['SendPauseExact'], props=[]),
    'poll_pending_getdata': cfg(amsgs=('gbbb',), wb=1, sb=3, mut='gdpoll', inv=['GdBound'], props=[]),
    'paused_no_timeout': live(ab=2, mut='notimeout', inv=[], props=['PausedResolves']),
    'recv_queue_full': cfg(inv=['WRecvMax'], props=[]),
    'send_buffer_full': cfg(inv=['WSendMax'], props=[]),
    'recv_send_full': cfg(inv=['WBoth'], props=[]),
    'adversary_timed_out': cfg(inv=['WTimeout'], props=[]),
    'honest_peer_waits': cfg(n=3, adv=(2, 3), ab=2, inv=['WWait'], props=[]),
    'orphan_work_queued': cfg(amsgs=ORPH, script='gpo', inv=['WOrphan'], props=[]),
    'getdata_pause_held': cfg(amsgs=('gbb', 'p'), inv=['WGdHeld'], props=[]),
    'honest_mutual_pause': cfg(n=1, adv=(), core=True, script='bulk', ab=0, inv=['WHonestBoth'], props=[]),
}


def lk(**k):
    k.setdefault('ab', 2)
    return cfg(wn=0, to=False, inv=[], props=[], **k)


CFGS.update({
    'getdata_ping_core': lk(),
    'kernel_room_core': lk(room=2, chunk=3, rb=2),
    'send_buffer_two': lk(sb=2, wb=1, amsgs=('gbb',)),
    'mixed_getdata': lk(amsgs=('gnnb', 'gbb')),
    'two_adversaries_core': lk(n=3, adv=(2, 3), ab=1, amsgs=('gnb', 'L')),
    'recv_threshold_core': lk(mut='recvge'),
    'recv_off_core': lk(mut='recvoff'),
    'send_threshold_core': lk(sb=2, wb=1, amsgs=('gbb',), mut='sendge'),
    'getdata_pause_core': lk(amsgs=('gbb', 'p'), mut='nogdpause'),
    'msgs_round_core': lk(mut='allmsgs'),
    'poll_getdata_core': lk(amsgs=('gbbb',), wb=1, sb=3, mut='gdpoll'),
    'pause_timer_reset': lk(n=1, adv=(1,), script='none', ab=3, amsgs=('gb', 'p')),
    'partial_reset_core': lk(n=1, adv=(1,), script='none', ab=3, amsgs=('gb', 'p'), mut='partialreset'),
    'queued_notfound': lk(fn=True),
    'send_msgs_pushes': lk(n=1, adv=(1,), script='none', ab=3, amsgs=('gb', 'p'), sn=2),
    'push_dropped_paused': lk(n=1, adv=(1,), script='none', ab=3, amsgs=('gb', 'p'), sn=2, mut='pushdrop'),
})


def tm(tt=2, **k):
    for a, v in dict(n=1, adv=(1,), script='none', amsgs=('gb', 'q'), ab=2, inv=[], props=[], hc=3 * (tt + 1)).items():
        k.setdefault(a, v)
    return cfg(tm=True, tt=tt, k=tt + 1, **k)


CFGS.update({
    'adversary_holds_pause': tm(ab=3, inv=['BoundedHold']),
    'holds_pause_forever': tm(ab=3, props=['HoldEnds'], spec='TimeSpec'),
    'paused_caught_tt2': tm(inv=['PausedCaught']),
    'paused_caught_tt3': tm(tt=3, ab=3, inv=['PausedCaught']),
    'caught_on_reconnect': tm(ab=2, ml=4, amsgs=('gb', 'p', 'q'), rc=1, inv=['PausedCaught']),
    'partial_send_reset': tm(mut='partialreset', ab=3, amsgs=('gb', 'p', 'q'), inv=['PausedCaught']),
    'pause_never_disconnects': tm(mut='nosendpause', ab=2, ml=5, amsgs=('gb', 'p', 'q'), inv=['PausedCaught']),
    'trickling_peer_caught': tm(ab=2, ml=5, amsgs=('gb', 'p', 'q'), inv=['WTrickleCaught']),
    'reconnect_cycle': tm(ab=2, ml=4, amsgs=('gb', 'p', 'q'), rc=1, inv=['WReconnectCycle']),
    'send_pause_timeout': tm(ab=2, ml=5, amsgs=('gb', 'p'), tt=2, pi=3, wn=0, to=False, qq=True, hc=0),
    'never_disconnects_core': tm(ab=2, ml=5, amsgs=('gb', 'p'), tt=2, pi=3, wn=0, to=False, qq=True, hc=0, mut='nosendpause'),
    'pause_timeout_threshold': tm(ab=2, ml=4, amsgs=('gb', 'p'), tt=2, pi=3, wn=0, to=False, qq=True, hc=0, mut='pausege'),
    'pause_timeout_reconnect': tm(ab=2, ml=4, amsgs=('gb', 'p'), tt=2, pi=3, wn=0, to=False, qq=True, hc=0, rc=1),
    'timed_getdata_tt2': tm(ab=3),
    'timed_getdata_tt3': tm(tt=3, ab=3),
    'timed_send_buffer': tm(sb=2, ab=3, amsgs=('gbb', 'q')),
    'timed_getdata_nopong': tm(ab=3, amsgs=('gb',)),
})
FIX = {'core': {}, 'win': dict(fa=True, qw=1), 'stall': dict(fs=True), 'mut': dict(fm=True),
       'all': dict(fa=True, qw=1, fn=True, fm=True)}
FIXNAMES = {
    'core': ('pause_hold_bound', 'pause_hold_ends', 'detector_states', 'honest_two_getdata', 'honest_four_getdata', 'mutual_pause_quick', 'mutual_pause_states'),
    'win': ('hold_bound_quiet', 'hold_ends_quiet', 'detector_states_quiet', 'two_getdata_quiet', 'four_getdata_quiet', 'mutual_quick_quiet', 'mutual_states_quiet'),
    'stall': ('hold_bound_stall', 'hold_ends_stall', 'detector_states_stall', 'two_getdata_stall', 'four_stall_hd1', 'mutual_quick_stall', 'mutual_states_stall'),
    'mut': ('hold_bound_mutual', 'hold_ends_mutual', 'detector_states_mutual', 'two_getdata_mutual', 'four_getdata_mutual', 'mutual_quick_mutual', 'mutual_states_mutual'),
    'all': ('hold_bound_all', 'hold_ends_all', 'detector_states_all', 'two_getdata_all', 'four_getdata_all', 'mutual_quick_all', 'mutual_states_all'),
}
for f, x in FIX.items():
    fh, ff, fx, s2, s4, mu, mx = FIXNAMES[f]
    CFGS[fh] = tm(ts=1, ab=3, qq=True, inv=['BoundedHold'], **x)
    CFGS[ff] = tm(ts=1, ab=3, qq=True, props=['HoldEnds'], spec='QSpec', **x)
    CFGS[fx] = tm(ts=1, ab=3, qq=True, **x)
    for n, s in ((s2, 's2'), (s4, 's4')):
        CFGS[n] = tm(ts=1, adv=(), script=s, ab=0, amsgs=('gb',), qq=True, hd=1, inv=['HonestKept'], **x)
    CFGS[mu] = tm(tt=5, adv=(), core=True, script='bulk', ab=0, qq=True, hd=1, ts=3, inv=['MutualQuick'],
                  props=['NoNeedless'], **x)
    CFGS[mx] = tm(tt=5, adv=(), core=True, script='bulk', ab=0, qq=True, hd=1, ts=3, **x)
CFGS.update({
    'honest_peer_slow': tm(adv=(), script='s2', ab=0, amsgs=('gb',), qq=True, hd=1, inv=['WSlow']),
    'slow_beyond_timeout': tm(adv=(), script='s4', ab=0, amsgs=('gb',), qq=True, hd=1, inv=['WSlowLong']),
    'four_stall_hd2': tm(adv=(), script='s4', ab=0, amsgs=('gb',), qq=True, hd=2, inv=['HonestKept'], fs=True, ts=1),
    'mutual_short_threshold': tm(adv=(), core=True, script='bulk', ab=0, qq=True, hd=1, ts=1, fm=True, props=['NoNeedless']),
    'notfound_send_bound': cfg(inv=['SendBoundN'], props=[]),
    'notfound_bound_queued': cfg(fn=True, inv=SAFE + ['SendBoundN']),
    'notfound_states': cfg(inv=[], props=[]),
    'notfound_states_queued': cfg(fn=True, inv=[], props=[]),
})
ADV = {2: (2,), 3: (2, 3)}
for name, n, rb, ab in [('recv_flood_n2rb1ab3', 2, 1, 3), ('recv_flood_n2rb1ab4', 2, 1, 4), ('recv_flood_n2rb2ab3', 2, 2, 3),
                         ('recv_flood_n2rb2ab4', 2, 2, 4), ('recv_flood_n3rb1ab3', 3, 1, 3), ('recv_flood_n3rb1ab4', 3, 1, 4),
                         ('recv_flood_n3rb2ab3', 3, 2, 3), ('recv_flood_n3rb2ab4', 3, 2, 4)]:
    CFGS[name] = cfg(n=n, adv=ADV[n], rb=rb, ab=ab, amsgs=('L', 'p'), script='pp', inv=[], props=[])
for name, n, sb, ab in [('send_flood_n2sb1ab2', 2, 1, 2), ('send_flood_n2sb1ab3', 2, 1, 3), ('send_flood_n2sb2ab2', 2, 2, 2),
                         ('send_flood_n2sb2ab3', 2, 2, 3), ('send_flood_n3sb1ab2', 3, 1, 2), ('send_flood_n3sb1ab3', 3, 1, 3),
                         ('send_flood_n3sb2ab2', 3, 2, 2), ('send_flood_n3sb2ab3', 3, 2, 3)]:
    CFGS[name] = cfg(n=n, adv=ADV[n], sb=sb, ab=ab, amsgs=('gbb', 'gnb'), inv=[], props=[])
for name, n in [('honest_wait_n2', 2), ('honest_wait_n3', 3), ('honest_wait_n4', 4)]:
    CFGS[name] = cfg(n=n, adv=tuple(range(2, n + 1)), ab=2, amsgs=('p',), script='pp', inv=[], props=[])
PUSH = {'p1': dict(sn=1, sw=1), 'p2': dict(sn=2, sw=1), 'ec': dict(er='core'), 'er': dict(er='read')}
PT = {'XR': dict(n=2, adv=(2,), rb=1, ab=3, amsgs=('L', 'p'), script='pp'), 'XS': dict(n=2, adv=(2,), sb=1, ab=2, amsgs=('gbb', 'gnb')),
      'NC': dict(), 'NF': dict(fn=True)}
for name, pt, v in [('recv_flood_push1', 'XR', 'p1'), ('recv_flood_push2', 'XR', 'p2'), ('recv_flood_coreerr', 'XR', 'ec'), ('recv_flood_readerr', 'XR', 'er'),
                     ('send_flood_push1', 'XS', 'p1'), ('send_flood_push2', 'XS', 'p2'), ('send_flood_coreerr', 'XS', 'ec'),
                     ('send_flood_readerr', 'XS', 'er'), ('adversary_push1', 'NC', 'p1'), ('adversary_push2', 'NC', 'p2'),
                     ('adversary_core_error', 'NC', 'ec'), ('adversary_read_error', 'NC', 'er'), ('queued_notfound_push1', 'NF', 'p1'),
                     ('queued_notfound_push2', 'NF', 'p2'), ('queued_notfound_coreerr', 'NF', 'ec'), ('queued_notfound_readerr', 'NF', 'er')]:
    CFGS[name] = cfg(inv=[], props=[], **PT[pt], **PUSH[v])
PTFIX = {'core': {}, 'fix': dict(fs=True, fn=True)}
CFGS['timed_push_patched'] = tm(ts=1, ab=3, qq=True, **PTFIX['fix'])
for name, f, v in [('timed_push1', 'core', 'p1'), ('timed_push2', 'core', 'p2'), ('timed_core_error', 'core', 'ec'),
                    ('timed_read_error', 'core', 'er'), ('timed_push1_patched', 'fix', 'p1'), ('timed_push2_patched', 'fix', 'p2'),
                    ('timed_coreerr_patched', 'fix', 'ec'), ('timed_readerr_patched', 'fix', 'er')]:
    CFGS[name] = tm(ts=1, ab=3, qq=True, **PTFIX[f], **PUSH[v])
CFGS.update({
    'push_within_slack': cfg(sn=2, sw=1, inv=['RecvBound', 'SendBoundS', 'RecvPauseExact', 'SendPauseExact', 'OnePerRound', 'GdBound']),
    'push_exceeds_bound': cfg(sn=1, sw=1, inv=['SendBound'], props=[]),
    'socket_error_path': cfg(er='core'),
    'error_read_paused': cfg(n=1, adv=(1,), script='none', amsgs=('L', 'p'), ab=6, er='read', inv=['RecvBound'], props=[]),
    'adversary_refines_ref': cfg(ab=2, inv=['RefTypeOK', 'RefPauseExact', 'RefHelpers'], props=['RefSpec'], mod='MsgFlowRef'),
    'timeout_refines_ref': tm(ab=2, ml=4, amsgs=('gb', 'p'), tt=2, pi=3, wn=0, to=False, qq=True, hc=0,
                             inv=['RefTypeOK', 'RefPauseExact', 'RefHelpers'], props=['RefSpec'], mod='MsgFlowRef'),
    'reconnect_refines_ref': tm(ab=2, ml=4, amsgs=('gb', 'p'), tt=2, pi=3, wn=0, to=False, qq=True, hc=0, rc=1,
                               inv=['RefTypeOK', 'RefPauseExact', 'RefHelpers'], props=['RefSpec'], mod='MsgFlowRef'),
    'disc_clears_buffers': cfg(n=3, adv=(2, 3), ab=2, amsgs=ORPH, script='gpo', inv=['DiscClearsBuffers'], props=[]),
    'disc_clears_reconnect': tm(ab=2, ml=4, amsgs=('gb', 'p', 'q'), rc=1, inv=['DiscClearsBuffers'], props=[]),
    'core_pq_bound': cfg(n=2, adv=(2,), core=True, script='bulk', ab=2, inv=['CorePqBound'], props=[]),
    'gd_pause_blocks_poll': cfg(n=3, adv=(2, 3), ab=2, amsgs=('gbb', 'p'), inv=[], props=['GdPauseBlocksPoll']),
    'no_pause_timer_reset': tm(ab=2, ml=5, amsgs=('gb', 'p', 'q'), inv=[], props=['NoPauseTimerReset']),
    'partial_reset_no_timer': tm(ab=2, ml=5, amsgs=('gb', 'p', 'q'), mut='partialreset', inv=[], props=['NoPauseTimerReset']),
    'orphan_while_paused': cfg(n=2, adv=(1, 2), amsgs=('gbb', 'o', 'r'), script='none', ab=2, omax=1, inv=['WOrphanWhilePaused'], props=[]),
    'three_adv_wait_bound': cfg(n=4, adv=(2, 3, 4), ab=2, amsgs=('p',), script='pp', inv=['HonestWaitBound', 'OnePerRound'], props=['GdPauseBlocksPoll']),
    'err_read_send_bound': cfg(n=2, adv=(2,), rb=1, sb=1, ab=4, amsgs=('gbb', 'L', 'p'), er='read', sn=1, sw=1, inv=['SendBoundS', 'DiscClearsBuffers'], props=[]),
})
MAX = {
    'honest_wait_n2': 'MaxHonestAdvWait,MaxSendBytes,MaxRecvBytes,MaxRecvPaused,MaxSendPaused,MaxTotalRecvBytes,MaxTotalSendBytes,MaxTotalInFlight,MaxGdBacklog,MaxOrphanWork,MaxSMPushes,MaxTurnPMStages,MaxTurnGdItems,MaxTurnOutMsgs,MaxTurnGdOrphStack',
    'honest_wait_n3': 'MaxHonestAdvWait,MaxSendBytes,MaxRecvBytes,MaxRecvPaused,MaxSendPaused,MaxTotalRecvBytes,MaxTotalSendBytes,MaxTotalInFlight,MaxGdBacklog,MaxOrphanWork,MaxSMPushes,MaxTurnPMStages,MaxTurnGdItems,MaxTurnOutMsgs,MaxTurnGdOrphStack',
    'honest_wait_n4': 'MaxHonestAdvWait,MaxSendBytes,MaxRecvBytes,MaxRecvPaused,MaxSendPaused,MaxTotalRecvBytes,MaxTotalSendBytes,MaxTotalInFlight,MaxGdBacklog,MaxOrphanWork,MaxSMPushes,MaxTurnPMStages,MaxTurnGdItems,MaxTurnOutMsgs,MaxTurnGdOrphStack',
    'adversary_getdata_ping': 'MaxHonestAdvWait,MaxSendBytes,MaxRecvBytes,MaxRecvPaused,MaxSendPaused,MaxTotalRecvBytes,MaxTotalSendBytes,MaxTotalInFlight,MaxGdBacklog,MaxOrphanWork,MaxSMPushes,MaxTurnPMStages,MaxTurnGdItems,MaxTurnOutMsgs,MaxTurnGdOrphStack',
    'adversary_large_buffers': 'MaxHonestAdvWait,MaxSendBytes,MaxRecvBytes,MaxRecvPaused,MaxSendPaused,MaxTotalRecvBytes,MaxTotalSendBytes,MaxTotalInFlight,MaxGdBacklog,MaxOrphanWork,MaxSMPushes,MaxTurnPMStages,MaxTurnGdItems,MaxTurnOutMsgs,MaxTurnGdOrphStack',
    'adversary_kernel_room': 'MaxHonestAdvWait,MaxSendBytes,MaxRecvBytes,MaxRecvPaused,MaxSendPaused,MaxTotalRecvBytes,MaxTotalSendBytes,MaxTotalInFlight,MaxGdBacklog,MaxOrphanWork,MaxSMPushes,MaxTurnPMStages,MaxTurnGdItems,MaxTurnOutMsgs,MaxTurnGdOrphStack',
    'honest_bulk': 'MaxHonestAdvWait,MaxSendBytes,MaxRecvBytes,MaxRecvPaused,MaxSendPaused,MaxTotalRecvBytes,MaxTotalSendBytes,MaxTotalInFlight,MaxGdBacklog,MaxOrphanWork,MaxSMPushes,MaxTurnPMStages,MaxTurnGdItems,MaxTurnOutMsgs,MaxTurnGdOrphStack',
    'adversary_orphans': 'MaxHonestAdvWait,MaxSendBytes,MaxRecvBytes,MaxRecvPaused,MaxSendPaused,MaxTotalRecvBytes,MaxTotalSendBytes,MaxTotalInFlight,MaxGdBacklog,MaxOrphanWork,MaxSMPushes,MaxTurnPMStages,MaxTurnGdItems,MaxTurnOutMsgs,MaxTurnGdOrphStack',
    'orphans_and_getdata': 'MaxHonestAdvWait,MaxSendBytes,MaxRecvBytes,MaxRecvPaused,MaxSendPaused,MaxTotalRecvBytes,MaxTotalSendBytes,MaxTotalInFlight,MaxGdBacklog,MaxOrphanWork,MaxSMPushes,MaxTurnPMStages,MaxTurnGdItems,MaxTurnOutMsgs,MaxTurnGdOrphStack',
    'two_adversaries': 'MaxHonestAdvWait,MaxSendBytes,MaxRecvBytes,MaxRecvPaused,MaxSendPaused,MaxTotalRecvBytes,MaxTotalSendBytes,MaxTotalInFlight,MaxGdBacklog,MaxOrphanWork,MaxSMPushes,MaxTurnPMStages,MaxTurnGdItems,MaxTurnOutMsgs,MaxTurnGdOrphStack',
    'getdata_ping_core': 'MaxHonestAdvWait,MaxSendBytes,MaxRecvBytes,MaxRecvPaused,MaxSendPaused,MaxTotalRecvBytes,MaxTotalSendBytes,MaxTotalInFlight,MaxGdBacklog,MaxOrphanWork,MaxSMPushes,MaxTurnPMStages,MaxTurnGdItems,MaxTurnOutMsgs,MaxTurnGdOrphStack',
    'mixed_getdata': 'MaxHonestAdvWait,MaxSendBytes,MaxRecvBytes,MaxRecvPaused,MaxSendPaused,MaxTotalRecvBytes,MaxTotalSendBytes,MaxTotalInFlight,MaxGdBacklog,MaxOrphanWork,MaxSMPushes,MaxTurnPMStages,MaxTurnGdItems,MaxTurnOutMsgs,MaxTurnGdOrphStack',
    'two_adversaries_core': 'MaxHonestAdvWait,MaxSendBytes,MaxRecvBytes,MaxRecvPaused,MaxSendPaused,MaxTotalRecvBytes,MaxTotalSendBytes,MaxTotalInFlight,MaxGdBacklog,MaxOrphanWork,MaxSMPushes,MaxTurnPMStages,MaxTurnGdItems,MaxTurnOutMsgs,MaxTurnGdOrphStack',
    'send_msgs_pushes': 'MaxHonestAdvWait,MaxSendBytes,MaxRecvBytes,MaxRecvPaused,MaxSendPaused,MaxTotalRecvBytes,MaxTotalSendBytes,MaxTotalInFlight,MaxGdBacklog,MaxOrphanWork,MaxSMPushes,MaxTurnPMStages,MaxTurnGdItems,MaxTurnOutMsgs,MaxTurnGdOrphStack',
    'send_flood_n2sb1ab2': 'MaxHonestAdvWait,MaxSendBytes,MaxRecvBytes,MaxRecvPaused,MaxSendPaused,MaxTotalRecvBytes,MaxTotalSendBytes,MaxTotalInFlight,MaxGdBacklog,MaxOrphanWork,MaxSMPushes,MaxTurnPMStages,MaxTurnGdItems,MaxTurnOutMsgs,MaxTurnGdOrphStack',
    'send_flood_push1': 'MaxHonestAdvWait,MaxSendBytes,MaxRecvBytes,MaxRecvPaused,MaxSendPaused,MaxTotalRecvBytes,MaxTotalSendBytes,MaxTotalInFlight,MaxGdBacklog,MaxOrphanWork,MaxSMPushes,MaxTurnPMStages,MaxTurnGdItems,MaxTurnOutMsgs,MaxTurnGdOrphStack',
}

if sys.argv[1:2] == ['--max']:
    print(MAX[sys.argv[2]])
    sys.exit(0)
FIXES = {n: ','.join(k for k in ('FA', 'FN', 'FM', 'FS') if '    %s = TRUE\n' % k in t) for n, (_, t) in CFGS.items()}
cfgmeta.run(D, CFGS, kind={'push_exceeds_bound': 'design', 'queued_notfound': 'fix_cal', 'hold_ends_mutual': 'fix_violates',
                           'hold_ends_stall': 'fix_violates', 'hold_bound_mutual': 'fix_violates', 'hold_bound_stall': 'fix_violates',
                           'honest_bulk_live': 'design', 'mutual_short_threshold': 'fix_violates', 'mutual_quick_quiet': 'fix_violates',
                           'four_getdata_all': 'fix_violates', 'four_stall_hd2': 'fix_violates', 'four_getdata_quiet': 'fix_violates'},
            fix=FIXES,
            mut={n: FIXES[n] for n in cfgmeta.link_rows(D) if FIXES.get(n) and '    Mut = "none"\n' in CFGS[n][1]})
