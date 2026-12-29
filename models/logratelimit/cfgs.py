import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'PerSiteByteCapRespected',
    'SuppressionMonotonicWithinWindow',
    'SiteIsolation',
    'ResetRestoresBudget',
    'GlobalSuppressionFlagExact',
]


def cfg(num_sites=2, max_bytes=4, msg_sizes='{2, 3, 5}', window_ticks=2,
        max_t=4, max_dropped=6, mut='none', invs=SAFE, live=False, props=()):
    defs = dict(
        NumSites=num_sites,
        MaxBytes=max_bytes,
        MsgSizes=msg_sizes,
        WindowTicks=window_ticks,
        MaxT=max_t,
        MaxDropped=max_dropped,
        Mut='"%s"' % mut,
    )
    return dict(spec='LiveSpec' if live else 'Spec', defs=defs, invs=invs, props=list(props))


CFGS = {
    'two_sites': cfg(num_sites=2, max_bytes=4, msg_sizes='{2, 3, 5}', window_ticks=2, max_t=4, max_dropped=6),
    'three_sites': cfg(num_sites=3, max_bytes=3, msg_sizes='{2, 4}', window_ticks=2, max_t=2, max_dropped=4),
    'two_sites_live': cfg(num_sites=2, max_bytes=4, msg_sizes='{2, 3, 5}', window_ticks=2, max_t=0, max_dropped=6,
                          live=True, props=['SuppressionEventuallyResets', 'DroppedEventuallyCleared']),
    'three_sites_live': cfg(num_sites=3, max_bytes=3, msg_sizes='{2, 4}', window_ticks=2, max_t=0, max_dropped=4,
                            live=True, props=['SuppressionEventuallyResets', 'DroppedEventuallyCleared']),
    'reset_stalled_live': cfg(num_sites=1, max_bytes=3, msg_sizes='{4}', window_ticks=2, max_t=0, max_dropped=4,
                              mut='stall_reset', live=True, props=['SuppressionEventuallyResets', 'DroppedEventuallyCleared']),
    'kept_flag_live': cfg(num_sites=1, max_bytes=3, msg_sizes='{4}', window_ticks=2, max_t=0, max_dropped=4,
                          mut='reset_keeps_flag',
                          invs=['PerSiteByteCapRespected', 'SuppressionMonotonicWithinWindow', 'SiteIsolation'],
                          live=True, props=['SuppressionEventuallyResets']),
    'exactfit_dropped': cfg(num_sites=1, max_bytes=4, msg_sizes='{2, 4}', window_ticks=2, max_t=1, max_dropped=5, mut='consume_ge'),
    'budget_kept': cfg(num_sites=1, max_bytes=4, msg_sizes='{2, 3}', window_ticks=2, max_t=1, max_dropped=5, mut='no_zero_avail'),
    'reported_new': cfg(num_sites=1, max_bytes=3, msg_sizes='{2}', window_ticks=2, max_t=1, max_dropped=5, mut='newly_again'),
    'shared_budget': cfg(num_sites=2, max_bytes=4, msg_sizes='{2, 3}', window_ticks=2, max_t=1, max_dropped=4, mut='global_budget'),
    'kept_suppression': cfg(num_sites=1, max_bytes=3, msg_sizes='{4}', window_ticks=1, max_t=2, max_dropped=4, mut='reset_keeps_flag'),
    'kept_drops': cfg(num_sites=1, max_bytes=3, msg_sizes='{4}', window_ticks=1, max_t=2, max_dropped=4, mut='reset_keeps_dropped'),
    'oversized_logged': cfg(num_sites=1, max_bytes=3, msg_sizes='{2}', window_ticks=2, max_t=1, max_dropped=4, mut='allow_over_cap'),
    'becomes_suppressed': cfg(num_sites=1, max_bytes=4, msg_sizes='{2, 3}', window_ticks=2, max_t=2, max_dropped=5, invs=['WNoSuppression']),
    'stays_suppressed': cfg(num_sites=1, max_bytes=3, msg_sizes='{2}', window_ticks=2, max_t=2, max_dropped=5, invs=['WNoStillSuppressed']),
    'site_isolation': cfg(num_sites=2, max_bytes=3, msg_sizes='{3, 4}', window_ticks=2, max_t=1, max_dropped=4, invs=['WNoSiteIsolation']),
    'logging_resumes': cfg(num_sites=1, max_bytes=3, msg_sizes='{2, 4}', window_ticks=1, max_t=2, max_dropped=4, invs=['WNoResetRecovery']),
    'two_sites_core': cfg(num_sites=2, max_bytes=4, msg_sizes='{2, 3, 5}', window_ticks=2, max_t=3, max_dropped=5, invs=[]),
    'newly_dropped_core': cfg(num_sites=1, max_bytes=4, msg_sizes='{2, 3}', window_ticks=2, max_t=1, max_dropped=5, mut='no_newly_line', invs=[]),
    'unstarred_core': cfg(num_sites=1, max_bytes=4, msg_sizes='{2, 3}', window_ticks=2, max_t=1, max_dropped=5, mut='no_star', invs=[]),
    'exactfit_dropped_core': cfg(num_sites=1, max_bytes=4, msg_sizes='{2, 4}', window_ticks=2, max_t=1, max_dropped=5, mut='consume_ge', invs=[]),
    'budget_kept_core': cfg(num_sites=1, max_bytes=4, msg_sizes='{2, 3}', window_ticks=2, max_t=1, max_dropped=5, mut='no_zero_avail', invs=[]),
    'reported_new_core': cfg(num_sites=1, max_bytes=3, msg_sizes='{2}', window_ticks=2, max_t=1, max_dropped=5, mut='newly_again', invs=[]),
    'shared_budget_core': cfg(num_sites=2, max_bytes=4, msg_sizes='{2, 3}', window_ticks=2, max_t=1, max_dropped=4, mut='global_budget', invs=[]),
    'kept_suppression_core': cfg(num_sites=1, max_bytes=3, msg_sizes='{4}', window_ticks=1, max_t=2, max_dropped=4, mut='reset_keeps_flag', invs=[]),
    'kept_drops_core': cfg(num_sites=1, max_bytes=3, msg_sizes='{4}', window_ticks=1, max_t=2, max_dropped=4, mut='reset_keeps_dropped', invs=[]),
    'oversized_logged_core': cfg(num_sites=1, max_bytes=3, msg_sizes='{2}', window_ticks=2, max_t=1, max_dropped=4, mut='allow_over_cap', invs=[]),
}

LINK = cfgmeta.link_rows(D)


def emit(name, c):
    extra = ()
    if name in LINK:
        acts = ['Tick']
        tla = []
        sizes = [int(x) for x in c['defs']['MsgSizes'].strip('{}').split(',')]
        for st in range(1, c['defs']['NumSites'] + 1):
            for sz in sizes:
                tla.append('Consume_%d_%d == TRUE /\\ Consume(%d, %d)' % (st, sz, st, sz))
                acts.append('Consume_%d_%d' % (st, sz))
        extra = cfgmeta.link_tla(acts, tla)
    cfgmeta.emit_mc(D, name, 'LogRateLimit', c['defs'], 'LinkSpec' if name in LINK else c['spec'], c['invs'], c['props'], extra)


cfgmeta.run(D, CFGS, emit)
