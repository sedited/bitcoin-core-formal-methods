import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'NoOriginLeak',
    'NoDuplicateSendToSamePeer',
    'SendAttemptCapRespected',
    'QueueCapRespected',
    'ConfirmedStopsBroadcast',
    'RetryOnlyWhenNotPending',
    'InitialSendsPreserved',
    'ShortLivedConnectionCleanup',
    'StaleCriteriaExact',
    'RemoveReturnExact',
    'PriorityOrderRespected',
]

def cfg(num_txs=1, max_txs=1, max_attempts=4, init_conns=3, init_stale=5,
        stale_dur=1, max_conn_life=3, max_nodes=2, max_t=7, mut='none', invs=SAFE, link=False, live=False, props=()):
    defs = dict(
        NumTxs=num_txs,
        MaxTxs=max_txs,
        MaxAttempts=max_attempts,
        InitConns=init_conns,
        InitStale=init_stale,
        StaleDur=stale_dur,
        MaxConnLife=max_conn_life,
        MaxNodes=max_nodes,
        MaxT=max_t,
        Mut='"%s"' % mut,
    )
    if link:
        return dict(defs=defs, invs=invs, mod='PrivateBroadcastLink', spec='LinkSpec', props=[])
    return dict(defs=defs, invs=invs, mod='PrivateBroadcast', spec='LiveSpec' if live else 'Spec', props=list(props))

CFGS = {
    'stale_tx_rebroadcast': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=2, max_t=7),
    'send_retry': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=4, max_t=2),
    'queue_cap': cfg(num_txs=2, max_txs=1, max_attempts=3, max_nodes=3, max_t=2),
    'two_txs_inflight': cfg(num_txs=2, max_txs=2, max_attempts=3, max_nodes=3, max_t=3),
    'stale_inclusive_bound': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=1, max_t=6, mut='stale_le'),
    'resolved_drops_pending': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=1, max_t=2, mut='resolved_stops_pending'),
    'retry_after_resolved': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=3, max_t=2, mut='retry_ignores_resolved'),
    'retry_while_pending': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=1, max_t=2, mut='retry_ignores_pending'),
    'add_beyond_cap': cfg(num_txs=2, max_txs=1, max_attempts=3, max_nodes=1, max_t=2, mut='add_ignores_cap'),
    'confirmed_still_stale': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=1, max_t=4, mut='stale_ignores_confirmed'),
    'remove_returns_all': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=1, max_t=2, mut='remove_all_planned'),
    'tx_origin_leak': cfg(num_txs=1, max_txs=1, max_attempts=3, max_nodes=1, max_t=2, mut='origin_leak'),
    'duplicate_peer_send': cfg(num_txs=1, max_txs=1, max_attempts=3, max_nodes=2, max_t=2, mut='dup_node_send'),
    'shortlived_conn_kept': cfg(num_txs=1, max_txs=1, max_attempts=3, max_nodes=1, max_t=5, mut='ignore_conn_lifetime'),
    'order_ignores_priority': cfg(num_txs=2, max_txs=2, max_attempts=3, max_nodes=2, max_t=2, mut='ignore_priority'),
    'confirmed_becomes_stale': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=1, max_t=4, invs=['WNoStaleConfirmed']),
    'exhausted_attempts_reset': cfg(num_txs=1, max_txs=1, max_attempts=3, max_nodes=3, max_t=2, invs=['WNoExhaustedReset']),
    'resolved_with_pending': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=1, max_t=2, invs=['WNoResolvedWithPending']),
    'connection_cleanup': cfg(num_txs=1, max_txs=1, max_attempts=3, max_nodes=3, max_t=2, invs=['WNoCleanup']),
    'stale_rebroadcast_core': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=1, max_t=7, invs=[], link=True),
    'send_retry_core': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=4, max_t=2, invs=[], link=True),
    'queue_cap_core': cfg(num_txs=2, max_txs=1, max_attempts=3, max_nodes=3, max_t=2, invs=[], link=True),
    'txs_inflight_core': cfg(num_txs=2, max_txs=2, max_attempts=3, max_nodes=2, max_t=2, invs=[], link=True),
    'stale_inclusive_core': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=1, max_t=6, mut='stale_le', invs=[], link=True),
    'resolved_drops_core': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=1, max_t=2, mut='resolved_stops_pending', invs=[], link=True),
    'retry_resolved_core': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=3, max_t=2, mut='retry_ignores_resolved', invs=[], link=True),
    'retry_pending_core': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=1, max_t=2, mut='retry_ignores_pending', invs=[], link=True),
    'beyond_cap_core': cfg(num_txs=2, max_txs=1, max_attempts=3, max_nodes=1, max_t=2, mut='add_ignores_cap', invs=[], link=True),
    'confirmed_stale_core': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=1, max_t=4, mut='stale_ignores_confirmed', invs=[], link=True),
    'remove_all_core': cfg(num_txs=1, max_txs=1, max_attempts=4, max_nodes=1, max_t=2, mut='remove_all_planned', invs=[], link=True),
    'broadcast_retry_live': cfg(num_txs=1, max_txs=1, init_conns=2, max_attempts=3, max_nodes=4, max_t=2, invs=SAFE, live=True,
                                props=['InitialSendsEventuallyDispatched', 'UnresolvedTxReachesMaxAttempts', 'ResolvedTxEventuallyCleanable']),
    'resolved_sends_stalls': cfg(num_txs=1, max_txs=1, init_conns=2, max_attempts=3, max_nodes=3, max_t=2, mut='resolved_stops_pending',
                                 invs=[], live=True, props=['InitialSendsEventuallyDispatched']),
    'retry_grant_stalls': cfg(num_txs=1, max_txs=1, init_conns=2, max_attempts=3, max_nodes=4, max_t=2, mut='no_retry_grant',
                              invs=SAFE, live=True, props=['UnresolvedTxReachesMaxAttempts']),
    'conn_leak_blocks_cleanup': cfg(num_txs=1, max_txs=1, init_conns=2, max_attempts=3, max_nodes=4, max_t=2, mut='conn_never_disconnects',
                                    invs=SAFE, live=True, props=['ResolvedTxEventuallyCleanable']),
}

cfgmeta.run(D, CFGS, mod='PrivateBroadcast')
