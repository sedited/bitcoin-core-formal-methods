import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'ReqCloseDisconnects',
    'BatchForbiddenRejectsAll',
    'NotifReturnsNoContent',
    'SingleV2ForbiddenReturnsJsonError',
    'SingleV1ForbiddenReturns403Error',
    'WhitelistBatchMalformedNot500',
    'WhitelistBatchNonObjKeepsBatch',
    'IpcForbiddenNotSilentNull',
    'WarmupBlocksV1With500',
    'WarmupBlocksV2With200',
    'PostInterruptRejectsNew',
    'ShutdownWakesAllWaiters',
    'ComponentInvs',
]

def cfg(httpclose=False, whitelist=False, lifecycle=False, longpoll=False, mut='none', fix=None, invs=SAFE, live=False, props=()):
    defs = dict(
        EnableHttpClose='TRUE' if httpclose else 'FALSE',
        EnableWhitelist='TRUE' if whitelist else 'FALSE',
        EnableLifecycle='TRUE' if lifecycle else 'FALSE',
        EnableLongpoll='TRUE' if longpoll else 'FALSE',
        Mut='"%s"' % (fix or mut),
    )
    return dict(defs=defs, invs=invs, fix=fix, live=live, props=list(props))

CFGS = {
    'http_close': cfg(httpclose=True),
    'rpc_whitelist': cfg(whitelist=True),
    'server_lifecycle': cfg(lifecycle=True),
    'longpoll_waiters': cfg(longpoll=True),
    'whitelist_lifecycle': cfg(whitelist=True, lifecycle=True),
    'close_lifecycle': cfg(httpclose=True, lifecycle=True),
    'lifecycle_longpoll': cfg(lifecycle=True, longpoll=True),
    'close_disconnects': cfg(httpclose=True, fix='fix_resp_close_ka', invs=SAFE + ['NoCloseHeaderKeptAlive']),
    'revoke_order_independent': cfg(whitelist=True, fix='fix_wl_intersection_order', invs=SAFE + ['WhitelistRevokeOrderIndependent']),
    'rpc_running_gate': cfg(lifecycle=True, fix='fix_check_rpc_running', invs=SAFE + ['NoRpcExecAfterInterrupt']),
    'interrupt_broadcast': cfg(longpoll=True, fix='fix_broadcast_interrupt', invs=SAFE + ['InterruptWakesAllConcurrentWaiters']),
    'close_kept_alive': cfg(httpclose=True, invs=['NoCloseHeaderKeptAlive']),
    'revoke_order_dependent': cfg(whitelist=True, invs=['WhitelistRevokeOrderIndependent']),
    'exec_after_interrupt': cfg(lifecycle=True, invs=['NoRpcExecAfterInterrupt']),
    'concurrent_wake_lost': cfg(longpoll=True, invs=['InterruptWakesAllConcurrentWaiters']),
    'request_close_kept': cfg(httpclose=True, mut='mut_req_close_kept_alive', invs=SAFE),
    'v2_returns_403': cfg(whitelist=True, mut='mut_wl_v2_returns_403',
                          invs=[i for i in SAFE if i != 'NotifReturnsNoContent']),
    'v1_drops_body': cfg(whitelist=True, lifecycle=True, mut='mut_wl_v1_drops_body', invs=SAFE),
    'batch_missing_500': cfg(whitelist=True, mut='mut_wl_batch_missing_500', invs=SAFE),
    'batch_nonobject_400': cfg(whitelist=True, mut='mut_wl_batch_non_obj_400', invs=SAFE),
    'batch_partial_exec': cfg(whitelist=True, mut='mut_wl_batch_partial_exec', invs=SAFE),
    'ipc_drops_forbidden': cfg(whitelist=True, mut='mut_ipc_drops_forbidden', invs=SAFE),
    'warmup_allows_v1': cfg(lifecycle=True, mut='mut_warmup_allows_v1', invs=SAFE),
    'accepts_after_interrupt': cfg(lifecycle=True, mut='mut_post_int_accepts', invs=SAFE),
    'shutdown_misses_waiter': cfg(longpoll=True, mut='mut_shutdown_misses_waiter', invs=SAFE),
    'close_header_kept': cfg(httpclose=True, invs=['WReachedCloseKeptAlive']),
    'dup_header_keepalive': cfg(httpclose=True, invs=['WReachedDupConnKa']),
    'forbidden_batch_refused': cfg(whitelist=True, invs=['WReachedBatchRefused']),
    'batch_method_denied': cfg(whitelist=True, invs=['WReachedBatchDenied']),
    'revoke_bypassed': cfg(whitelist=True, invs=['WReachedRevokeBypass']),
    'ipc_forbidden_error': cfg(whitelist=True, invs=['WReachedIpcForbiddenErr']),
    'v1_forbidden_403': cfg(whitelist=True, lifecycle=True, invs=['WReachedV1Forbidden403']),
    'runs_after_stop': cfg(lifecycle=True, invs=['WReachedDrainExecAfterStop']),
    'longpoll_interrupt_lost': cfg(longpoll=True, invs=['WReachedLostInterrupt']),
    'http_close_core': cfg(httpclose=True, invs=[]),
    'rpc_whitelist_core': cfg(whitelist=True, invs=[]),
    'server_lifecycle_core': cfg(lifecycle=True, invs=[]),
    'longpoll_waiters_core': cfg(longpoll=True, invs=[]),
    'whitelist_lifecycle_core': cfg(whitelist=True, lifecycle=True, invs=[]),
    'close_lifecycle_core': cfg(httpclose=True, lifecycle=True, invs=[]),
    'lifecycle_longpoll_core': cfg(lifecycle=True, longpoll=True, invs=[]),
    'close_disconnects_core': cfg(httpclose=True, mut='fix_resp_close_ka', invs=[]),
    'revoke_order_core': cfg(whitelist=True, mut='fix_wl_intersection_order', invs=[]),
    'rpc_running_core': cfg(lifecycle=True, mut='fix_check_rpc_running', invs=[]),
    'interrupt_broadcast_core': cfg(longpoll=True, mut='fix_broadcast_interrupt', invs=[]),
    'request_close_core': cfg(httpclose=True, mut='mut_req_close_kept_alive', invs=[]),
    'v2_403_core': cfg(whitelist=True, mut='mut_wl_v2_returns_403', invs=[]),
    'v1_body_core': cfg(whitelist=True, lifecycle=True, mut='mut_wl_v1_drops_body', invs=[]),
    'batch_500_core': cfg(whitelist=True, mut='mut_wl_batch_missing_500', invs=[]),
    'batch_400_core': cfg(whitelist=True, mut='mut_wl_batch_non_obj_400', invs=[]),
    'batch_partial_core': cfg(whitelist=True, mut='mut_wl_batch_partial_exec', invs=[]),
    'ipc_forbidden_core': cfg(whitelist=True, mut='mut_ipc_drops_forbidden', invs=[]),
    'warmup_v1_core': cfg(lifecycle=True, mut='mut_warmup_allows_v1', invs=[]),
    'post_interrupt_core': cfg(lifecycle=True, mut='mut_post_int_accepts', invs=[]),
    'shutdown_waiter_core': cfg(longpoll=True, mut='mut_shutdown_misses_waiter', invs=[]),
    'slice_queue_core': cfg(httpclose=True, lifecycle=True, mut='mut_slice_ignores_queue', invs=[]),
    'server_lifecycle_live': cfg(lifecycle=True, invs=SAFE, live=True,
                                 props=['InterruptEventuallyStopsSubsystems', 'QueuedReqEventuallyDrainsOnInterrupt']),
    'rpc_running_gate_live': cfg(lifecycle=True, fix='fix_check_rpc_running', invs=SAFE + ['NoRpcExecAfterInterrupt'],
                                 live=True, props=['InterruptEventuallyStopsSubsystems', 'QueuedReqEventuallyDrainsOnInterrupt']),
    'stop_rpc_waits_for_queue': cfg(lifecycle=True, mut='mut_stop_rpc_waits_for_queue', invs=SAFE, live=True,
                                    props=['InterruptEventuallyStopsSubsystems', 'QueuedReqEventuallyDrainsOnInterrupt']),
    'http_stop_skips_drain': cfg(lifecycle=True, mut='mut_http_stop_skips_drain', invs=SAFE, live=True,
                                 props=['QueuedReqEventuallyDrainsOnInterrupt']),
}

FIX = {n: c['fix'] for n, c in CFGS.items() if c['fix']}
cfgmeta.run(D, CFGS, mod='HttpIpc', kind={'interrupt_broadcast_core': 'fix_cal', 'rpc_running_core': 'fix_cal',
                       'close_disconnects_core': 'fix_cal', 'revoke_order_core': 'fix_cal'},
              fix=FIX, mut=dict.fromkeys(FIX, ''))
