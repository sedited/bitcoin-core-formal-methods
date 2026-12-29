import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

VS_SAFE = [
    'RefCountInv',
    'MapListConsistentInv',
    'SharedLifetimeInv',
    'AsyncFIFOInv',
    'SyncBarrierInv',
    'UnregEffectiveInv',
    'ClearEffectiveInv',
    'ImmediateQueueEmptyInv',
    'NoDeliveryAfterUnregInv',
    'NoDuplicateDeliveryInv',
]

REF_INVS = [
    'RefTypeOK',
    'RefSerialExec',
    'RefQueueBound',
    'RefHelpers',
]


def b(v):
    return 'TRUE' if v else 'FALSE'


def vs_cfg(mode, nsubs=2, max_events=2, max_steps=8, fix_skip=False, fix_snap=False, mut='none', invs=VS_SAFE, live=False, props=()):
    return dict(
        kind='mc',
        mod='ValidationSignals',
        defs=dict(
            Mode='"%s"' % mode,
            NSubs=nsubs,
            MaxEvents=max_events,
            MaxSteps=max_steps,
            FixSkipUnreg=b(fix_skip),
            FixSnapIter=b(fix_snap),
            Mut='"%s"' % mut,
        ),
        invs=list(invs),
        live=live,
        props=list(props),
    )


def ref_cfg(mode, nsubs=2, max_events=2, max_steps=8, fix_skip=False, fix_snap=False):
    return dict(
        kind='mc',
        mod='ValidationSignalsRef',
        defs=dict(
            Mode='"%s"' % mode,
            NSubs=nsubs,
            MaxEvents=max_events,
            MaxSteps=max_steps,
            FixSkipUnreg=b(fix_skip),
            FixSnapIter=b(fix_snap),
            Mut='"none"',
        ),
        invs=list(REF_INVS),
        props=['RefSpec'],
    )


CFGS = {
    'async_quiescent': vs_cfg('async_quiescent', nsubs=2, max_events=2, max_steps=8),
    'async_concurrent': vs_cfg('async_fifo', nsubs=2, max_events=2, max_steps=8, fix_skip=True, fix_snap=True),
    'sync_barrier': vs_cfg('sync_barrier', nsubs=1, max_events=3, max_steps=8, fix_skip=True, fix_snap=True),
    'limit_queue_backpressure': vs_cfg('limit_queue', nsubs=1, max_events=3, max_steps=8, fix_skip=True, fix_snap=True),
    'shutdown_flush': vs_cfg('shutdown', nsubs=2, max_events=2, max_steps=8, fix_skip=True, fix_snap=True),
    'unregister_all_held': vs_cfg('unreg_all_live', nsubs=1, max_events=1, max_steps=8,
                                  invs=['RefCountInv', 'MapListConsistentInv', 'SharedLifetimeInv']),
    'immediate_runner': vs_cfg('immediate', nsubs=2, max_events=2, max_steps=7),
    'reentrant_unregister': vs_cfg('unreg_reent', nsubs=1, max_events=2, max_steps=9, fix_skip=True,
                                     invs=['RefCountInv', 'MapListConsistentInv', 'SharedLifetimeInv',
                                           'NoDeliveryAfterUnregInv']),
    'reentrant_reregister': vs_cfg('rereg_reent', nsubs=1, max_events=1, max_steps=9, fix_skip=True, fix_snap=True,
                                     invs=['RefCountInv', 'MapListConsistentInv', 'SharedLifetimeInv',
                                           'NoDeliveryAfterUnregInv', 'NoDuplicateDeliveryInv']),
    'delivery_after_unreg': vs_cfg('unreg_reent', nsubs=1, max_events=2, max_steps=8, fix_skip=False,
                                       invs=['NoDeliveryAfterUnregInv']),
    'dup_delivery_rereg': vs_cfg('rereg_reent', nsubs=1, max_events=1, max_steps=8, fix_skip=False, fix_snap=False,
                                  invs=['NoDuplicateDeliveryInv']),
    'rereg_dup_partial': vs_cfg('rereg_reent', nsubs=1, max_events=1, max_steps=8, fix_skip=True, fix_snap=False,
                                            invs=['NoDuplicateDeliveryInv']),
    'async_rereg_iteration': vs_cfg('async_fifo', nsubs=1, max_events=1, max_steps=8, fix_skip=False, fix_snap=False,
                                        invs=['AsyncFIFOInv']),
    'no_refcount_hold': vs_cfg('unreg_all_live', nsubs=1, max_events=1, max_steps=8, mut='no_refcount_hold',
                               invs=['RefCountInv', 'SharedLifetimeInv']),
    'lifo_callback_queue': vs_cfg('async_quiescent', nsubs=1, max_events=2, max_steps=8, mut='lifo_queue', invs=['AsyncFIFOInv']),
    'sync_without_wait': vs_cfg('sync_barrier', nsubs=1, max_events=2, max_steps=6, mut='sync_no_wait', invs=['SyncBarrierInv']),
    'unregister_noop': vs_cfg('async_quiescent', nsubs=1, max_events=1, max_steps=6, mut='unreg_noop', invs=['UnregEffectiveInv']),
    'clear_all_noop': vs_cfg('shutdown', nsubs=1, max_events=1, max_steps=6, mut='clear_noop', invs=['ClearEffectiveInv']),
    'duplicate_register': vs_cfg('async_quiescent', nsubs=1, max_events=1, max_steps=6, mut='dup_register', invs=['MapListConsistentInv']),
    'async_delivered': vs_cfg('async_quiescent', nsubs=1, max_events=2, max_steps=8, invs=['WNoAsyncDelivered']),
    'sync_barrier_reached': vs_cfg('sync_barrier', nsubs=1, max_events=2, max_steps=7, invs=['WNoSyncBarrier']),
    'limit_queue_barrier': vs_cfg('limit_queue', nsubs=1, max_events=3, max_steps=8, invs=['WNoSyncBarrier']),
    'queued_function_runs': vs_cfg('sync_barrier', nsubs=1, max_events=2, max_steps=6, invs=['WNoCustomFunc']),
    'shutdown_flush_done': vs_cfg('shutdown', nsubs=1, max_events=1, max_steps=6, invs=['WNoFlushDone']),
    'shared_sub_destroyed': vs_cfg('unreg_all_live', nsubs=1, max_events=1, max_steps=8, invs=['WNoSharedDestroyed']),
    'async_signals': vs_cfg('link_async', nsubs=2, max_events=2, max_steps=3, invs=[]),
    'sync_signals': vs_cfg('link_sync', nsubs=2, max_events=2, max_steps=3, invs=[]),
    'immediate_runner_signals': vs_cfg('link_immediate', nsubs=2, max_events=2, max_steps=3, invs=[]),
    'reentrant_reg_unreg': vs_cfg('link_reent', nsubs=2, max_events=1, max_steps=4, invs=[]),
    'lifo_queue_core': vs_cfg('link_async', nsubs=1, max_events=2, max_steps=4, mut='lifo_queue', invs=[]),
    'unregister_noop_core': vs_cfg('link_sync', nsubs=1, max_events=1, max_steps=4, mut='unreg_noop', invs=[]),
    'clear_noop_core': vs_cfg('link_sync', nsubs=1, max_events=1, max_steps=4, mut='clear_noop', invs=[]),
    'duplicate_register_core': vs_cfg('link_sync', nsubs=1, max_events=1, max_steps=4, mut='dup_register', invs=[]),
    'sync_via_queue': vs_cfg('link_sync', nsubs=1, max_events=1, max_steps=3, mut='sync_via_queue', invs=[]),
    'unreg_still_delivered': vs_cfg('link_reent', nsubs=1, max_events=1, max_steps=4, mut='skip_unreg_check', invs=[]),
    'no_refcount_core': vs_cfg('link_reent', nsubs=1, max_events=1, max_steps=4, mut='no_refcount_hold', invs=[]),
    'quiescent_refines_ref': ref_cfg('async_quiescent', nsubs=2, max_events=2, max_steps=8),
    'fifo_refines_ref': ref_cfg('async_fifo', nsubs=2, max_events=2, max_steps=8, fix_skip=True, fix_snap=True),
    'barrier_refines_ref': ref_cfg('sync_barrier', nsubs=1, max_events=3, max_steps=8, fix_skip=True, fix_snap=True),
    'limitqueue_refines_ref': ref_cfg('limit_queue', nsubs=1, max_events=3, max_steps=8, fix_skip=True, fix_snap=True),
    'shutdown_refines_ref': ref_cfg('shutdown', nsubs=2, max_events=2, max_steps=8, fix_skip=True, fix_snap=True),
    'unreg_refines_ref': ref_cfg('unreg_reent', nsubs=1, max_events=2, max_steps=9, fix_skip=True),
    'async_live_drain': vs_cfg('async_live', nsubs=2, max_events=2, max_steps=0, fix_skip=True, fix_snap=True,
                               invs=VS_SAFE, live=True,
                               props=['AsyncQueueEventuallyDrains', 'SyncBarrierEventuallyCompletes', 'ActiveIterEventuallyFinishes']),
    'shutdown_live_flush': vs_cfg('shutdown_live', nsubs=2, max_events=2, max_steps=0, fix_skip=True, fix_snap=True,
                                  invs=VS_SAFE, live=True,
                                  props=['AsyncQueueEventuallyDrains', 'ActiveIterEventuallyFinishes', 'ShutdownFlushEventuallyCompletes']),
    'sync_barrier_stalls': vs_cfg('async_live', nsubs=1, max_events=2, max_steps=0, fix_skip=True, fix_snap=True,
                                  mut='dispatch_stalls_on_barrier', invs=VS_SAFE, live=True,
                                  props=['SyncBarrierEventuallyCompletes', 'AsyncQueueEventuallyDrains']),
    'shutdown_no_flush_stalls': vs_cfg('shutdown_live', nsubs=1, max_events=2, max_steps=0, fix_skip=True, fix_snap=True,
                                       mut='no_flush_on_stop', invs=VS_SAFE, live=True,
                                       props=['ShutdownFlushEventuallyCompletes', 'AsyncQueueEventuallyDrains']),
}

MAX = {
    'sync_barrier': 'ActiveSubscribers,CallbacksPendingDepth,AsyncPendingPlusActive,PendingSubscriberFanout,VsSyncBarrierWaitItems,VsSyncBarrierWaitWhileActive,VsSyncBarrierSubscriberFanout',
    'async_concurrent': 'ActiveSubscribers,CallbacksPendingDepth,AsyncPendingPlusActive,PendingSubscriberFanout,VsSyncBarrierWaitItems,VsSyncBarrierWaitWhileActive,VsSyncBarrierSubscriberFanout',
    'async_quiescent': 'ActiveSubscribers,CallbacksPendingDepth,AsyncPendingPlusActive,PendingSubscriberFanout,VsSyncBarrierWaitItems,VsSyncBarrierWaitWhileActive,VsSyncBarrierSubscriberFanout',
    'shutdown_flush': 'ActiveSubscribers,CallbacksPendingDepth,AsyncPendingPlusActive,PendingSubscriberFanout,VsSyncBarrierWaitItems,VsSyncBarrierWaitWhileActive,VsSyncBarrierSubscriberFanout',
    'limit_queue_backpressure': 'ActiveSubscribers,CallbacksPendingDepth,AsyncPendingPlusActive,PendingSubscriberFanout,VsSyncBarrierWaitItems,VsSyncBarrierWaitWhileActive,VsSyncBarrierSubscriberFanout',
}


def emit(name, c):
    if c['kind'] == 'mc':
        cfgmeta.emit_mc(D, name, c['mod'], c['defs'], 'LiveSpec' if c.get('live') else 'Spec', c['invs'], c['props'])
        return None
    cfgmeta.emit_cfg(D, name, 'Spec', ['%s = %s' % kv for kv in c['defs'].items()], c['invs'], c['props'])
    return '%s:%s' % (c['mod'], name)


if __name__ == '__main__':
    cfgmeta.run(D, CFGS, emit, max_map=MAX, kind={'delivery_after_unreg': 'design', 'rereg_dup_partial': 'fix_violates'})
