import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')
SAFE = ['LockOrderOK', 'LockOwnershipOK']


def unit_lock_costs():
    return dict(
        CostPing=0,
        CostTx=1,
        CostOrph=1,
        CostHdr=1,
        CostGbt=1,
        WirePing=1,
        WireTx=1,
        WireOrph=1,
        WireHdr=1,
        WireGbt=1,
        MemPing=1,
        MemTxPersist=1,
        MemTxTrans=1,
        MemOrphPersist=1,
        MemOrphTrans=1,
        MemHdrTrans=1,
        MemGbtPersist=1,
        MemGbtTrans=1,
    )


CONN_MASTER = (3, 1, False)
CONN_FIXED = (3, 1, True)
CONN_LINK = (0, 0, False)

VI_SAFE_LOCKS = ['LockOrderOK', 'LockOwnershipOK', 'SyncPrecondOK', 'SerialExecOK', 'NoDeadlockInv']
VI_SAFE_BARRIER = ['LockOrderOK', 'LockOwnershipOK', 'BarrierPrecondOK', 'SerialExecOK', 'NoBarrierDeadlock']

CFGS = {
    'handler_locks': ('Spec', 3, 'none', 'default', ['PingZeroMpCs'], CONN_MASTER, ['HandlerLocksMatch']),
    'thread_lock_order': ('FullSpec', 0, 'none', 'default', ['LockOrderOK', 'LockOwnershipOK']),
    'inverted_order': ('FullSpec', 0, 'order_inv', 'default', ['LockOrderOK']),
    'inverted_owner': ('FullSpec', 0, 'owner_inv', 'default', ['LockOwnershipOK']),
    'mempool_contention': ('Spec', 2, 'none', 'default', ['WNoContention']),
    'full_lock_chain': ('FullSpec', 0, 'none', 'default', ['WNoFullLockChain']),
    'all_locks_released': ('FullSpec', 0, 'none', 'default', ['WNoRelease']),
    'orphan_tx_handled': ('Spec', 1, 'none', 'default', ['WNoOrphan']),
    'headers_handled': ('Spec', 1, 'none', 'default', ['WNoHeaders']),
    'getblocktxn_handled': ('Spec', 1, 'none', 'default', ['WNoGbt']),
    'mempool_rpc_handled': ('Spec', 1, 'none', 'default', ['WNoRpcMp']),
    'net_nodes_handled': ('Spec', 1, 'none', 'default', ['WNoNetNodes']),
    'handler_locks_core': ('Spec', 3, 'none', 'default', []),
    'ping_no_csmain': ('Spec', 2, 'ping_no_csmain', 'default', []),
    'ping_takes_mempool': ('Spec', 2, 'ping_mpcs', 'default', []),
    'tx_no_csmain': ('Spec', 2, 'tx_no_csmain', 'default', []),
    'tx_no_mempool': ('Spec', 2, 'tx_no_mpcs', 'default', []),
    'inverted_order_core': ('Spec', 2, 'order_inv', 'default', []),
    'net_waits_disk': ('ConnSpec', 5, 'none', 'default', ['NetWaitBounded'], CONN_MASTER),
    'net_wait_bounded': ('ConnSpec', 12, 'none', 'default', ['LockOwnershipOK', 'NetWaitBounded'], CONN_FIXED),
    'net_still_waits': ('ConnSpec', 6, 'none', 'default', ['NetNeverWaitsCsMain'], CONN_FIXED),
    'connection_thread_locks': ('ConnSpec', 6, 'none', 'default', [], CONN_LINK),
    'reap_no_csmain': ('ConnSpec', 3, 'reap_no_csmain', 'default', [], CONN_LINK),
    'init_no_csmain': ('ConnSpec', 3, 'init_no_csmain', 'default', [], CONN_LINK),
    'reap_nonblocking': ('ConnSpec', 2, 'reap_no_block', 'default', [], CONN_LINK),
}

VI_CFGS = {
    'validation_queue_locks': (1, 1, 'none', VI_SAFE_LOCKS),
    'validation_queue_barrier': (1, 2, 'none', VI_SAFE_BARRIER),
    'sync_under_csmain': (1, 1, 'sync_under_csmain', ['NoDeadlockInv']),
    'sync_under_cswallet': (1, 1, 'sync_under_cswallet', ['NoDeadlockInv']),
    'scheduler_deadlock': (1, 2, 'bsched_chainstate_deadlock', ['NoDeadlockInv']),
    'tip_under_mempool': (1, 1, 'activetip_under_mempool', ['NoDeadlockInv']),
    'limit_queue_wait': (1, 2, 'none', ['WNoLimitQueueWait']),
    'val_locks_live': (1, 1, 'none', VI_SAFE_LOCKS, True, ['BschedAlwaysFinishes', 'MsghandProgress', 'NetAlwaysReleases']),
    'sync_csmain_stalls': (1, 1, 'sync_under_csmain', [], True, ['BschedAlwaysFinishes']),
    'sync_cswallet_stalls': (1, 1, 'sync_under_cswallet', [], True, ['BschedAlwaysFinishes']),
    'tip_mempool_stalls': (1, 1, 'activetip_under_mempool', [], True, ['MsghandProgress']),
}

MAX = {
    'handler_locks': 'TotalCsUnits,MaxHoldUnits,PeakMemMiB',
}


def emit(name, spec):
    if name in VI_CFGS:
        thresh, max_q, mut, invs = VI_CFGS[name][:4]
        live = VI_CFGS[name][4] if len(VI_CFGS[name]) > 4 else False
        props = VI_CFGS[name][5] if len(VI_CFGS[name]) > 5 else []
        cfgmeta.emit_mc(D, name, 'ValidationLockOrder',
                        dict(LimitThresh=thresh, MaxQueue=max_q, Mut='"%s"' % mut),
                        'LiveSpec' if live else 'Spec', invs, props)
        return
    sp, steps, mut, regime, invs = spec[:5]
    disk, publish, fix = spec[5] if len(spec) > 5 else CONN_MASTER
    props = spec[6] if len(spec) > 6 else []
    defs = dict(MaxSteps=steps, Mut='"%s"' % mut, DiskLen=disk, PublishLen=publish,
                FixDiskOffLock='TRUE' if fix else 'FALSE', **unit_lock_costs())
    cfgmeta.emit_mc(D, name, 'LockContention', defs, sp, invs, props, tlc=True)


ALL_CFGS = dict(CFGS)
ALL_CFGS.update(VI_CFGS)
if __name__ == '__main__':
    cfgmeta.run(D, ALL_CFGS, emit, kind={'net_still_waits': 'fix_violates'})
