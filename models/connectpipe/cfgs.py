import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')
BASE = dict(FW=2, CW=2, BatchMax=2, InjectOn=False, ExcOn=False, ExcInCheckOn=False, ExcInFlushOn=False,
            DisconnectOn=False, FlushOn=False,
            UncacheOn=False, SpuriousOn=False, MutNoStopOnReset=False, MutEarlyTodo=False, MutNoSwap=False,
            MutPeekInserts=False, MutTxsdataFirst=False, MutEarlyReturn=False,
            MaxInject=1, MutStaleLeak=False, MutNoFilter=False, MutNoReadyWait=False,
            MutNoNotifyMaster=False, MutBlockFreedEarly=False, MutDiscSkipOutputs=False,
            MutNoAtomicClaim=False, MutNoInputCheck=False, MutOutpointFilter=False)
INV = ['TypeOK', 'NoErrors', 'IdleMatchesSpec', 'IdleQuiet', 'ChecksLive', 'InputsLive', 'ControlBeforeTxsdata', 'ComponentInvs']


def cfg(sc, inv=None, live=False, props=(), **kw):
    c = dict(BASE, **kw)
    c['Scenario'] = sc
    if inv:
        c['_inv'] = inv
    if live:
        c['_live'] = True
    if props:
        c['_props'] = list(props)
    return c


ROUNDS = {
    'r1': {
        'basic_f2c0': cfg('basic', CW=0),
        'basic_f0c2': cfg('basic', FW=0),
        'basic_f2c2': cfg('basic'),
        'basic_injected': cfg('basic', InjectOn=True),
        'basic_injected_exception': cfg('basic', InjectOn=True, ExcOn=True),
        'basic_batch1_spurious': cfg('basic', InjectOn=True, BatchMax=1, SpuriousOn=True),
        'invalid_block': cfg('bad'),
        'invalid_block_exception': cfg('bad', ExcOn=True),
        'reorg_f2c2': cfg('reorg', DisconnectOn=True, FlushOn=True, UncacheOn=True),
        'reorg_injected_f2c2': cfg('reorg', DisconnectOn=True, InjectOn=True),
        'reset_without_stop': cfg('bad', CW=0, MutNoStopOnReset=True),
        'early_todo': cfg('basic', FW=0, InjectOn=True, MutEarlyTodo=True,
                          inv=[i for i in INV if i not in ('ChecksLive', 'IdleMatchesSpec', 'IdleQuiet')]),
        'no_swap': cfg('basic', FW=0, InjectOn=True, MutNoSwap=True),
        'peek_inserts': cfg('bad', FW=0, CW=0, MutPeekInserts=True),
        'txsdata_first': cfg('basic', FW=0, ExcOn=True, MutTxsdataFirst=True),
    },
    'r2': {
        'script_exception': cfg('basic', FW=0, InjectOn=True, ExcInCheckOn=True),
        'flush_exception': cfg('basic', ExcInFlushOn=True),
        'flush_exception_disc': cfg('reorg', FW=0, CW=0, DisconnectOn=True, FlushOn=True, ExcInFlushOn=True),
        'early_return_txsdata': cfg('basic', FW=0, InjectOn=True, MutEarlyReturn=True, MutTxsdataFirst=True,
                            inv=['TypeOK', 'NoErrors', 'IdleMatchesSpec', 'IdleQuiet', 'ChecksLive', 'InputsLive']),
        'early_return_alone': cfg('basic', FW=0, InjectOn=True, MutEarlyReturn=True),
        'early_return_errors': cfg('basic', FW=0, InjectOn=True, MutEarlyReturn=True, MutTxsdataFirst=True,
                                 inv=['NoErrors']),
    },
    'r3': {
        'reorg_inj2_f0c2': cfg('reorg', FW=0, InjectOn=True, MaxInject=2),
        'reorg_inj2_spurious': cfg('reorg', FW=0, InjectOn=True, MaxInject=2, BatchMax=1, SpuriousOn=True),
        'reorg_inj2_f2c2': cfg('reorg', InjectOn=True, MaxInject=2),
        'basic_two_injected': cfg('basic', InjectOn=True, MaxInject=2),
        'reorg_inj2_exception': cfg('reorg', FW=0, InjectOn=True, MaxInject=2, ExcOn=True),
        'stale_leak': cfg('reorg', FW=0, InjectOn=True, MaxInject=2, MutStaleLeak=True),
        'stale_across_blocks': cfg('reorg', FW=0, InjectOn=True, MaxInject=2, inv=['R_StaleLocalAcrossBlocks']),
        'stale_into_valid': cfg('reorg', FW=0, InjectOn=True, MaxInject=2, inv=['R_StaleIntoValidBlock']),
        'stale_skips_batch': cfg('reorg', FW=0, InjectOn=True, MaxInject=2, inv=['R_StaleSkipBatch']),
        'stale_next_block': cfg('reorg', FW=0, InjectOn=True, MaxInject=2, inv=['R_StaleNextBlockSkip']),
        'reorg_inj_sequential': cfg('reorg', FW=0, CW=0, InjectOn=True, DisconnectOn=True, FlushOn=True, UncacheOn=True),
    },
    'r4': {
        'reorg_f2c0': cfg('reorg', CW=0, DisconnectOn=True, FlushOn=True, UncacheOn=True),
        'reorg_f0c2': cfg('reorg', FW=0, DisconnectOn=True, FlushOn=True, UncacheOn=True),
        'reorg_injected_f2c0': cfg('reorg', CW=0, DisconnectOn=True, InjectOn=True),
        'reorg_injected_f0c2': cfg('reorg', FW=0, DisconnectOn=True, InjectOn=True),
        'reorg_inj2_f2c0': cfg('reorg', CW=0, InjectOn=True, MaxInject=2),
    },
    'r5': {
        'no_input_filter': cfg('basic', CW=0, MutNoFilter=True),
        'no_ready_wait': cfg('basic', CW=0, MutNoReadyWait=True),
        'master_not_notified': cfg('basic', FW=0, MutNoNotifyMaster=True),
        'block_freed_early': cfg('bad', CW=0, MutBlockFreedEarly=True),
        'block_freed_errors': cfg('bad', CW=0, MutBlockFreedEarly=True, inv=['NoErrors']),
        'disconnect_skips_outputs': cfg('reorg', FW=0, CW=0, DisconnectOn=True, MutDiscSkipOutputs=True, inv=['IdleMatchesSpec']),
        'non_atomic_claim': cfg('basic', CW=0, MutNoAtomicClaim=True),
        'no_input_verify': cfg('bad', FW=0, CW=0, MutNoInputCheck=True),
        'stop_waits_claim': cfg('bad', CW=0, inv=['R_StopWaitsForClaim']),
        'abandoned_queue': cfg('bad', CW=0, inv=['R_AbandonedQueue']),
    },
    'r6': {
        'txid_gap_injected': cfg('txidgap', InjectOn=True),
        'txid_gap_spurious': cfg('txidgap', InjectOn=True, BatchMax=1, SpuriousOn=True),
        'txid_gap_uncache': cfg('txidgap', FlushOn=True, UncacheOn=True),
        'txid_gap_fallback': cfg('txidgap', inv=['R_TxidGapFallback']),
        'txid_gap_outpoint': cfg('txidgap', MutOutpointFilter=True, inv=['R_TxidGapFallback']),
    },
    'reach': {
        'chain_of_two': cfg('basic', inv=['R_ChainOfTwo']),
        'reorged': cfg('reorg', DisconnectOn=True, inv=['R_Reorged']),
        'prefetch_used': cfg('basic', inv=['R_PrefetchUsedOnValid']),
        'prefetch_degraded': cfg('basic', InjectOn=True, inv=['R_PrefetchDegradedOnValid']),
        'bip30_consumed_queue': cfg('bad', inv=['R_Bip30ConsumedQueue']),
        'fetch_raced_main': cfg('basic', inv=['R_FetchRacedMain']),
        'worker_caught_failure': cfg('basic', FW=0, InjectOn=True, inv=['R_WorkerCaughtFailure']),
        'stale_across_batch1': cfg('basic', FW=0, InjectOn=True, BatchMax=1, inv=['R_StaleLocalAcrossBlocks']),
        'skipped_work': cfg('basic', FW=0, InjectOn=True, inv=['R_SkippedWork']),
        'exception_unwound': cfg('basic', FW=0, ExcOn=True, inv=['R_ExcUnwoundWithChecks']),
        'exception_to_idle': cfg('basic', ExcOn=True, inv=['R_ExcBackToIdle']),
        'disconnected_after_flush': cfg('reorg', DisconnectOn=True, FlushOn=True, inv=['R_DisconnectedAfterFlush']),
        'master_waited': cfg('basic', FW=0, inv=['R_MasterWaited']),
    },
    'link': {
        'basic_sequential': cfg('basic', FW=0, CW=0),
        'basic_flush_f2c1': cfg('basic', FW=2, CW=1, FlushOn=True),
        'basic_exception_f1c1': cfg('basic', FW=1, CW=1, ExcOn=True),
        'basic_injected_f1c1': cfg('basic', FW=1, CW=1, InjectOn=True, FlushOn=True),
        'invalid_block_sequential': cfg('bad', FW=0, CW=0),
        'invalid_block_f1c2': cfg('bad', FW=1, CW=2),
        'reorg_sequential': cfg('reorg', FW=0, CW=0, DisconnectOn=True, FlushOn=True, UncacheOn=True),
        'txid_gap_disconnect': cfg('txidgap', FW=1, CW=1, DisconnectOn=True),
    },
    'linkcal': {
        'peek_inserts_core': cfg('bad', FW=0, CW=0, MutPeekInserts=True, inv=['TypeOK']),
        'disc_skips_outputs_core': cfg('reorg', FW=0, CW=0, DisconnectOn=True, MutDiscSkipOutputs=True, inv=['TypeOK']),
    },
    'live': {
        'basic_f1c2_live': cfg('basic', FW=1, CW=2, live=True,
                               props=['ConnectEventuallyReturnsIdle', 'CheckQueueEventuallyDrains', 'FetchTasksEventuallyStop']),
        'basic_exc_f1c1_live': cfg('basic', FW=1, CW=1, InjectOn=True, ExcOn=True, live=True,
                                   props=['ConnectEventuallyReturnsIdle', 'CheckQueueEventuallyDrains', 'FetchTasksEventuallyStop']),
        'reorg_f1c1_live': cfg('reorg', FW=1, CW=1, DisconnectOn=True, FlushOn=True, live=True,
                               props=['ConnectEventuallyReturnsIdle', 'CheckQueueEventuallyDrains', 'FetchTasksEventuallyStop']),
        'master_not_notified_live': cfg('basic', FW=0, CW=2, MutNoNotifyMaster=True, live=True,
                                        props=['ConnectEventuallyReturnsIdle']),
        'script_exception_live': cfg('basic', FW=0, CW=2, InjectOn=True, ExcInCheckOn=True, live=True,
                                     props=['ConnectEventuallyReturnsIdle', 'CheckQueueEventuallyDrains']),
    },
}


def val(v):
    if isinstance(v, bool):
        return 'TRUE' if v else 'FALSE'
    if isinstance(v, str):
        return '"%s"' % v
    return str(v)


def write(name, c):
    cfgmeta.emit_cfg(
        D, name, 'LiveSpec' if c.get('_live') else 'Spec',
        ['%s = %s' % (k, val(c[k])) for k in sorted(c) if not k.startswith('_')],
        [i for i in c.get('_inv', INV) if i != 'TypeOK'], c.get('_props', ()),
        deadlock=False if c.get('_live') else None,
    )


if __name__ == '__main__':
    rounds = sys.argv[1:] or list(ROUNDS)
    for r in rounds:
        for name, c in ROUNDS[r].items():
            write(name, c)
            print(name)
    cfgmeta.write(D, kind={'early_return_alone': 'equivalent', 'txid_gap_outpoint': 'unreachable',
                           'script_exception': 'design', 'flush_exception': 'design', 'flush_exception_disc': 'design', 'basic_sequential': 'link_cal',
                           'prefetch_degraded': 'unreachable', 'stale_across_batch1': 'unreachable'},
                  prop={'script_exception': 'deadlock_freedom'},
                  witness={n: [i for i in c.get('_inv', []) if i not in INV] for r in ROUNDS.values() for n, c in r.items()})
