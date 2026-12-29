import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

BASE = dict(N=2, ParamClient=False, DisconnectOn=False, EagerThen=True,
            FixDeadlock=False, MutDestroyLocks=False,
            NoCanceledCheck=False, NoClearOnCancel=False, NoCancelLock=False,
            ClientReleaseOn=False, NoSelfRef=False, DestroyReq=False,
            DestroyThrowOn=False, MutL11=False)
INVARIANTS = ['NoErrors', 'UncanceledRequestsSucceed', 'NoCancelSyncCycle']
MUT = ['MutDestroyLocks', 'NoCanceledCheck', 'NoClearOnCancel', 'NoCancelLock', 'NoSelfRef', 'MutL11',
       'OldThreadMap', 'OldHandler', 'DtorSkipsFree', 'NoChain', 'NoAsyncRef', 'RefAfterPop',
       'EarlyQRelease', 'MutL16', 'MutL12']
META = {}
MODULE = {}
FIXED = dict(FixDeadlock=True)

CONFIGS = {
    'requests_disconnect': dict(N=3, DisconnectOn=True),
    'param_client_disconnect': dict(N=1, ParamClient=True, DisconnectOn=True),
    'param_client_deadlock': dict(N=1, ParamClient=True, DisconnectOn=True, invariants=['NoErrors']),
    'destroy_param_core': dict(N=1, ParamClient=True, DestroyReq=True, DisconnectOn=True),
    'destroy_sync_disconnect': dict(N=1, DestroyReq=True, DisconnectOn=True),
    'destroy_sync_release': dict(N=2, DestroyReq=True, DisconnectOn=True, ClientReleaseOn=True),
    'destroy_sync_n3': dict(N=3, DestroyReq=True, DisconnectOn=True, ClientReleaseOn=True),
    'destroy_locked_disc': dict(N=1, DestroyReq=True, DisconnectOn=True, MutDestroyLocks=True),
    'destroy_locked_stalls': dict(N=1, DestroyReq=True, DisconnectOn=True, MutDestroyLocks=True,
                                  invariants=['NoErrors'], live=True,
                                  props=['RequestEventuallyCompletes', 'DisconnectEventuallyCompletes', 'WorkerReturnsIdle']),
    'client_release': dict(N=3, ClientReleaseOn=True, DisconnectOn=True),
    'param_client_release': dict(N=3, ParamClient=True, DisconnectOn=True, ClientReleaseOn=True, **FIXED),
    'cancel_skips_canceled': dict(N=1, DisconnectOn=True, NoCanceledCheck=True, **FIXED),
    'cancel_keeps_monitor': dict(N=1, DisconnectOn=True, NoClearOnCancel=True, **FIXED),
    'cancel_without_lock': dict(N=1, DisconnectOn=True, NoCancelLock=True, **FIXED),
    'request_no_selfref': dict(N=2, ClientReleaseOn=True, NoSelfRef=True, **FIXED),
    'request_succeeds': dict(N=2, DisconnectOn=True, invariants=['W_RequestSucceeds']),
    'on_cancel_runs': dict(N=2, DisconnectOn=True, invariants=['W_OnCancelRuns']),
    'canceled_while_executing': dict(N=2, DisconnectOn=True, invariants=['W_CanceledWhileExecuting']),
    'queued_request_canceled': dict(N=2, DisconnectOn=True, invariants=['W_QueuedCanceled']),
    'thread_server_joined': dict(N=2, ClientReleaseOn=True, DisconnectOn=True, invariants=['W_ThreadServerJoined']),
    'param_client_outlives': dict(N=1, ParamClient=True, DisconnectOn=True, invariants=['W_ParamClientOutlivesConn'], **FIXED),
    'disconnect_in_destroy': dict(N=1, DestroyReq=True, DisconnectOn=True, invariants=['W_DisconnectInDestroy']),
    'destroy_throw_caught': dict(N=1, ParamClient=True, DisconnectOn=True, DestroyThrowOn=True,
                                 invariants=['W_DestroyThrowCaught'], **FIXED),
    'destroy_throw_terminates': dict(N=1, ParamClient=True, DisconnectOn=True, DestroyThrowOn=True, MutL11=True,
                                     invariants=['NoTerminate'], **FIXED),
    'throw_param_client': dict(N=1, ParamClient=True, DisconnectOn=True, DestroyThrowOn=True,
                               invariants=INVARIANTS + ['NoTerminate'], **FIXED),
    'throw_client_release': dict(N=2, ParamClient=True, DisconnectOn=True, ClientReleaseOn=True, DestroyThrowOn=True,
                                 invariants=INVARIANTS + ['NoTerminate'], **FIXED),
    'destroy_sync_param': dict(N=3, ParamClient=True, DestroyReq=True, DisconnectOn=True,
                               ClientReleaseOn=True, **FIXED),
    'throw_param_n3': dict(N=3, ParamClient=True, DisconnectOn=True, ClientReleaseOn=True,
                           DestroyThrowOn=True, invariants=INVARIANTS + ['NoTerminate'], **FIXED),
    'param_client_live': dict(N=1, ParamClient=True, DisconnectOn=True, live=True,
                              props=['RequestEventuallyCompletes', 'DisconnectEventuallyCompletes', 'WorkerReturnsIdle'],
                              **FIXED),
    'destroy_sync_live': dict(N=2, DestroyReq=True, DisconnectOn=True, ClientReleaseOn=True, live=True,
                              props=['RequestEventuallyCompletes', 'DisconnectEventuallyCompletes', 'WorkerReturnsIdle']),
    'param_client_stalls': dict(N=1, ParamClient=True, DisconnectOn=True, invariants=['NoErrors'], live=True,
                                props=['RequestEventuallyCompletes', 'DisconnectEventuallyCompletes', 'WorkerReturnsIdle']),
}

here = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs')


def write(module, name, consts, invariants, extra=(), spec='Spec'):
    META[name] = consts
    MODULE[name] = module
    cfgmeta.emit_cfg(here, name, spec, [f'{k} = {cfgmeta.tla_val(v)}' for k, v in consts.items()],
                     invariants, deadlock=None, indent='    ', extra_cfg=extra)
    print(f'{module}:{name}')

for name, over in CONFIGS.items():
    c = dict(BASE)
    c.update(over)
    invariants = c.pop('invariants', INVARIANTS)
    live = c.pop('live', False)
    props = c.pop('props', [])
    extra = (['PROPERTIES'] + [f'    {p}' for p in props] + ['CHECK_DEADLOCK FALSE']) if props else ()
    write('MpRequest', name, c, invariants, extra, spec='LiveSpec' if live else 'Spec')

TM_BASE = dict(TOn=True, UOn=True, RemoteOn=True, OldThreadMap=False, OldHandler=False, DtorSkipsFree=False)
TM_INVARIANTS = ['NoErrors', 'XDestroyedAtEnd']
TM_CONFIGS = {
    'thread_map_lifecycle': {},
    'old_thread_map': dict(OldThreadMap=True),
    'old_handler': dict(OldHandler=True),
    'old_threadmap_handler': dict(OldThreadMap=True, OldHandler=True),
    'dtor_skips_free': dict(DtorSkipsFree=True, invariants=['XDestroyedAtEnd']),
    'thread_took_entry': dict(invariants=['W_ThreadTookEntry']),
    'handler_deletes_entry': dict(invariants=['W_HandlerDeletes']),
    'owner_after_remote': dict(invariants=['W_OwnerDeletesAfterRemote']),
    'sync_after_disconnect': dict(invariants=['W_ThreadSyncAfterConnGone']),
    'threadmap_lifecycle_core': dict(invariants=[]),
    'dtor_nofree_core': dict(DtorSkipsFree=True, invariants=[]),
    'old_threadmap_core': dict(OldThreadMap=True, invariants=[]),
    'thread_map_live': dict(live=True, props=['ThreadExitEventuallyFinishes', 'OwnerDestroyEventuallyFinishes',
                                              'ConnDtorEventuallyFinishes', 'XEventuallyFreedWhenDone']),
    'dtor_skips_free_stalls': dict(DtorSkipsFree=True, invariants=[], live=True, props=['XEventuallyFreedWhenDone']),
}
for name, over in TM_CONFIGS.items():
    c = dict(TM_BASE)
    c.update(over)
    invariants = c.pop('invariants', TM_INVARIANTS)
    live = c.pop('live', False)
    props = c.pop('props', [])
    extra = (['PROPERTIES'] + [f'    {p}' for p in props] + ['CHECK_DEADLOCK FALSE']) if props else ()
    write('MpThreadMap', name, c, invariants, extra, spec='LiveSpec' if live else 'Spec')

PEER_CONFIGS = {
    'polite_peer_n3': (dict(N=3, Polite=True), ['NoErrors', 'NoJoinOfBusyWorker']),
    'polite_eager_answer': (dict(N=3, Polite=True, EagerAnswer=True), ['NoErrors']),
    'hostile_post_false': (dict(N=3, Polite=False), ['NoPostedFalse']),
    'hostile_postexit_context': (dict(N=3, Polite=False), ['NoThreadContextAfterExit']),
    'hostile_offloop_destroy': (dict(N=3, Polite=False), ['NoRequestDestroyedOffLoop']),
    'hostile_assert_mfn': (dict(N=3, Polite=False), ['NoAssertMfn']),
    'hostile_busy_join': (dict(N=3, Polite=False), ['NoJoinOfBusyWorker']),
    'callback_runs': (dict(N=3, Polite=True), ['W_Callback']),
    'nested_request': (dict(N=3, Polite=True), ['W_NestedRequest']),
    'thread_runs_callback': (dict(N=3, Polite=True), ['W_ThreadRunsCallback']),
    'worker_joined': (dict(N=3, Polite=True), ['W_WorkerJoined']),
    'exit_after_call': (dict(N=3, Polite=True), ['W_ThreadExitedAfterCall']),
    'hostile_sameserver_n2': (dict(N=2, Polite=False), [], ['NoSameServerLoss']),
    'sameserver_unchained': (dict(N=2, Polite=False, NoChain=True), [], ['NoSameServerLoss']),
    'polite_peer_n4': (dict(N=4, Polite=True), ['NoErrors', 'NoJoinOfBusyWorker']),
    'hostile_sameserver_n4': (dict(N=4, Polite=False), [], ['NoSameServerLoss']),
    'polite_peer_safety_n4': (dict(N=4, Polite=True),
        ['NoErrors', 'NoJoinOfBusyWorker', 'NoDanglingSlot', 'NoStaleRunning',
         'NoActiveAfterWorkerExit', 'NoDoubleRun', 'WStackWellFormed',
         'NoActiveOnDeadServer', 'NoJoinWhileWorkerPosted']),
    'hostile_sameserver_n3': (dict(N=3, Polite=False), [], ['NoSameServerLoss']),
    'sameserver_unchained_n3': (dict(N=3, Polite=False, NoChain=True), [], ['NoSameServerLoss']),
}
for name, (over, invariants, *props) in PEER_CONFIGS.items():
    c = dict(EagerAnswer=False, NoChain=False)
    c.update(over)
    props = props[0] if props else []
    write('MpPeer', name, c, invariants, (['PROPERTIES'] + [f'    {p}' for p in props] if props else [])
          + ['CHECK_DEADLOCK FALSE'])

LOOP_BASE = dict(NoAsyncRef=False, RefAfterPop=False, ImplOwnsClient=True, EarlyQRelease=False,
                 ConstructFailOn=False, SyncThrowOn=False, MutL16=False, MutL12=False)
LOOP_INVARIANTS = ['NoErrors', 'NoStrandedSync']
LOOP_CONFIGS = {
    'event_loop_lifecycle': {},
    'loop_noclient': dict(ImplOwnsClient=False),
    'async_cleanup_noref': dict(NoAsyncRef=True),
    'ref_after_pop': dict(RefAfterPop=True, ImplOwnsClient=False),
    'early_queue_release': dict(EarlyQRelease=True, invariants=['NoStrandedSync']),
    'dtor_during_teardown': dict(invariants=['W_UserDtorDuringTeardown']),
    'both_threads_syncing': dict(invariants=['W_BothSyncing']),
    'loop_exits_cleanly': dict(invariants=['W_CleanExit']),
    'construct_stale_cleanup': dict(ConstructFailOn=True, MutL16=True, invariants=['NoStaleCleanup']),
    'construct_cleanup_errors': dict(ConstructFailOn=True, MutL16=True, invariants=['NoErrors']),
    'construct_fail_cleanup': dict(ConstructFailOn=True, invariants=LOOP_INVARIANTS + ['NoStaleCleanup']),
    'throw_strands_waiter': dict(SyncThrowOn=True, MutL12=True, invariants=['NoStrandedSync']),
    'throw_construct_failure': dict(SyncThrowOn=True, ConstructFailOn=True, invariants=LOOP_INVARIANTS + ['NoStaleCleanup']),
    'loop_lifecycle_core': dict(invariants=[]),
    'loop_noclient_core': dict(ImplOwnsClient=False, invariants=[]),
    'async_noref_core': dict(NoAsyncRef=True, invariants=[]),
    'loop_safety_full': dict(invariants=LOOP_INVARIANTS + [
        'NoStaleCleanup', 'LoopStopsOnce', 'NoRunningAfterReset',
        'NoDestroyedWithAsync', 'NoRefLossOnStop']),
    'loop_noclient_safety': dict(ImplOwnsClient=False, invariants=LOOP_INVARIANTS + [
        'NoStaleCleanup', 'LoopStopsOnce', 'NoRunningAfterReset',
        'NoDestroyedWithAsync', 'NoRefLossOnStop']),
    'construct_fail_safety': dict(ConstructFailOn=True, SyncThrowOn=True, invariants=LOOP_INVARIANTS + [
        'NoStaleCleanup', 'LoopStopsOnce', 'NoRunningAfterReset',
        'NoDestroyedWithAsync', 'NoRefLossOnStop']),
    'event_loop_live': dict(live=True, props=['SyncCallEventuallyCompletes', 'StoppedLoopEventuallyDestroyed',
                                              'AsyncCleanupEventuallyDrains']),
    'early_q_release_stalls': dict(EarlyQRelease=True, invariants=[], live=True,
                                   props=['SyncCallEventuallyCompletes']),
    'throw_waiter_stalls': dict(SyncThrowOn=True, MutL12=True, invariants=[], live=True,
                                props=['SyncCallEventuallyCompletes']),
}
for name, over in LOOP_CONFIGS.items():
    c = dict(LOOP_BASE)
    c.update(over)
    invariants = c.pop('invariants', LOOP_INVARIANTS)
    live = c.pop('live', False)
    props = c.pop('props', [])
    extra = (['PROPERTIES'] + [f'    {p}' for p in props] + ['CHECK_DEADLOCK FALSE']) if props else ()
    write('MpLoop', name, c, invariants, extra, spec='LiveSpec' if live else 'Spec')

write('MpLoopRef', 'loop_refines_ref', dict(LOOP_BASE), ['RefTypeOK', 'RefNoError', 'RefHelpers'], ['PROPERTIES', '    RefSpec'])
write('MpLoopRef', 'noclient_refines_ref', dict(LOOP_BASE, ImplOwnsClient=False), ['RefTypeOK', 'RefNoError', 'RefHelpers'], ['PROPERTIES', '    RefSpec'])
write('MpThreadMapRef', 'threadmap_refines_ref', dict(TM_BASE), ['RefTypeOK', 'RefNoError', 'RefHelpers'], ['PROPERTIES', '    RefSpec'])
cfgmeta.write(here, module=MODULE, mut={n: [k for k in MUT if c.get(k)] for n, c in META.items() if any(c.get(k) for k in MUT)})
