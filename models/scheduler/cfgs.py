import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SCHED_SAFE = [
    'NoPrematureExecInv',
    'DeadlineOrderInv',
    'NoDroppedOnStopInv',
    'DrainCompleteInv',
    'DestructorSafeInv',
]

RUNNER_SAFE = [
    'RunnerMutualExclusionInv',
    'RunnerFIFOInv',
    'RunnerProgressAfterThrowInv',
    'RunnerNoLostWakeupInv',
    'DrainCompleteInv',
]

def b(v):
    return 'TRUE' if v else 'FALSE'

def sched_cfg(mode, nw=1, max_tasks=2, max_steps=8, fix_prem=False, fix_flush=False, mut='none', invs=SCHED_SAFE, live=False, props=()):
    return dict(
        mod='Scheduler',
        defs=dict(
            Mode='"%s"' % mode,
            NW=nw,
            MaxTasks=max_tasks,
            MaxSteps=max_steps,
            FixPrematureExec=b(fix_prem),
            FixFlushNoResched=b(fix_flush),
            Mut='"%s"' % mut,
        ),
        invs=invs,
        live=live,
        props=list(props),
    )

CFGS = {
    'single_service_thread': sched_cfg('sched_single', nw=1, max_tasks=2, max_steps=9),
    'workers_recheck_deadline': sched_cfg('sched_mt', nw=2, max_tasks=2, max_steps=10, fix_prem=True),
    'repeating_task': sched_cfg('sched_every', nw=1, max_tasks=1, max_steps=10),
    'runner_one_worker': sched_cfg('runner_single', nw=1, max_tasks=2, max_steps=0, invs=RUNNER_SAFE),
    'runner_two_workers': sched_cfg('runner_mt', nw=2, max_tasks=2, max_steps=0, invs=RUNNER_SAFE),
    'runner_reentrant': sched_cfg('runner_reent', nw=1, max_tasks=2, max_steps=0, invs=RUNNER_SAFE),
    'flush_no_reschedule': sched_cfg('runner_flush', nw=1, max_tasks=2, max_steps=0, fix_flush=True,
                                      invs=['RunnerFIFOInv', 'FlushEmptiesRunnerInv', 'NoStaleAfterFlushInv']),
    'task_before_deadline': sched_cfg('sched_mt', nw=2, max_tasks=2, max_steps=10, fix_prem=False,
                                      invs=['NoPrematureExecInv']),
    'stop_and_drained': sched_cfg('sched_stop_both', nw=1, max_tasks=1, max_steps=6,
                                   invs=['DestructorSafeInv']),
    'flush_leaves_stale': sched_cfg('runner_flush', nw=1, max_tasks=2, max_steps=0, fix_flush=False,
                                      invs=['NoStaleAfterFlushInv']),
    'deadline_order_wrong': sched_cfg('sched_single', nw=1, max_tasks=2, max_steps=9, mut='wrong_deadline_order',
                                      invs=[i for i in SCHED_SAFE if i != 'NoPrematureExecInv']),
    'stop_discards_tasks': sched_cfg('sched_single', nw=1, max_tasks=1, max_steps=6, mut='stop_clears_queue'),
    'runner_callbacks_lifo': sched_cfg('runner_single', nw=1, max_tasks=2, max_steps=0, mut='lifo_runner', invs=RUNNER_SAFE),
    'runner_no_guard': sched_cfg('runner_mt', nw=2, max_tasks=2, max_steps=0, mut='no_running_guard', invs=RUNNER_SAFE),
    'throw_keeps_lock': sched_cfg('runner_reent', nw=1, max_tasks=2, max_steps=0, mut='no_raii_unlock', invs=RUNNER_SAFE),
    'runner_no_reschedule': sched_cfg('runner_single', nw=1, max_tasks=2, max_steps=0, mut='no_resched_after_cb', invs=RUNNER_SAFE),
    'flush_skips_last': sched_cfg('runner_flush', nw=1, max_tasks=2, max_steps=0, mut='flush_skips_last',
                                     invs=['FlushEmptiesRunnerInv']),
    'scheduled_task_runs': sched_cfg('sched_single', nw=1, max_tasks=1, max_steps=7, invs=['WNoExec']),
    'task_queue_drains': sched_cfg('sched_single', nw=1, max_tasks=1, max_steps=8, invs=['WNoDrained']),
    'repeat_runs_twice': sched_cfg('sched_every', nw=1, max_tasks=1, max_steps=11, invs=['WNoRepeatTwice']),
    'runner_callbacks_run': sched_cfg('runner_single', nw=1, max_tasks=2, max_steps=0, invs=['WNoRunnerExec']),
    'runner_drains': sched_cfg('runner_single', nw=1, max_tasks=2, max_steps=0, invs=['WNoRunnerDrained']),
    'runner_flushes': sched_cfg('runner_flush', nw=1, max_tasks=2, max_steps=0, invs=['WNoFlush']),
    'reentrant_callback_runs': sched_cfg('runner_reent', nw=1, max_tasks=2, max_steps=0, invs=['WNoReentExec']),
    'single_thread_core': sched_cfg('link_sched', nw=1, max_tasks=2, max_steps=4, invs=[]),
    'repeating_task_core': sched_cfg('link_every', nw=1, max_tasks=1, max_steps=5, invs=[]),
    'runner_drains_core': sched_cfg('link_runner', nw=1, max_tasks=2, max_steps=0, invs=[]),
    'runner_flushes_core': sched_cfg('link_runner_flush', nw=1, max_tasks=2, max_steps=0, invs=[]),
    'runner_callback_throws': sched_cfg('link_runner_throw', nw=1, max_tasks=2, max_steps=0, invs=[]),
    'deadline_order_core': sched_cfg('link_sched', nw=1, max_tasks=2, max_steps=4, mut='wrong_deadline_order', invs=[]),
    'mock_forward_adds': sched_cfg('link_sched', nw=1, max_tasks=1, max_steps=3, mut='mock_forward_add', invs=[]),
    'stop_discards_core': sched_cfg('link_sched', nw=1, max_tasks=1, max_steps=3, mut='stop_clears_queue', invs=[]),
    'repeat_not_rescheduled': sched_cfg('link_every', nw=1, max_tasks=1, max_steps=4, mut='no_repeat_resched', invs=[]),
    'callbacks_lifo_core': sched_cfg('link_runner', nw=1, max_tasks=2, max_steps=0, mut='lifo_runner', invs=[]),
    'keeps_lock_core': sched_cfg('link_runner_throw', nw=1, max_tasks=2, max_steps=0, mut='no_raii_unlock', invs=[]),
    'skips_last_core': sched_cfg('link_runner_flush', nw=1, max_tasks=2, max_steps=0, mut='flush_skips_last', invs=[]),
    'no_reschedule_core': sched_cfg('link_runner_flush', nw=1, max_tasks=2, max_steps=0, mut='flush_no_sched_push', invs=[]),
    'runner_single_live': sched_cfg('runner_single', nw=1, max_tasks=2, max_steps=0, invs=RUNNER_SAFE, live=True,
                                    props=['RunnerEventuallyDrains', 'RunnerGracefulDrain', 'WorkersEventuallyExitOnStop', 'RunnerRecoversAfterThrow']),
    'runner_mt_live': sched_cfg('runner_mt', nw=2, max_tasks=2, max_steps=0, invs=RUNNER_SAFE, live=True,
                                props=['RunnerEventuallyDrains', 'RunnerGracefulDrain', 'WorkersEventuallyExitOnStop', 'RunnerRecoversAfterThrow']),
    'runner_reent_live': sched_cfg('runner_reent', nw=1, max_tasks=2, max_steps=0, invs=RUNNER_SAFE, live=True,
                                   props=['RunnerEventuallyDrains', 'RunnerGracefulDrain', 'WorkersEventuallyExitOnStop', 'RunnerRecoversAfterThrow']),
    'runner_resched_stalls': sched_cfg('runner_single', nw=1, max_tasks=2, max_steps=0, mut='no_resched_after_cb', invs=[], live=True,
                                       props=['RunnerEventuallyDrains', 'RunnerGracefulDrain']),
    'runner_throw_stalls': sched_cfg('runner_reent', nw=1, max_tasks=2, max_steps=0, mut='no_raii_unlock', invs=[], live=True,
                                     props=['RunnerRecoversAfterThrow']),
}

MAX = {
    'runner_one_worker': 'RunnerQueueDepth,RunnerPendingPlusActive,SyncBarrierWaitItems,RunnerPendingWhileActive',
    'runner_two_workers': 'RunnerQueueDepth,RunnerPendingPlusActive,SyncBarrierWaitItems,RunnerPendingWhileActive',
    'runner_reentrant': 'RunnerQueueDepth,RunnerPendingPlusActive,SyncBarrierWaitItems,RunnerPendingWhileActive',
    'flush_no_reschedule': 'RunnerQueueDepth,RunnerPendingPlusActive,SyncBarrierWaitItems,RunnerPendingWhileActive',
}

if sys.argv[1:2] == ['--max']:
    print(MAX[sys.argv[2]])
    sys.exit(0)

cfgmeta.run(D, CFGS, kind={'no_reschedule_core': 'fix_cal'}, fix={'no_reschedule_core': 'FixFlushNoResched'})
