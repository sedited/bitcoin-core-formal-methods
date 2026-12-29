import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')
INV = ['IndexOnDisk', 'DbIndexOnDisk', 'InfoCoversIndex', 'ReindexComplete', 'DurableReindex', 'UsableIndexed',
       'InitNotStuck', 'NoCBIAssert', 'NoReadFail']
MASTER = dict(GateWritesOn=False, FlushBeforeClearOn=False, GenesisDataOn=False, QueueOnFailOn=False, SizeMaxOn=True,
              MutNoQueueOn=False, MutForgetSizeOn=False, MutNoNotifyOn=False, MutABCIgnoresStopOn=False,
              NoFallocOn=False)
FIXES = ('GateWritesOn', 'FlushBeforeClearOn', 'GenesisDataOn', 'QueueOnFailOn')


def s(xs, q=False):
    return '{' + ', '.join(('"%s"' % x) if q else str(x) for x in xs) + '}'


def cfg(layout='LIn', ext='ENone', start='reindex', bad=(), buf=1, cap=3, submit=(), nsub=None, abc=0, crash=0,
        stop=0, restarts=('none',), on=(), off=(), inv=INV, drop=(), faults=(), maxfault=None, old=(), fix=(),
        props=(), spec='Spec'):
    lines = ['SPECIFICATION ' + spec, 'CONSTANTS', '    N = 6', '    Par <- ParT', '    W <- WT',
             '    Bad = ' + s(bad), '    Layout <- ' + layout, '    Ext <- ' + ext, '    Start = "%s"' % start,
             '    Buf = %d' % buf, '    Cap = %d' % cap, '    Submit = ' + s(submit),
             '    MaxSubmit = %d' % (len(submit) if nsub is None else nsub), '    MaxABC = %d' % abc,
             '    MaxCrash = %d' % crash, '    MaxStop = %d' % stop, '    Restarts = ' + s(restarts, True),
             '    Faults = ' + s(faults, True), '    MaxFault = %d' % (len(faults) if maxfault is None else maxfault),
             '    Old = ' + s(old, True), '    Fix = ' + s(fix, True)]
    sw = dict(MASTER, **{w: True for w in on}, **{w: False for w in off})
    lines += ['    %s = %s' % (w, 'TRUE' if v else 'FALSE') for w, v in sw.items()]
    lines += ['INVARIANTS'] + ['    ' + i for i in ('TypeOK',) + tuple(i for i in inv if i not in drop)]
    if props:
        lines += ['PROPERTIES'] + ['    ' + p for p in props]
    lines.append('CHECK_DEADLOCK FALSE')
    c = Cfg('\n'.join(lines) + '\n')
    c.on, c.off, c.fix = on, off, fix
    c.kw = dict(layout=layout, ext=ext, start=start, bad=bad, buf=buf, cap=cap, submit=submit, nsub=nsub, abc=abc,
                crash=crash, stop=stop, restarts=restarts, on=on, off=off, inv=inv, drop=drop, faults=faults,
                maxfault=maxfault, old=old, fix=fix, props=props)
    return c


class Cfg(str):
    pass


RS = dict(stop=1, crash=1, restarts=('none', 'chainstate'))
RS3 = dict(stop=1, crash=1, restarts=('none', 'chainstate', 'reindex'))
M = ['DurableReindex']
CFGS = {
    'in_order': cfg(drop=M, props=('ComponentSteps',)),
    'out_of_order': cfg(layout='LOoo', drop=M),
    'duplicate_junk_records': cfg(layout='LDup', cap=4, drop=M),
    'bad_block': cfg(layout='LBad', bad=(2,), drop=M, props=('ComponentSteps',)),
    'bad_block_descendant': cfg(layout='LBadDesc', bad=(2,), inv=INV + ['FailedClosed'], drop=M),
    'genesis_corrupt_valid': cfg(layout='LGen2', drop=M + ['NoCBIAssert']),
    'three_files': cfg(layout='L3', buf=2, drop=M),
    'ooo_peer_blocks': cfg(layout='LOoo', abc=2, buf=2, drop=M),
    'three_files_peer': cfg(layout='L3', abc=2, buf=2, drop=M),
    'in_order_crash': cfg(on=('FlushBeforeClearOn',), props=('ComponentSteps',), **RS3),
    'ooo_crash': cfg(layout='LOoo', on=('FlushBeforeClearOn',), **RS),
    'duplicate_crash': cfg(layout='LDup', cap=4, on=('FlushBeforeClearOn',), **RS),
    'bad_block_crash': cfg(layout='LBad', bad=(2,), on=('FlushBeforeClearOn',), props=('ComponentSteps',), **RS),
    'three_files_crash': cfg(layout='L3', buf=2, abc=1, on=('FlushBeforeClearOn',), props=('ComponentSteps',), **RS3),
    'last_size_ooo': cfg(layout='LOoo', off=('SizeMaxOn',), inv=['InfoCoversIndex']),
    'last_size_submit': cfg(layout='LOoo', submit=(5,), off=('SizeMaxOn',), on=('GateWritesOn',),
                                inv=['IndexOnDisk']),
    'submit_write_lost': cfg(submit=(5,), inv=['ReindexComplete']),
    'submit_index_missing': cfg(submit=(5,), buf=2, inv=['IndexOnDisk']),
    'submit_read_fails': cfg(submit=(5,), buf=2, inv=['NoReadFail']),
    'submit_old_ooo': cfg(layout='LOoo', submit=(1,), inv=['ReindexComplete', 'IndexOnDisk']),
    'submit_gated_writes': cfg(submit=(5,), buf=2, on=('GateWritesOn',), drop=M),
    'submit_gated_ooo': cfg(layout='LOoo', submit=(1, 5), nsub=2, abc=1, buf=2, on=('GateWritesOn',), drop=M),
    'flag_cleared_early': cfg(inv=['DurableReindex']),
    'crash_after_clear': cfg(crash=1, inv=['ReindexComplete']),
    'flush_before_clear': cfg(on=('FlushBeforeClearOn',), **RS),
    'corrupt_genesis_hangs': cfg(layout='LGen', inv=['InitNotStuck']),
    'corrupt_genesis_asserts': cfg(layout='LGen', inv=['NoCBIAssert']),
    'corrupt_genesis_data': cfg(layout='LGen', on=('GenesisDataOn',), drop=M + ['NoCBIAssert']),
    'load_height1_asserts': cfg(layout='LNone', ext='EFrom1', start='fresh', inv=['NoCBIAssert']),
    'load_from_genesis': cfg(layout='LNone', ext='EFrom0', start='fresh'),
    'failed_parent_unusable': cfg(layout='LQueue', cap=4, inv=['UsableIndexed']),
    'child_requeued': cfg(layout='LQueue', cap=4, on=('QueueOnFailOn',), drop=M),
    'patched_ooo': cfg(layout='LOoo', submit=(1, 5), nsub=2, abc=1, buf=2, on=FIXES, **RS3),
    'patched_duplicates': cfg(layout='LDup', cap=4, submit=(5,), abc=1, buf=2, on=FIXES, **RS),
    'patched_genesis': cfg(layout='LGen', submit=(5,), abc=1, buf=2, on=FIXES, drop=['NoCBIAssert'], **RS),
    'patched_three_files': cfg(layout='L3', submit=(1, 5), nsub=2, abc=1, buf=2, on=FIXES, **RS3),
    'ooo_unqueued': cfg(layout='LOoo', on=('MutNoQueueOn',), inv=['ReindexComplete']),
    'stop_forgets_size': cfg(submit=(5,), stop=1, on=('GateWritesOn', 'MutForgetSizeOn'), inv=['DbIndexOnDisk']),
    'stop_without_notify': cfg(stop=1, on=('MutNoNotifyOn',), inv=['InitNotStuck']),
    'done_in_order': cfg(inv=['WReindexDone']),
    'done_ooo': cfg(layout='LOoo', inv=['WReindexDone']),
    'ooo_child_queued': cfg(layout='LOoo', inv=['WQueueChild']),
    'resume_after_restart': cfg(on=('FlushBeforeClearOn',), inv=['WResume'], **RS),
    'submit_during_scan': cfg(submit=(5,), inv=['WSubmitScan']),
    'partial_read_failure': cfg(submit=(5,), buf=3, cap=4, inv=['WPartial']),
    'three_files_crash2': cfg(layout='L3', buf=2, abc=2, stop=1, crash=2,
                             restarts=('none', 'chainstate', 'reindex'), on=('FlushBeforeClearOn',)),
    'patched_crash2': cfg(layout='LOoo', submit=(1, 5), nsub=2, abc=2, buf=2, stop=1, crash=2,
                          restarts=('none', 'chainstate', 'reindex'), on=FIXES),
}
FINV = ['IndexOnDisk', 'DbIndexOnDisk', 'InfoCoversIndex', 'NoCBIAssert', 'NoNewUnstored', 'NoTerminate',
        'AcceptedPostProcessed']
WC = dict(submit=(5,), faults=('wclose',))
WS = dict(submit=(5,), faults=('wshort',))
CO = dict(submit=(5,), stop=1, faults=('corrupt',), on=('GateWritesOn',))
LB = dict(layout='LNone', ext='EFrom0', start='fresh')
NI = dict(layout='LIn', start='noindex', stop=1, restarts=('reindex',))
CFGS.update({
    'close_failure_v23': cfg(old=('b23',), inv=['IndexOnDisk'], **WC),
    'close_failure': cfg(inv=['IndexOnDisk', 'DbIndexOnDisk', 'InfoCoversIndex', 'NoTerminate'], **WC),
    'close_unstored': cfg(inv=['NoNewUnstored'], **WC),
    'close_failure_37028': cfg(fix=('37028',), inv=FINV, **WC),
    'short_write': cfg(inv=['NoTerminate'], **WS),
    'short_write_36049': cfg(fix=('36049', '37028'), inv=FINV, **WS),
    'flush_failure_v19': cfg(faults=('ffail',), old=('b19',), inv=['AcceptedPostProcessed'], **LB),
    'flush_failure': cfg(faults=('ffail',), inv=FINV, **LB),
    'corrupt_info': cfg(inv=['IndexOnDisk', 'DbIndexOnDisk'], **CO),
    'corrupt_info_34132': cfg(fix=('34132',), inv=['IndexOnDisk', 'DbIndexOnDisk', 'InfoCoversIndex'], **CO),
    'genesis_no_fallocate': cfg(on=('NoFallocOn',), inv=['ReindexComplete'], **NI),
    'no_fallocate_35524': cfg(on=('NoFallocOn',), fix=('35524',), inv=['ReindexComplete', 'IndexOnDisk'], **NI),
    'genesis_fallocate': cfg(inv=['ReindexComplete', 'IndexOnDisk'], **NI),
    'unsynced_reindex_flag': cfg(crash=1, faults=('unsync_flag',), on=('FlushBeforeClearOn',),
                                 inv=['IndexedCoversRecov']),
    'synced_reindex_flag': cfg(crash=1, faults=('unsync_flag',), fix=('sync_flag',), on=('FlushBeforeClearOn',),
                               inv=['IndexedCoversRecov', 'IndexOnDisk']),
    'ooo_live_complete': cfg(layout='LOoo', restarts=(), drop=M,
                             props=('ReindexEventuallyDone', 'InitEventuallyWakes'), spec='LiveSpec'),
    'stop_live_shutdown': cfg(stop=1, restarts=(), drop=M,
                              props=('ReindexEventuallyDone', 'StopEventuallyShutsDown'), spec='LiveSpec'),
    'stop_no_notify_hangs': cfg(stop=1, restarts=(), on=('MutNoNotifyOn',), inv=(),
                                props=('StopEventuallyShutsDown',), spec='LiveSpec'),
    'ooo_unqueued_incomplete': cfg(layout='LOoo', restarts=(), on=('MutNoQueueOn',), inv=(),
                                   props=('ReindexEventuallyDone',), spec='LiveSpec'),
    'corrupt_genesis_live': cfg(layout='LGen', restarts=(), inv=(),
                                props=('InitEventuallyWakes',), spec='LiveSpec'),
    'genesis_data_live': cfg(layout='LGen', restarts=(), on=('GenesisDataOn',), drop=M + ['NoCBIAssert'],
                             props=('InitEventuallyWakes',), spec='LiveSpec'),
})
ROUNDS = {
    'link': {
        'in_order_restart': cfg(abc=1, stop=1, restarts=('none', 'chainstate'), drop=M),
        'ooo_restart': cfg(layout='LOoo', stop=1, restarts=('none', 'chainstate'), drop=M),
        'duplicate_restart': cfg(layout='LDup', cap=4, stop=1, restarts=('none', 'chainstate'), drop=M),
        'bad_block_restart': cfg(layout='LBad', bad=(2,), stop=1, restarts=('none', 'chainstate'), drop=M),
        'bad_descendant_restart': cfg(layout='LBadDesc', bad=(2,), stop=1, restarts=('none', 'chainstate'), inv=INV + ['FailedClosed'], drop=M),
        'queued_child_restart': cfg(layout='LQueue', cap=4, stop=1, restarts=('none', 'chainstate'), drop=M + ['UsableIndexed']),
        'three_files_restart': cfg(layout='L3', stop=1, restarts=('none', 'reindex'), drop=M),
        'load_external_restart': cfg(layout='LNone', ext='EFrom0', start='fresh', abc=1, stop=1, restarts=('none', 'chainstate')),
        'load_with_submit': cfg(layout='LNone', ext='EFrom0', start='fresh', cap=4, submit=(3,), abc=1),
        'oversize_restart': cfg(layout='LOver', cap=4, stop=1, restarts=('none', 'chainstate'), drop=M),
        'scan_with_submit': cfg(layout='LScan', buf=5, cap=4, submit=(3,), drop=M),
        'every_restart_kind': cfg(stop=1, restarts=('none', 'chainstate', 'reindex'), drop=M),
        'genesis_write_restart': cfg(layout='LNoGen', stop=1, restarts=('none', 'reindex'),
                                     drop=M + ['ReindexComplete', 'UsableIndexed']),
    },
    'linkcal': {
        'ooo_unqueued_core': cfg(layout='LOoo', stop=1, restarts=('none', 'chainstate'), on=('MutNoQueueOn',),
                           drop=M + ['ReindexComplete', 'UsableIndexed']),
        'child_requeued_core': cfg(layout='LQueue', cap=4, stop=1, restarts=('none', 'chainstate'),
                               on=('QueueOnFailOn',), drop=M),
        'stop_full_abc_core': cfg(abc=1, stop=1, restarts=('none', 'chainstate'), on=('MutABCIgnoresStopOn',), drop=M),
    },
}
for _r in ROUNDS.values():
    for _n in _r:
        _r[_n] = cfg(**dict(_r[_n].kw, spec='LinkSpec'))
    CFGS.update(_r)
if sys.argv[1:]:
    sys.argv[1:] = [n for a in sys.argv[1:] for n in (ROUNDS[a] if a in ROUNDS else [a])]
LINK = cfgmeta.link_rows(D)
cfgmeta.run(D, {n: ('MCReindex', t) for n, t in CFGS.items()},
            kind={'flush_failure_v19': 'old_bug', 'close_failure_v23': 'old_bug', 'in_order_restart': 'link_cal',
                  'child_requeued_core': 'fix_cal', 'corrupt_info': 'fix_violates'},
            fix={n: [w for w in c.on if w in FIXES] + ['#' + x for x in c.fix] for n, c in CFGS.items()},
            mut={n: list(c.off) + [w for w in c.on if w not in FIXES + ('NoFallocOn',) or n in LINK]
                 + [m for _, ms in LINK.get(n, []) for m in ms] for n, c in CFGS.items()})
