import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

ALL_OPS = ['Get', 'Have', 'Access', 'Peek', 'InCache', 'Add', 'AddUnsp', 'Spend', 'Uncache', 'Emplace', 'Reset', 'Flush', 'Sync']
CORE_OPS = ['Get', 'Add', 'Spend', 'Uncache', 'Flush', 'Sync']
MORE_OPS = ['Have', 'Access', 'Peek', 'InCache', 'Emplace', 'Reset', 'Spend', 'Flush']
WRITE_OPS = ['Get', 'Add', 'Spend', 'Flush', 'Sync']
UNCACHE_OPS = ['Get', 'Emplace', 'Spend', 'Uncache', 'Sync']
FAIL_OPS = ['Get', 'Add', 'Spend', 'Uncache', 'Flush', 'Sync', 'FlushFail', 'SyncFail']
INV = ['TypeOK', 'ListExact', 'FreshIsDirty', 'SpentShape', 'SpentNoHeap', 'DirtyCount', 'UsageSum', 'NoMoved',
       'NoSyncError', 'NoAssert', 'FreshParentNone', 'CleanMatchesParent', 'NoFreshError', 'NoOverwriteError']
PROPS = ['FlushKeepsView', 'FlushParentIsChild', 'DirtyZeroAfterWrite', 'ReadsKeepView']
FREE_INV = ['TypeOK', 'ListExact', 'FreshIsDirty', 'SpentShape', 'SpentNoHeap', 'NoSyncError', 'NoAssert',
            'CleanMatchesParent', 'ConsistentBeforeHalt']
HYGIENE_PROPS = ['UncacheKeepsView', 'EmplaceKeepsExisting', 'SyncLeavesNoFlagged', 'FlushClearsLevel',
                 'FlushKeepsParentBase', 'ResetKeepsLowerLevels', 'DoubleFlushIdempotent']
FAIL_STACK_INV = ['TypeOK', 'ListExact', 'FreshIsDirty', 'SpentShape', 'SpentNoHeap', 'UsageSum', 'NoMoved',
                  'NoSyncError', 'NoAssert', 'NoFreshError',
                  'FailKeepsUsage']
FAIL_POST_PROPS = ['SyncFailPreservesBase', 'FlushFailPreservesBase', 'SyncFailDropsFlagged', 'FlushFailKeepsFlagged',
                   'FlushFailNoFatal']


def cfg(nc, no, nv=2, contract=True, obs=False, mut='none', ops=ALL_OPS, inv=INV, props=PROPS, corrupt=(),
        mod='CoinsCache'):
    t = 'SPECIFICATION Spec\nCONSTANTS\n    NC = %d\n    NO = %d\n    NV = %d\n' % (nc, no, nv)
    t += '    Contract = %s\n    Obs = %s\n    Mut = "%s"\n' % ('TRUE' if contract else 'FALSE', 'TRUE' if obs else 'FALSE', mut)
    t += '    Ops = {%s}\n' % ', '.join('"%s"' % o for o in ops)
    t += '    Corrupt = {%s}\n' % ', '.join(str(o) for o in corrupt)
    t += 'INVARIANTS\n' + ''.join('    %s\n' % i for i in ['TypeOK'] + [i for i in inv if i != 'TypeOK'])
    if props:
        t += 'PROPERTIES\n' + ''.join('    %s\n' % p for p in props)
    return (mod, t + 'CHECK_DEADLOCK FALSE\n')


def only(inv=(), props=(), **kw):
    return cfg(inv=list(inv), props=list(props), **kw)


CFGS = {
    'all_c1_o3': cfg(1, 3),
    'all_c2_o2': cfg(2, 2),
    'core_c2_o3': cfg(2, 3, nv=1, ops=CORE_OPS),
    'all_c2_v3': cfg(2, 2, nv=3),
    'heap_exact_c2': only(['HeapIsExact'], nc=2, no=2),
    'heap_exact_c1': only(['HeapIsExact'], nc=1, no=3),
    'spent_copied': only(['SpentNoHeap', 'NoAssert'], nc=2, no=2, mut='nospentmove'),
    'always_fresh': cfg(2, 2, mut='nofreshguard'),
    'sync_dirty': only(['NoSyncError'], nc=1, no=2, mut='nosyncclean'),
    'no_contract_c1': cfg(1, 3, contract=False, inv=FREE_INV, props=[]),
    'no_contract_c2': cfg(2, 2, contract=False, inv=FREE_INV, props=[]),
    'fresh_over_parent': only(['FreshParentNone'], nc=2, no=2, contract=False),
    'fresh_flush_error': only(['NoFreshError'], nc=2, no=2, contract=False),
    'overwrites_unspent': only(['NoOverwriteError'], nc=2, no=2, contract=False),
    'partial_flush': only(props=['FreshErrorAtomic'], nc=2, no=2, contract=False),
    'dirty_count_drifts': only(['DirtyCount'], nc=2, no=2, contract=False),
    'moved_coin_visible': only(['NoMoved'], nc=2, no=2, contract=False),
    'flush_changes_view': only(props=['FlushKeepsView'], nc=2, no=2, contract=False),
    'all_c1_o2': cfg(1, 2, obs=True, inv=['TypeOK'], props=[]),
    'core_c1_o3': cfg(1, 3, obs=True, ops=CORE_OPS, inv=['TypeOK'], props=[]),
    'write_ops': cfg(2, 2, obs=True, ops=WRITE_OPS, inv=['TypeOK'], props=[]),
    'uncache_ops': cfg(2, 2, obs=True, ops=UNCACHE_OPS, inv=['TypeOK'], props=[]),
    'accessor_ops': cfg(2, 2, obs=True, ops=MORE_OPS, inv=['TypeOK'], props=[]),
    'core_no_contract': cfg(2, 2, nv=1, contract=False, obs=True, ops=CORE_OPS, inv=['TypeOK'], props=[]),
    'failing_writes_c1': cfg(1, 2, obs=True, ops=FAIL_OPS, inv=['TypeOK'], props=[]),
    'failing_writes_c2': cfg(2, 2, nv=1, obs=True, ops=FAIL_OPS, inv=['TypeOK'], props=[]),
    'read_errors_c1': cfg(1, 2, obs=True, ops=CORE_OPS + ['Have', 'Access', 'Peek', 'InCache'], corrupt=(1,),
                          inv=['TypeOK'], props=[]),
    'read_errors_c2': cfg(2, 2, nv=1, obs=True, ops=CORE_OPS + ['Have', 'Peek'], corrupt=(1,),
                             inv=['TypeOK'], props=[]),
    'always_fresh_core': cfg(2, 2, nv=1, obs=True, mut='nofreshguard', ops=CORE_OPS, inv=['TypeOK'], props=[]),
    'zeroed_usage_core': cfg(1, 2, obs=True, mut='g2c', ops=FAIL_OPS, inv=['TypeOK'], props=[]),
    'read_missing_core': cfg(1, 2, obs=True, mut='g6', ops=CORE_OPS + ['Have', 'Peek'], corrupt=(1,),
                          inv=['TypeOK'], props=[]),
    'sync_dirty_core': cfg(1, 2, obs=True, mut='nosyncclean', ops=CORE_OPS, inv=['TypeOK'], props=[]),
    'read_noentry_core': cfg(1, 2, obs=True, mut='noemptyonerr', ops=CORE_OPS, corrupt=(1,), inv=['TypeOK'], props=[]),
    'unspendable_added_core': cfg(1, 2, obs=True, mut='addunsp', ops=['Get', 'AddUnsp'], inv=['TypeOK'], props=[]),
 'zeroed_usage': only(['FailKeepsUsage'], nc=1, no=2, mut='g2c', ops=FAIL_OPS),
    'usage_kept_c1': only(['FailKeepsUsage', 'TypeOK', 'ListExact', 'UsageSum', 'NoMoved', 'NoAssert'], nc=1, no=2,
                            ops=FAIL_OPS),
    'usage_kept_c2': only(['FailKeepsUsage', 'UsageSum', 'NoMoved'], nc=2, no=2, nv=1, ops=FAIL_OPS),
    'dirty_count_differs': only(['FailKeepsDirty'], nc=1, no=2, ops=FAIL_OPS),
    'write_changes_view': only(props=['FailKeepsView'], nc=1, no=2, ops=FAIL_OPS),
    'zeroed_keeps_view': only(props=['FailKeepsView'], nc=1, no=2, mut='g2c', ops=FAIL_OPS),
    'read_missing': only(props=['ReadsMatchView'], nc=1, no=2, obs=True, mut='g6', corrupt=(1,)),
    'reads_match_c1': only(['TypeOK', 'ListExact', 'DirtyCount', 'UsageSum', 'NoMoved'], props=['ReadsMatchView',
                      'ReadsKeepView', 'FlushKeepsView'], nc=1, no=2, obs=True, corrupt=(1,)),
    'reads_match_c2': only(props=['ReadsMatchView'], nc=2, no=2, nv=1, obs=True, ops=CORE_OPS + ['Have', 'Peek'],
                         corrupt=(1,)),
    'refines_c1': cfg(1, 2, nv=2, inv=['RefTypeOK', 'RefNoFatal', 'RefHelpers'], props=['RefSpec'],
                            mod='CoinsCacheRef'),
    'refines_c2': cfg(2, 2, nv=1, inv=['RefTypeOK', 'RefNoFatal', 'RefHelpers'], props=['RefSpec'],
                            mod='CoinsCacheRef'),
    'core_c3_o2': cfg(3, 2, nv=1, ops=CORE_OPS, inv=INV, props=PROPS + HYGIENE_PROPS),
    'all_c3_o1': cfg(3, 1, nv=2, ops=ALL_OPS, inv=INV, props=PROPS + HYGIENE_PROPS),
    'no_contract_c3_o1': cfg(3, 1, nv=2, contract=False, inv=FREE_INV, props=[]),
    'flush_hygiene_c2_o2': cfg(2, 2, nv=2, ops=ALL_OPS, inv=INV, props=HYGIENE_PROPS),
    'fail_stack_c2_o2': cfg(2, 2, nv=1, ops=FAIL_OPS, inv=FAIL_STACK_INV, props=FAIL_POST_PROPS),
    'fail_post_c1_o2': cfg(1, 2, nv=2, ops=FAIL_OPS, inv=FAIL_STACK_INV, props=FAIL_POST_PROPS),
}
if sys.argv[1:] == ['link']:
    sys.argv[1:] = [n for n in CFGS if n in cfgmeta.link_rows(D)]
W = {n: [l.strip() for l in t.split('INVARIANTS\n')[1].splitlines() if l.startswith('    ') and l.strip() not in FREE_INV]
     for n, (_, t) in CFGS.items() if '    Contract = FALSE\n' in t}
W.update({'dirty_count_differs': 'FailKeepsDirty', 'write_changes_view': 'FailKeepsView'})
cfgmeta.run(D, CFGS, kind={'heap_exact_c2': 'design', 'core_no_contract': 'link_cal', 'zeroed_keeps_view': 'equivalent'}, witness=W)
