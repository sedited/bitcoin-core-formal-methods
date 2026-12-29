import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

BASE = dict(NB=3, SyncB=(2,), BigB=(), MemCap=1, MaxFile=9, MaxCrash=1, MajorOn=False, DataMode='perfile',
            DirMode='journal', Garbage=False, Fresh=False, Mut='none', FixSwitchSync=False, FixNewDBSync=False,
            FixDirSync=False, Script='SNone', ManFault=False)
SAFE = ['Prefix', 'Durable', 'OpenOK', 'NoBadDelete']
FIXED = dict(FixSwitchSync=True, FixNewDBSync=True)
ORD = dict(DataMode='ordered')
POSIX = dict(DirMode='posix')
CORE = ['Durable', 'OpenOK', 'NoBadDelete']
WIDE = dict(NB=4, SyncB=(2, 4), BigB=(1, 3), MemCap=2, MaxCrash=2, MajorOn=True, MaxFile=14)
BIG = dict(NB=5, SyncB=(3, 5), BigB=(1, 4), MemCap=2, MaxCrash=3, MajorOn=True, MaxFile=20)

CONFIGS = {
    'perfile_writes': dict(),
    'perfile_no_sync': dict(SyncB=()),
    'perfile_unprefixed': dict(invariants=CORE),
    'perfile_synced': dict(FIXED),
    'perfile_synced_crash2': dict(FIXED, NB=2, MaxCrash=2, MaxFile=10),
    'major_compaction_synced': dict(FIXED, MajorOn=True, MemCap=1, MaxFile=10),
    'memcap2_big_write': dict(FIXED, NB=3, MemCap=2, BigB=(1,)),
    'fresh_db_open': dict(Fresh=True, NB=1, SyncB=(1,), invariants=CORE),
    'fresh_db_synced': dict(FIXED, Fresh=True, NB=2, MaxCrash=2, MaxFile=8),
    'ordered_writes': dict(ORD),
    'ordered_writes_crash2': dict(ORD, NB=2, MaxCrash=2, MaxFile=10),
    'ordered_fresh_db': dict(ORD, Fresh=True, NB=2, MaxCrash=2, MaxFile=8),
    'ordered_major_compaction': dict(ORD, MajorOn=True, MaxFile=10),
    'posix_bad_delete': dict(POSIX, invariants=CORE),
    'posix_lost_write': dict(POSIX, invariants=['Durable']),
    'posix_dir': dict(POSIX, **FIXED, FixDirSync=True),
    'posix_dir_crash2': dict(POSIX, **FIXED, FixDirSync=True, NB=2, MaxCrash=2, MaxFile=10),
    'garbage_synced': dict(FIXED, Garbage=True, invariants=['Prefix', 'Durable', 'NoBadDelete']),
    'garbage_open_fails': dict(FIXED, Garbage=True, invariants=['OpenOK']),
    'garbage_beyond_log': dict(FIXED, Garbage=True, invariants=['OpenFailsOnlyOnLog']),
    'perfile_unprefixed_wide': dict(WIDE, invariants=CORE),
    'perfile_synced_wide': dict(WIDE, **FIXED),
    'ordered_writes_wide': dict(WIDE, **ORD),
    'posix_dir_wide': dict(WIDE, **POSIX, **FIXED, FixDirSync=True),
    'garbage_synced_wide': dict(WIDE, **FIXED, Garbage=True, invariants=['Prefix', 'Durable', 'NoBadDelete']),
    'ordered_fresh_wide': dict(WIDE, **ORD, Fresh=True),
    'perfile_unprefixed_big': dict(BIG, invariants=CORE),
    'perfile_synced_big': dict(BIG, **FIXED),
    'ordered_writes_big': dict(BIG, **ORD),
    'posix_dir_big': dict(BIG, **POSIX, **FIXED, FixDirSync=True),
    'no_log_sync': dict(FIXED, Mut='nologsync', invariants=['Durable']),
    'rename_before_write': dict(FIXED, Mut='renamefirst', NB=1, MaxCrash=2, invariants=['OpenOK']),
    'early_delete': dict(FIXED, Mut='earlydelete', invariants=['NoBadDelete']),
    'early_delete_durable': dict(FIXED, Mut='earlydelete', invariants=['Durable']),
    'torn_record_accepted': dict(FIXED, Mut='tornvalid', BigB=(1, 2), SyncB=(), NB=2, invariants=['Prefix']),
    'partial_addrec_open': dict(FIXED, FixDirSync=True, Mut='addrecerr', NB=2, BigB=(1,), SyncB=(2,), MemCap=2,
                                invariants=['OpenOK']),
    'partial_addrec_fixed': dict(FIXED, FixDirSync=True, Mut='addrecerr_fixed', NB=2, BigB=(1,), SyncB=(2,), MemCap=2),
    'partial_addrec_fix_wide': dict(WIDE, **FIXED, FixDirSync=True, Mut='addrecerr_fixed'),
    'group_commit_batch': dict(FIXED, MemCap=3, SyncB=(), invariants=['W_Group']),
    'torn_log_tail': dict(FIXED, BigB=(1,), NB=2, invariants=['W_TornTail']),
    'manifest_switch_crash': dict(FIXED, NB=1, MaxCrash=2, invariants=['W_ManSwitchCrash']),
    'log_replay_level0': dict(FIXED, NB=1, invariants=['W_ReplayL0']),
    'perfile_synced_live': dict(FIXED, NB=2, SyncB=(2,), MemCap=1, MaxCrash=1, MaxFile=10,
                                spec='LiveSpec', properties=['PostCrashRecovery', 'CompactionCompletes', 'WriteGroupCompletes']),
    'garbage_recovery_live': dict(FIXED, Garbage=True, NB=2, SyncB=(2,), MemCap=1, MaxCrash=1, MaxFile=10,
                                  invariants=['Prefix', 'Durable', 'NoBadDelete'], spec='LiveSpec',
                                  properties=['RecoveryTerminates', 'CompactionCompletes', 'WriteGroupCompletes']),
    'stalled_bg_delete': dict(FIXED, Mut='stall_bg_delete', NB=2, SyncB=(2,), MemCap=1, MaxCrash=1, MaxFile=10,
                              spec='LiveSpec', properties=['CompactionCompletes']),
    'stalled_open_delete': dict(FIXED, Mut='stall_open_delete', NB=2, SyncB=(2,), MemCap=1, MaxCrash=1, MaxFile=10,
                                spec='LiveSpec', properties=['PostCrashRecovery']),
}

LINK_MODES = {
    'pj': dict(),
    'pjg': dict(Garbage=True),
    'oj': dict(ORD),
    'pp': dict(POSIX),
}
LINK_SCRIPTS = {
    'switch': dict(Script='SSwitch', NB=2, SyncB=(2,), MemCap=1),
    'bg': dict(Script='SBg', NB=3, SyncB=(2,), MemCap=1),
    'group': dict(Script='SGroup', NB=4, SyncB=(), MemCap=2),
    'compact': dict(Script='SCompact', NB=3, SyncB=(1, 3), MemCap=1),
    'coreflush': dict(Script='SBg', NB=3, SyncB=(), MemCap=1),
    'core1': dict(Script='SCore1', NB=4, SyncB=(1,), MemCap=2),
    'core2': dict(Script='SCore2', NB=5, SyncB=(1,), MemCap=2),
    'core3': dict(Script='SCore3', NB=7, SyncB=(1,), MemCap=2),
}
LINK = {n: dict(LINK_SCRIPTS[s], **LINK_MODES[m], Fresh=True, MaxCrash=1, MaxFile=12, invariants=[]) for n, s, m in [
    ('two_perfile_crash1', 'switch', 'pj'), ('two_garbage_crash1', 'switch', 'pjg'),
    ('two_ordered_crash1', 'switch', 'oj'), ('two_posix_crash1', 'switch', 'pp'), ('bgcompact_perfile_crash1', 'bg', 'pj'),
    ('bgcompact_garbage_crash1', 'bg', 'pjg'), ('bgcompact_ordered_crash1', 'bg', 'oj'), ('bgcompact_posix_crash1', 'bg', 'pp'),
    ('group_perfile_crash1', 'group', 'pj'), ('group_garbage_crash1', 'group', 'pjg'), ('group_ordered_crash1', 'group', 'oj'),
    ('group_posix_crash1', 'group', 'pp'), ('compact_perfile_crash1', 'compact', 'pj'),
    ('compact_garbage_crash1', 'compact', 'pjg'), ('compact_ordered_crash1', 'compact', 'oj'),
    ('compact_posix_crash1', 'compact', 'pp'), ('unsynced_perfile_crash1', 'coreflush', 'pj'),
    ('unsynced_garbage_crash1', 'coreflush', 'pjg'), ('unsynced_ordered_crash1', 'coreflush', 'oj'),
    ('unsynced_posix_crash1', 'coreflush', 'pp'), ('four_perfile_crash1', 'core1', 'pj'),
    ('four_garbage_crash1', 'core1', 'pjg'), ('four_ordered_crash1', 'core1', 'oj'), ('four_posix_crash1', 'core1', 'pp'),
    ('five_perfile_crash1', 'core2', 'pj'), ('five_ordered_crash1', 'core2', 'oj'), ('seven_perfile_crash1', 'core3', 'pj'),
    ('seven_ordered_crash1', 'core3', 'oj')
]}
LINK['bgcompact_no_logsync'] = dict(LINK_SCRIPTS['bg'], Fresh=True, MaxCrash=1, MaxFile=12, Mut='nologsync',
                                    invariants=[])

LINK['two_garbage_onewhy'] = dict(LINK['two_garbage_crash1'], Mut='onewhy')
LINK['four_perfile_noheads'] = dict(LINK['four_perfile_crash1'], Mut='noheads')
LINK['two_perfile_manfault'] = dict(LINK['two_perfile_crash1'], ManFault=True)
LINK['four_garbage_manfault'] = dict(LINK['four_garbage_crash1'], ManFault=True)
LINK['compact_posix_manfault'] = dict(LINK['compact_posix_crash1'], ManFault=True)


HEADS = {'SCore1': 'KCore1', 'SCore2': 'KCore2', 'SCore3': 'KCore3'}


here = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs')


def write(name, over):
    c = dict(BASE)
    c.update(over)
    invariants = c.pop('invariants', SAFE)
    spec = c.pop('spec', 'Spec')
    properties = c.pop('properties', ())
    script = c.pop('Script')
    consts = [f'{k} = {cfgmeta.tla_val(v)}' for k, v in c.items()] + [f'Script <- {script}', f'HeadKind <- {HEADS.get(script, "KNone")}']
    cfgmeta.emit_cfg(here, name, spec, consts, invariants, properties, indent='    ')
    print(f'MCLevelDB:{name}')


ALL = dict(CONFIGS, **LINK)
for name in sys.argv[1:] or ALL:
    write(name, ALL[name])
cfgmeta.write(here, kind={'garbage_beyond_log': 'fix_violates', 'garbage_open_fails': 'fix_violates',
                          'bgcompact_perfile_crash1': 'link_cal', 'two_perfile_manfault': 'link_cal'})
