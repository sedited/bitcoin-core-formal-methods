import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

BASE = dict(SubtreeUpstream=False, Mut='none', NC=1, NW=1, NT=2, TipBudget=0, FeeBudget=0, CallBudget=2,
            Kinds=(), FeeModes=('max',), TimeoutOn=False, DisconnectOn=False, ShutdownOn=False,
            Fix36525=False, Fix405=False, Fix35932=False)
UP = dict(SubtreeUpstream=True)
FIXES = dict(SubtreeUpstream=True, Fix36525=True, Fix405=True, Fix35932=True)
SAFE = ['Alive', 'ShutdownSafe', 'NoBlockRace', 'NoCancelSyncCycle', 'Freshness', 'FreshOnTipWake', 'FeeJustified']
BROAD = ['Alive', 'NoCancelSyncCycle', 'Freshness', 'FreshOnTipWake', 'FeeJustified']
ALL_KINDS = ('create', 'next', 'get', 'submit', 'intrw', 'intrm', 'drop')
CORE_SAFE = dict(Kinds=ALL_KINDS, NW=2, NT=3, TipBudget=1, FeeBudget=1, FeeModes=('max', 'one'),
                 TimeoutOn=True, DisconnectOn=True, CallBudget=3)
FIX_ALL = dict(FIXES, Kinds=ALL_KINDS + ('destroy', 'check'), NW=2, NT=3, TipBudget=1, FeeBudget=1,
               FeeModes=('max', 'one'), TimeoutOn=True, DisconnectOn=True, ShutdownOn=True, CallBudget=3)

CONFIGS = {
    'destroy_during_wait': dict(Kinds=('next', 'destroy'), NW=2, invariants=['Alive']),
    'call_after_destroy': dict(Kinds=('get', 'destroy'), invariants=['Alive']),
    'interrupt_after_destroy': dict(Kinds=('intrw', 'destroy'), invariants=['Alive']),
    'double_destroy': dict(Kinds=('destroy',), NW=2, invariants=['Alive']),
    'destroy_disconnect': dict(Kinds=('destroy',), DisconnectOn=True),
    'destroy_shutdown': dict(Kinds=('destroy',), ShutdownOn=True, invariants=['Alive', 'NoCancelSyncCycle']),
    'destroy_wait_up': dict(Kinds=('next', 'destroy'), NW=2, **UP),
    'after_destroy_up': dict(Kinds=('get', 'destroy', 'intrw'), CallBudget=3, **UP),
    'double_destroy_up': dict(Kinds=('destroy',), NW=2, **UP),
    'active_unchecked_up': dict(Kinds=('next', 'destroy'), NW=2, Mut='no_active_check', invariants=['Alive'], **UP),
    'destroy_unchecked_up': dict(Kinds=('get', 'destroy'), Mut='no_destroy_check', invariants=['Alive'], **UP),
    'destroy_disconnect_up': dict(Kinds=('destroy',), DisconnectOn=True, invariants=['NoCancelSyncCycle'], **UP),
    'destroy_shutdown_up': dict(Kinds=('destroy',), ShutdownOn=True, invariants=['NoCancelSyncCycle'], **UP),
    'stale_template': dict(Kinds=('next',), TipBudget=1, Mut='stale_template', invariants=['Freshness', 'FreshOnTipWake']),
    'get_submit_race': dict(Kinds=('get', 'submit'), NW=2, invariants=['NoBlockRace']),
    'submit_race_up': dict(Kinds=('get', 'submit'), NW=2, invariants=['NoBlockRace'], **UP),
    'checkblock_on_shutdown': dict(Kinds=('check',), ShutdownOn=True, invariants=['ShutdownSafe']),
    'checkblock_shutdown_up': dict(Kinds=('check',), ShutdownOn=True, invariants=['ShutdownSafe'], **UP),
    'submit_on_shutdown': dict(Kinds=('submit',), ShutdownOn=True, invariants=['ShutdownSafe']),
    'wait_on_shutdown': dict(Kinds=('next',), TipBudget=1, ShutdownOn=True, invariants=['ShutdownSafe']),
    'all_calls_c1': dict(CORE_SAFE, invariants=BROAD),
    'all_calls_up': dict(Kinds=ALL_KINDS + ('destroy',), NW=2, NT=3, TipBudget=1, FeeBudget=1, FeeModes=('max', 'one'),
                    TimeoutOn=True, CallBudget=3, invariants=BROAD, **UP),
    'disconnect_calls_up': dict(Kinds=('next', 'get', 'destroy', 'intrw', 'drop'), NW=2, TipBudget=1, DisconnectOn=True,
                         CallBudget=3, invariants=['Alive', 'Freshness', 'FreshOnTipWake'], **UP),
    'calls_during_shutdown': dict(Kinds=('create', 'next', 'get', 'intrw', 'intrm', 'drop'), NW=2, NT=3, TipBudget=1,
                               ShutdownOn=True, CallBudget=3, invariants=BROAD),
    'tip_wakes_waiter': dict(Kinds=('next',), TipBudget=1, invariants=['W_TipWake']),
    'fee_wakes_waiter': dict(Kinds=('next',), FeeModes=('one',), FeeBudget=1, invariants=['W_FeeWake']),
    'wait_times_out': dict(Kinds=('next',), TimeoutOn=True, invariants=['W_Timeout']),
    'wait_interrupted': dict(Kinds=('next', 'intrw'), invariants=['W_Interrupt']),
    'shutdown_wakes_waiter': dict(Kinds=('next',), ShutdownOn=True, invariants=['W_ShutdownWaiter']),
    'submit_accepted': dict(Kinds=('submit',), invariants=['W_SubmitAccepted']),
    'own_block_wakes': dict(Kinds=('next', 'submit'), NW=2, invariants=['W_TipWake']),
    'timeout_after_tip': dict(Kinds=('next',), TipBudget=1, TimeoutOn=True, invariants=['W_TimeoutAfterTip']),
    'destroy_rejected': dict(Kinds=('next', 'destroy'), NW=2, invariants=['W_DestroyRejected'], **UP),
    'call_rejected': dict(Kinds=('get', 'destroy'), invariants=['W_CallRejected'], **UP),
    'clean_exit': dict(Kinds=('next',), ShutdownOn=True, invariants=['W_CleanExit']),
    'waiter_canceled': dict(Kinds=('next',), DisconnectOn=True, invariants=['W_CanceledWaiter']),
    'tip_wait_wakes': dict(Kinds=('waittip',), TipBudget=1, invariants=['W_TipWaitWake']),
    'create_returns_null': dict(Kinds=('create', 'intrm'), invariants=['W_CreateNull']),
    'toctou_stale_tip_flag': dict(Kinds=('next',), TipBudget=1, invariants=['W_StaleTipFlag']),
    'toctou_fee_wake_new_tip': dict(Kinds=('next',), FeeModes=('one',), TipBudget=1, FeeBudget=1,
                                    invariants=['W_FeeWakeOnNewTip']),
    'toctou_tip_discarded_end': dict(Kinds=('next',), FeeModes=('one',), TipBudget=1, FeeBudget=1,
                                     invariants=['W_TipDiscardedAtEnd']),
    'toctou_submit_stale_tip': dict(Kinds=('next', 'submit'), NW=2, invariants=['W_StaleTipFlag']),
    'checkblock_freed': dict(Kinds=('check',), ShutdownOn=True, invariants=['NoChainFreed']),
    'all_calls_race': dict(CORE_SAFE, invariants=BROAD + ['NoBlockRace']),
    'get_submit_36525': dict(Kinds=('get', 'submit'), NW=2, Fix36525=True, invariants=['NoBlockRace']),
    'concurrent_submits': dict(Kinds=('submit',), NW=2, invariants=['NoBlockRace']),
    'concurrent_submits_36525': dict(Kinds=('submit',), NW=2, Fix36525=True, invariants=['NoBlockRace']),
    'race_up_36525':dict(Kinds=('get', 'submit'), NW=2, Fix36525=True, invariants=['NoBlockRace'], **UP),
    'all_calls_36525': dict(CORE_SAFE, Fix36525=True, invariants=BROAD + ['NoBlockRace']),
    'destroy_disconnect_405': dict(Kinds=('destroy',), DisconnectOn=True, Fix405=True,
                                      invariants=['NoCancelSyncCycle'], **UP),
    'destroy_shutdown_405': dict(Kinds=('destroy',), ShutdownOn=True, Fix405=True,
                                    invariants=['NoCancelSyncCycle'], **UP),
    'checkblock_shutdown_405': dict(Kinds=('check',), ShutdownOn=True, Fix405=True, invariants=['ShutdownSafe'], **UP),
    'disconnect_calls_405': dict(Kinds=('next', 'get', 'destroy', 'intrw', 'drop'), NW=2, TipBudget=1, DisconnectOn=True,
                             CallBudget=3, Fix405=True,
                             invariants=['Alive', 'NoCancelSyncCycle', 'Freshness', 'FreshOnTipWake'], **UP),
    'checkblock_freed_35932': dict(Kinds=('check',), ShutdownOn=True, Fix35932=True, invariants=['NoChainFreed']),
    'checkblock_reset_35932': dict(Kinds=('check',), ShutdownOn=True, Fix35932=True, invariants=['NoChainReset']),
    'submit_freed_35932': dict(Kinds=('submit',), ShutdownOn=True, Fix35932=True, invariants=['NoChainFreed']),
    'wait_freed_35932': dict(Kinds=('next',), TipBudget=1, ShutdownOn=True, Fix35932=True,
                                invariants=['NoChainFreed']),
    'wait_reset_35932': dict(Kinds=('next',), TipBudget=1, ShutdownOn=True, Fix35932=True,
                                invariants=['NoChainReset']),
    'all_patches': dict(FIX_ALL, invariants=SAFE),
    'patches_nofree_c1': dict(FIX_ALL, invariants=[i for i in SAFE if i != 'ShutdownSafe'] + ['NoChainFreed']),
    'all_calls_c2': dict(CORE_SAFE, NC=2, NW=3, NT=4, invariants=BROAD),
    'patches_nofree_c2': dict(FIX_ALL, NC=2, invariants=[i for i in SAFE if i != 'ShutdownSafe'] + ['NoChainFreed']),
}

LIVE = {
    'interrupt_returns_wait': dict(Kinds=('next', 'intrw'), properties=['NextReturns']),
    'interrupt_ignored': dict(Kinds=('next', 'intrw'), Mut='intr_ignored', properties=['NextReturns']),
    'tip_wait_returns': dict(Kinds=('waittip', 'next'), NW=2, TipBudget=1, properties=['TipWaitReturns', 'NextReturns']),
    'tip_unnotified': dict(Kinds=('waittip',), TipBudget=1, Mut='no_tip_notify', properties=['TipWaitReturns']),
    'tip_unnotified_next': dict(Kinds=('next',), TipBudget=1, Mut='no_tip_notify', properties=['NextReturns']),
    'fee_returns_wait': dict(Kinds=('next',), FeeModes=('one',), FeeBudget=1, properties=['NextReturns']),
    'shutdown_completes': dict(Kinds=('waittip', 'next', 'create'), NW=2, NT=3, ShutdownOn=True,
                          properties=['ShutdownCompletes', 'NextReturns', 'TipWaitReturns']),
    'shutdown_unnotified': dict(Kinds=('waittip',), ShutdownOn=True, Mut='no_shutdown_notify',
                                   properties=['ShutdownCompletes']),
    'shutdown_unnotified_next': dict(Kinds=('next',), ShutdownOn=True, Mut='no_shutdown_notify',
                                        properties=['ShutdownCompletes']),
    'two_waiters': dict(Kinds=('next', 'intrw'), NW=2, CallBudget=3, properties=['NextReturns']),
    'two_tip_waiters': dict(Kinds=('waittip', 'intrm'), NW=2, CallBudget=3, properties=['TipWaitReturns']),
    'two_clients_small': dict(Kinds=('next', 'waittip', 'intrw', 'intrm'), NC=2, NW=2, NT=3, CallBudget=3,
                             properties=['NextReturns', 'TipWaitReturns']),
    'destroy_live_up': dict(Kinds=('destroy', 'next'), NW=2, ShutdownOn=True,
                                     properties=['ShutdownCompletes'], **UP),
    'shutdown_after_destroy': dict(Kinds=('destroy', 'next'), NW=2, ShutdownOn=True,
                                       properties=['ShutdownCompletes']),
    'disconnect_releases_wait': dict(Kinds=('next',), DisconnectOn=True, properties=['DisconnectReleases']),
    'disconnect_releases_get': dict(Kinds=('get', 'submit', 'intrw'), DisconnectOn=True, CallBudget=3,
                          properties=['DisconnectReleases']),
    'submit_honest': dict(Kinds=('submit',), properties=['SubmitHonest']),
    'old_submit': dict(Kinds=('submit',), Mut='old_submit_ret', properties=['SubmitHonest']),
    'drop_releases_template': dict(Kinds=('drop',), DisconnectOn=True, properties=['DropReleases']),
    'drop_deferred': dict(Kinds=('drop',), DisconnectOn=True, Mut='drop_deferred', properties=['DropReleases']),
    'shutdown_frees_tipwait': dict(Kinds=('waittip',), ShutdownOn=True, properties=['ShutdownCompletes']),
    'keeps_incoming': dict(Kinds=('waittip',), ShutdownOn=True, Mut='no_disc_incoming',
                                 properties=['ShutdownCompletes']),
    'destroy_live_405': dict(Kinds=('destroy', 'next'), NW=2, ShutdownOn=True, Fix405=True,
                                         properties=['ShutdownCompletes'], **UP),
    'shutdown_live_35932': dict(Kinds=('waittip', 'next', 'create'), NW=2, NT=3, ShutdownOn=True, Fix35932=True,
                                   properties=['ShutdownCompletes', 'NextReturns', 'TipWaitReturns']),
    'destroy_shutdown_35932': dict(Kinds=('destroy', 'next'), NW=2, ShutdownOn=True, Fix35932=True,
                                              properties=['ShutdownCompletes'], **UP),
    'patches_live_c1': dict(FIXES, Kinds=('destroy', 'next', 'waittip', 'check'), NW=2, NT=3, ShutdownOn=True,
                         properties=['ShutdownCompletes', 'NextReturns', 'TipWaitReturns']),
    'two_clients_big': dict(Kinds=('next', 'waittip', 'intrw', 'intrm', 'drop'), NC=2, NW=3, NT=4, TipBudget=1,
                                 DisconnectOn=True, CallBudget=4, properties=['NextReturns', 'TipWaitReturns']),
    'patches_live_c2': dict(FIXES, Kinds=('destroy', 'next', 'waittip', 'check'), NC=2, NW=3, NT=4, TipBudget=1,
                             ShutdownOn=True, DisconnectOn=True, CallBudget=3,
                             properties=['ShutdownCompletes', 'NextReturns', 'TipWaitReturns']),
}

LINK_BASE = dict(Kinds=('create', 'next', 'waittip', 'submit', 'intrw', 'intrm'), NW=2, NT=3, TipBudget=1,
                 FeeBudget=1, FeeModes=('max', 'one'), CallBudget=2, invariants=['Alive'])
LINK = {
    'wait_calls': LINK_BASE,
    'wait_calls_t4': dict(LINK_BASE, NT=4, CallBudget=3),
    'wait_tip_calls': dict(Kinds=('create', 'next', 'waittip', 'intrw', 'intrm'), NW=2, NT=3, TipBudget=1,
                           FeeBudget=0, FeeModes=('max',), CallBudget=2, invariants=['Alive']),
    'wait_fee_calls': dict(Kinds=('next', 'intrw'), NW=1, NT=3, TipBudget=1,
                           FeeBudget=1, FeeModes=('one',), CallBudget=2, invariants=['Alive']),
    'wait_fee_mix': dict(Kinds=('next',), NW=2, NT=3, TipBudget=0,
                         FeeBudget=1, FeeModes=('max', 'one'), CallBudget=2, invariants=['Alive']),
    'wait_submit_calls': dict(Kinds=('create', 'next', 'submit'), NW=2, NT=3, TipBudget=1,
                              FeeBudget=1, FeeModes=('max',), CallBudget=2, invariants=['Alive']),
    'wait_chain_t4': dict(Kinds=('create', 'next', 'submit', 'intrw'), NW=2, NT=4, TipBudget=1,
                          FeeBudget=0, FeeModes=('max',), CallBudget=3, invariants=['Alive']),
    'get_checkblock_calls': dict(Kinds=('create', 'get', 'check', 'submit', 'drop'), NW=2, NT=3, TipBudget=1,
                           FeeBudget=1, CallBudget=2, invariants=['Alive']),
    'shutdown_calls': dict(Kinds=('create', 'next', 'waittip', 'intrw'), NW=2, NT=3, TipBudget=1,
                          ShutdownOn=True, CallBudget=2, invariants=['Alive']),
    'interrupt_ignored_core': dict(LINK_BASE, Mut='intr_ignored'),
    'stale_template_core': dict(LINK_BASE, Mut='stale_template'),
    'old_submit_core': dict(Kinds=('submit',), NW=2, NT=3, TipBudget=1, CallBudget=2,
                                Mut='old_submit_ret', invariants=['Alive']),
    'shutdown_unnotified_core': dict(Kinds=('next', 'waittip'), NW=2, NT=3, ShutdownOn=True, CallBudget=2,
                                     Mut='no_shutdown_notify', invariants=['Alive']),
}


here = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs')


def write(name, over, mod='Mining'):
    c = dict(BASE)
    c.update(over)
    invariants = c.pop('invariants', [])
    properties = c.pop('properties', [])
    use_lspec = c.pop('use_lspec', bool(properties))
    spec = c.pop('spec', 'LSpec' if use_lspec else 'Spec')
    if not invariants and not properties:
        invariants = SAFE
    cfgmeta.emit_cfg(here, name, spec, [f'{k} = {cfgmeta.tla_val(v)}' for k, v in c.items()], invariants, properties, indent='    ')
    print(f'{mod}:{name}')


REF = {
    'refines_wait_calls': dict(LINK_BASE, invariants=['RefTypeOK', 'RefHelpers'], properties=['RefSpec'], use_lspec=False),
    'refines_get_checkblock': dict(Kinds=('create', 'get', 'check', 'submit', 'drop'), NW=2, NT=3, TipBudget=1,
                      FeeBudget=1, CallBudget=2, invariants=['RefTypeOK', 'RefHelpers'],
                      properties=['RefSpec'], use_lspec=False),
    'refines_shutdown': dict(Kinds=('create', 'next', 'waittip', 'intrw'), NW=2, NT=3, TipBudget=1,
                     ShutdownOn=True, CallBudget=2, invariants=['RefTypeOK', 'RefHelpers'],
                     properties=['RefSpec'], use_lspec=False),
}


for name, over in CONFIGS.items():
    write(name, over)
for name, over in LIVE.items():
    write(name, over)
for name, over in LINK.items():
    write(name, dict(over, spec='LinkSpec'), mod='MiningLink')
for name, over in REF.items():
    write(name, over, mod='MiningRef')
cfgmeta.write(here, kind={'wait_tip_calls': 'link_cal', 'get_checkblock_calls': 'link_cal', 'shutdown_calls': 'link_cal',
                          'checkblock_reset_35932': 'fix_violates', 'wait_reset_35932': 'fix_violates',
                          'destroy_shutdown_35932': 'fix_violates',
                          'checkblock_shutdown_405': 'fix_violates', 'all_patches': 'fix_violates',
                          'shutdown_unnotified_next': 'equivalent', 'tip_unnotified_next': 'equivalent'},
              fix={n: [k for k in FIXES if dict(BASE, **o)[k]] for n, o in {**CONFIGS, **LIVE, **LINK}.items()})
