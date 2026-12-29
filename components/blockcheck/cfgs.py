import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

BASE_TIMES = (90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110)

SAFE = [
    'MutatedNeverPoisons',
    'ValidRequiresHeader',
    'PoisonExcludesValid',
    'ContextualGatesEnforced',
    'SubsidyValid',
]

def tup(xs):
    return '<<' + ', '.join(str(x) for x in xs) + '>>'

def fcn_from_tuple(n, xs):
    return '[b \\in 0..%d |-> %s[b + 1]]' % (n, tup(xs))

def set_lit(xs):
    return '{' + ', '.join(str(x) for x in sorted(xs)) + '}'

def topo(par, times, vers, pow_ok=None, cb_ok=None, wit_ok=None, wt_ok=None,
         base_height=111, halving_interval=150, max_future=7310,
         bip34=True, bip66=True, bip65=True, segwit=True):
    n = len(par) - 1
    all_b = set(range(n + 1))
    return dict(
        Blocks='0..%d' % n,
        Par=fcn_from_tuple(n, par),
        BaseTimes=tup(BASE_TIMES),
        BaseHeight=str(base_height),
        HalvingInterval=str(halving_interval),
        BlkTime=fcn_from_tuple(n, times),
        MaxFuture=str(max_future),
        BlkVer=fcn_from_tuple(n, vers),
        Bip34Active='TRUE' if bip34 else 'FALSE',
        Bip66Active='TRUE' if bip66 else 'FALSE',
        Bip65Active='TRUE' if bip65 else 'FALSE',
        SegwitActive='TRUE' if segwit else 'FALSE',
        PowOk=set_lit(all_b if pow_ok is None else pow_ok),
        CbHeightOk=set_lit(all_b if cb_ok is None else cb_ok),
        WitnessOk=set_lit(all_b if wit_ok is None else wit_ok),
        WeightOk=set_lit(all_b if wt_ok is None else wt_ok),
    )

T_FULL = topo(
    par=(0, 0, 1, 0, 0, 0, 5),
    times=(110, 120, 130, 100, 122, 124, 134),
    vers=(4, 4, 4, 4, 1, 4, 4),
    cb_ok={0, 1, 2, 3, 4, 6},
)

T_WIT_WT = topo(
    par=(0, 0, 0, 0, 3, 0),
    times=(110, 120, 122, 124, 134, 7311),
    vers=(4, 4, 4, 4, 4, 4),
    wit_ok={0, 1, 3, 4, 5},
    wt_ok={0, 1, 2, 4, 5},
)

T_FORK = topo(
    par=(0, 0, 1, 1, 0),
    times=(110, 120, 130, 132, 124),
    vers=(4, 4, 4, 4, 4),
    pow_ok={0, 1, 2, 3},
    cb_ok={0, 2, 3, 4},
)

T_PRESF = topo(
    par=(0, 0, 0, 0),
    times=(110, 120, 100, 124),
    vers=(4, 1, 1, 1),
    cb_ok={0, 2, 3},
    wit_ok={0, 2, 3},
    wt_ok={0, 1, 2},
    bip34=False,
    bip66=False,
    bip65=False,
    segwit=False,
)

T_LINK_MW = topo(
    par=(0, 0, 1, 0),
    times=(110, 120, 130, 122),
    vers=(4, 4, 4, 4),
    wit_ok={0, 1, 2},
)

T_LINK_GP = topo(
    par=(0, 0, 0, 0, 3),
    times=(110, 100, 122, 124, 134),
    vers=(4, 4, 1, 4, 4),
    cb_ok={0, 1, 2, 4},
)

T_LINK_WF = topo(
    par=(0, 0, 0, 0),
    times=(110, 7311, 124, 126),
    vers=(4, 4, 4, 4),
    pow_ok={0, 1, 2},
    wt_ok={0, 1, 3},
)

T_LINK_FK = topo(
    par=(0, 0, 1, 1),
    times=(110, 120, 130, 132),
    vers=(4, 4, 4, 4),
    cb_ok={0, 2, 3},
)

def cfg(t, mut='none', invs=SAFE, props=(), mod='BlockCheck', spec='Spec', typeok='TypeOK'):
    defs = dict(t)
    defs['Mut'] = '"%s"' % mut
    return dict(mod=mod, spec=spec, typeok=typeok, defs=defs, invs=list(invs), props=list(props))

CFGS = {
    'honest_and_defects': cfg(T_FULL),
    'witness_and_weight': cfg(T_WIT_WT),
    'fork_reconsider': cfg(T_FORK),
    'pre_softfork_gates': cfg(T_PRESF),
    'poison_mutated': cfg(T_FULL, mut='poison_on_mutated'),
    'mtp_equal_ok': cfg(T_FULL, mut='allow_mtp_equal'),
    'no_witness_gate': cfg(T_WIT_WT, mut='skip_witness_commit'),
    'no_bip34_gate': cfg(T_FULL, mut='skip_bip34_height'),
    'honest_after_mutated': cfg(T_FULL, invs=['WNoHonestAfterMutated']),
    'descendant_reconsidered': cfg(T_FULL, invs=['WNoDescendantPoisoned']),
    'fork_partial_clear': cfg(T_FORK, invs=['WNoSiblingStillPoisoned']),
    'refines_reference': cfg(T_FULL, invs=['RefTypeOK', 'RefHelpers'], props=['RefSpec'], mod='BlockCheckRef'),
    'refines_witness_weight': cfg(T_WIT_WT, invs=['RefTypeOK', 'RefHelpers'], props=['RefSpec'], mod='BlockCheckRef'),
    'core_merkle_witness': cfg(T_LINK_MW, invs=SAFE, mod='BlockCheckLink', spec='LinkSpec', typeok='LinkTypeOK'),
    'core_gates_poison': cfg(T_LINK_GP, invs=SAFE, mod='BlockCheckLink', spec='LinkSpec', typeok='LinkTypeOK'),
    'core_weight_future': cfg(T_LINK_WF, invs=SAFE, mod='BlockCheckLink', spec='LinkSpec', typeok='LinkTypeOK'),
    'core_fork_reconsider': cfg(T_LINK_FK, invs=SAFE, mod='BlockCheckLink', spec='LinkSpec', typeok='LinkTypeOK'),
    'poison_mut_core': cfg(T_LINK_MW, mut='poison_on_mutated', invs=[], mod='BlockCheckLink', spec='LinkSpec', typeok='LinkTypeOK'),
    'mtp_equal_core': cfg(T_LINK_GP, mut='allow_mtp_equal', invs=[], mod='BlockCheckLink', spec='LinkSpec', typeok='LinkTypeOK'),
    'no_witness_core': cfg(T_LINK_MW, mut='skip_witness_commit', invs=[], mod='BlockCheckLink', spec='LinkSpec', typeok='LinkTypeOK'),
    'no_bip34_core': cfg(T_LINK_GP, mut='skip_bip34_height', invs=[], mod='BlockCheckLink', spec='LinkSpec', typeok='LinkTypeOK'),
}

cfgmeta.run(D, CFGS)
