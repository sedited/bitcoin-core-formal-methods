import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'SanityCheckInv',
    'AncestorCacheExact',
    'TopologicalInclusion',
    'TemplateMeetsTarget',
    'BumpFeesNonNegative',
    'SameTxSameBumpFee',
    'NotReadyReturnsEmpty',
    'ReadyClearedAfterBuild',
    'BestScoreUsesMin',
]

ALL_MODES = ('template', 'linearize', 'bump', 'total_bump')

def fmt_set(items):
    return '{' + ', '.join(items) + '}'

def cfg(
    max_tx=3,
    fees=(500, 5000),
    sizes=(200,),
    rates=(0, 10000),
    graph_mode='dag',
    allow_spent=False,
    allow_missing=False,
    allow_cluster_limit=False,
    allow_manual=False,
    allowed_modes=ALL_MODES,
    fix_total_bump=False,
    mut='none',
    invs=SAFE,
    props=(),
    mod='MiniMiner',
    spec='Spec',
    fix=None,
):
    defs = dict(
        MaxTx=str(max_tx),
        FeeDomain=fmt_set(str(x) for x in fees),
        SizeDomain=fmt_set(str(x) for x in sizes),
        TargetRates=fmt_set(str(x) for x in rates),
        GraphMode=f'"{graph_mode}"',
        AllowSpent='TRUE' if allow_spent else 'FALSE',
        AllowMissing='TRUE' if allow_missing else 'FALSE',
        AllowClusterLimit='TRUE' if allow_cluster_limit else 'FALSE',
        AllowManual='TRUE' if allow_manual else 'FALSE',
        AllowedModes=fmt_set(f'"{m}"' for m in allowed_modes),
        FixTotalBump='TRUE' if fix_total_bump else 'FALSE',
        Mut=f'"{mut}"',
    )
    return dict(mod=mod, spec=spec, defs=defs, invs=list(invs), props=list(props), fix=fix)

CFGS = {
    'dag_safe': cfg(max_tx=3, fees=(500, 5000), sizes=(200,), rates=(0, 10000), allow_spent=True, allow_missing=True, allow_manual=True, invs=SAFE + ['TotalBumpFeeNonNegative']),
    'dag_negfee_safe': cfg(max_tx=2, fees=(-500, 500, 5000), sizes=(200, 400), rates=(0, 10000), allowed_modes=('template', 'bump', 'total_bump'), invs=SAFE + ['TotalBumpFeeNonNegative']),
    'cluster_bailout_safe': cfg(max_tx=2, fees=(500, 5000), sizes=(200,), rates=(10000,), allow_missing=True, allow_cluster_limit=True, allowed_modes=('bump', 'total_bump'), invs=SAFE + ['TotalBumpFeeNonNegative']),
    'diamond_safe': cfg(max_tx=4, fees=(1800,), sizes=(200,), rates=(10000,), graph_mode='diamond', allowed_modes=ALL_MODES, invs=SAFE),
    'diamond_total_neg': cfg(max_tx=4, fees=(1800,), sizes=(200,), rates=(10000,), graph_mode='diamond', allowed_modes=('total_bump',), invs=SAFE + ['TotalBumpFeeNonNegative']),
    'diamond_total_fix': cfg(max_tx=4, fees=(1800,), sizes=(200,), rates=(10000,), graph_mode='diamond', allowed_modes=('total_bump',), fix_total_bump=True, fix='fix_total_bump', invs=SAFE + ['TotalBumpFeeNonNegative']),
    'dag_live': cfg(max_tx=2, fees=(500, 5000), sizes=(200,), rates=(0, 10000), allow_spent=True, allow_manual=True, allowed_modes=ALL_MODES, invs=SAFE, props=['BuildTerminates', 'CalcCompletes', 'LinearizeDrainsAll'], spec='LiveSpec'),
    'diamond_live': cfg(max_tx=4, fees=(1800,), sizes=(200,), rates=(10000,), graph_mode='diamond', allowed_modes=ALL_MODES, invs=SAFE, props=['BuildTerminates', 'CalcCompletes', 'LinearizeDrainsAll'], spec='LiveSpec'),
    'omit_delete_live': cfg(max_tx=2, fees=(500, 5000), sizes=(200,), rates=(0,), allowed_modes=('linearize',), mut='skip_delete', invs=[], props=['BuildTerminates', 'LinearizeDrainsAll'], spec='LiveSpec'),
    'stall_finish_live': cfg(max_tx=2, fees=(500, 5000), sizes=(200,), rates=(10000,), allowed_modes=('bump',), mut='stall_finish', invs=[], props=['CalcCompletes'], spec='LiveSpec'),
    'sort_anc_only': cfg(max_tx=4, fees=(1800,), sizes=(200,), rates=(10000,), graph_mode='diamond', allowed_modes=('linearize',), mut='sort_anc_only', invs=SAFE),
    'bump_anc_only': cfg(max_tx=4, fees=(1800,), sizes=(200,), rates=(10000,), graph_mode='diamond', allowed_modes=('bump',), mut='bump_anc_only', invs=SAFE),
    'no_replace_desc': cfg(max_tx=3, fees=(500,), sizes=(200,), rates=(10000,), allow_spent=True, allowed_modes=('bump',), mut='no_replace_desc', invs=SAFE),
    'double_deduct': cfg(max_tx=2, fees=(500, 5000), sizes=(200,), rates=(10000,), allowed_modes=('linearize',), mut='double_deduct', invs=SAFE),
    'ignore_not_ready': cfg(max_tx=2, fees=(500,), sizes=(200,), rates=(10000,), allow_cluster_limit=True, allowed_modes=('bump', 'total_bump'), mut='ignore_not_ready', invs=SAFE),
    'cpfp_include': cfg(max_tx=2, fees=(500, 5000), sizes=(200,), rates=(10000,), allowed_modes=('bump',), invs=['WReachCpfpInclude']),
    'replaced_zero': cfg(max_tx=2, fees=(500,), sizes=(200,), rates=(10000,), allow_spent=True, allowed_modes=('bump',), invs=['WReachReplacedZero']),
    'cluster_bailout': cfg(max_tx=2, fees=(500,), sizes=(200,), rates=(10000,), allow_cluster_limit=True, allowed_modes=('total_bump',), invs=['WReachClusterBailout']),
    'diamond_bump_pos': cfg(max_tx=4, fees=(1800,), sizes=(200,), rates=(10000,), graph_mode='diamond', allowed_modes=('bump',), invs=['WReachDiamondBumpPos']),
    'refines_dag': cfg(max_tx=2, fees=(500, 5000), sizes=(200,), rates=(0, 10000), allow_spent=True, allow_missing=True, allow_manual=True, allowed_modes=ALL_MODES, invs=['RefTypeOK', 'RefDisjoint', 'RefTopological', 'RefOrder', 'RefHelpers'], props=['RefSpec'], mod='MiniMinerRef', spec='Spec'),
    'refines_diamond': cfg(max_tx=4, fees=(1800,), sizes=(200,), rates=(10000,), graph_mode='diamond', allowed_modes=ALL_MODES, invs=['RefTypeOK', 'RefDisjoint', 'RefTopological', 'RefOrder', 'RefHelpers'], props=['RefSpec'], mod='MiniMinerRef', spec='Spec'),
    'dag_bump_core': cfg(max_tx=3, fees=(500, 5000), sizes=(200,), rates=(0, 10000), allow_missing=True, allowed_modes=('template', 'linearize', 'bump', 'total_bump'), invs=[], mod='MiniMinerLink', spec='LinkSpec'),
    'dag_sizes_core': cfg(max_tx=2, fees=(500, 1000, 5000), sizes=(200, 400), rates=(0, 5000, 20000), allowed_modes=('linearize', 'bump', 'total_bump'), invs=[], mod='MiniMinerLink', spec='LinkSpec'),
    'dag_spent_core': cfg(max_tx=3, fees=(500, 5000), sizes=(200,), rates=(10000,), allow_spent=True, allowed_modes=('bump', 'total_bump'), invs=[], mod='MiniMinerLink', spec='LinkSpec'),
    'dag_manual_core': cfg(max_tx=3, fees=(500, 5000), sizes=(200,), rates=(0, 10000), allow_manual=True, allowed_modes=('template', 'linearize'), invs=[], mod='MiniMinerLink', spec='LinkSpec'),
    'neg_fee_core': cfg(max_tx=2, fees=(-500, 500, 5000), sizes=(200,), rates=(0, 10000), allowed_modes=('template', 'bump', 'total_bump'), invs=[], mod='MiniMinerLink', spec='LinkSpec'),
    'diamond_core': cfg(max_tx=4, fees=(1800,), sizes=(200,), rates=(10000,), graph_mode='diamond', allowed_modes=ALL_MODES, invs=[], mod='MiniMinerLink', spec='LinkSpec'),
    'cluster_limit_core': cfg(max_tx=2, fees=(500,), sizes=(200,), rates=(10000,), allow_missing=True, allow_cluster_limit=True, allowed_modes=('bump', 'total_bump'), invs=[], mod='MiniMinerLink', spec='LinkSpec'),
    'sort_anc_core': cfg(max_tx=4, fees=(1800,), sizes=(200,), rates=(10000,), graph_mode='diamond', allowed_modes=('linearize',), mut='sort_anc_only', invs=[], mod='MiniMinerLink', spec='LinkSpec'),
    'bump_anc_core': cfg(max_tx=4, fees=(1800,), sizes=(200,), rates=(10000,), graph_mode='diamond', allowed_modes=('bump',), mut='bump_anc_only', invs=[], mod='MiniMinerLink', spec='LinkSpec'),
    'no_replace_core': cfg(max_tx=3, fees=(500, 5000), sizes=(200,), rates=(10000,), allow_spent=True, allowed_modes=('bump',), mut='no_replace_desc', invs=[], mod='MiniMinerLink', spec='LinkSpec'),
    'double_deduct_core': cfg(max_tx=2, fees=(500, 5000), sizes=(200,), rates=(10000,), allowed_modes=('bump',), mut='double_deduct', invs=[], mod='MiniMinerLink', spec='LinkSpec'),
    'ignore_not_ready_core': cfg(max_tx=2, fees=(500,), sizes=(200,), rates=(10000,), allow_cluster_limit=True, allowed_modes=('bump', 'total_bump'), mut='ignore_not_ready', invs=[], mod='MiniMinerLink', spec='LinkSpec'),
    'wrong_tiebreak_core': cfg(max_tx=2, fees=(1000, 2000), sizes=(200, 400), rates=(0,), allowed_modes=('linearize',), mut='wrong_tiebreak', invs=[], mod='MiniMinerLink', spec='LinkSpec'),
}

FIX = {n: c['fix'] for n, c in CFGS.items() if c.get('fix')}
cfgmeta.run(D, CFGS, fix=FIX, mut=dict.fromkeys(FIX, ''))
