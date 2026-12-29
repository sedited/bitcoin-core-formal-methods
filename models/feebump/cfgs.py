import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'ComponentInvs',
    'NoDoublePay',
    'BumpReusesAllOldInputs',
    'NoNewUnconfirmedInputs',
    'LocktimeMonotonic',
    'ReplacedOnlyIfReplacementAccepted',
    'ValidBumpMeetsRbfRules',
    'WalletBalanceConsistent',
]

CORE_SAFE = [
    'ComponentInvs',
    'NoDoublePay',
    'BumpReusesAllOldInputs',
    'NoNewUnconfirmedInputs',
    'LocktimeMonotonic',
    'WalletBalanceConsistent',
]

PAR_2 = '[b \\in 0..1 |-> 0]'
W_2 = '[b \\in 0..1 |-> 1]'

def fmt_set(xs):
    return '{' + ', '.join(str(x) for x in xs) + '}'

def cfg(mode='normal', extra_conf=True, unconf=False, prio=True, desc=True,
        chain=True, evict=True, rates=(10, 18, 32, 60),
        fix_mr=True, fix_fc=True, fix_pf=True,
        mut='none', invs=SAFE, props=(), live=False, link=False):
    defs = dict(
        N='2',
        Par=PAR_2,
        W=W_2,
        OrigMode='"%s"' % mode,
        HasExtraConf='TRUE' if extra_conf else 'FALSE',
        HasUnconfCoin='TRUE' if unconf else 'FALSE',
        AllowPrioritise='TRUE' if prio else 'FALSE',
        AllowDesc='TRUE' if desc else 'FALSE',
        AllowChain='TRUE' if chain else 'FALSE',
        AllowEvict='TRUE' if evict else 'FALSE',
        RateSet=fmt_set(rates),
        FixMarkReplaced='TRUE' if fix_mr else 'FALSE',
        FixFeeCheck='TRUE' if fix_fc else 'FALSE',
        FixPrioritiseFee='TRUE' if fix_pf else 'FALSE',
        Mut='"%s"' % mut,
    )
    return dict(
        mod='FeeBumpLink' if link else 'FeeBump',
        spec='LinkSpec' if link else ('LiveSpec' if live else 'Spec'),
        defs=defs,
        invs=list(invs),
        props=list(props),
        type_ok='LinkTypeOK' if link else 'TypeOK',
    )

CFGS = {
    'normal_fixed': cfg(
        mode='normal', extra_conf=True, unconf=True, prio=True, desc=True,
        chain=True, evict=True, rates=(10, 18, 32, 60),
        fix_mr=True, fix_fc=True, fix_pf=True,
        props=['ComponentSteps'],
    ),
    'two_change_fixed': cfg(
        mode='two_change', extra_conf=False, unconf=False, prio=False, desc=False,
        chain=True, evict=True, rates=(0, 5, 6),
        fix_mr=True, fix_fc=True, fix_pf=True,
        props=['ComponentSteps'],
    ),
    'cpfp_fixed': cfg(
        mode='cpfp', extra_conf=False, unconf=False, prio=True, desc=True,
        chain=True, evict=True, rates=(10, 25),
        fix_mr=True, fix_fc=True, fix_pf=True,
        props=['ComponentSteps'],
    ),
    'unconf_only_fixed': cfg(
        mode='normal', extra_conf=False, unconf=True, prio=False, desc=False,
        chain=False, evict=False, rates=(18, 60),
        fix_mr=True, fix_fc=True, fix_pf=True,
        props=['ComponentSteps'],
    ),
    'normal_live': cfg(
        mode='normal', extra_conf=True, unconf=False, prio=True, desc=True,
        chain=True, evict=True, rates=(18, 32),
        fix_mr=True, fix_fc=True, fix_pf=True,
        live=True, props=['PendingBumpResolves', 'SignedBumpEventuallyResolves'],
    ),
    'cpfp_live': cfg(
        mode='cpfp', extra_conf=False, unconf=False, prio=True, desc=True,
        chain=True, evict=False, rates=(10, 25),
        fix_mr=True, fix_fc=True, fix_pf=True,
        live=True, props=['PendingBumpResolves', 'SignedBumpEventuallyResolves'],
    ),
    'mark_replaced_brick': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=True, desc=False,
        chain=False, evict=True, rates=(18,),
        fix_mr=False, fix_fc=True, fix_pf=False,
        invs=CORE_SAFE + ['ReplacedOnlyIfReplacementAccepted'],
    ),
    'two_change_rbf_gap': cfg(
        mode='two_change', extra_conf=False, unconf=False, prio=False, desc=False,
        chain=False, evict=False, rates=(0, 5),
        fix_mr=True, fix_fc=False, fix_pf=True,
        invs=CORE_SAFE + ['ValidBumpMeetsRbfRules'],
    ),
    'prioritise_rbf_gap': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=True, desc=False,
        chain=False, evict=False, rates=(18,),
        fix_mr=True, fix_fc=True, fix_pf=False,
        invs=CORE_SAFE + ['ValidBumpMeetsRbfRules'],
    ),
    'reorg_replaced_brick': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=False, desc=False,
        chain=True, evict=False, rates=(18,),
        fix_mr=False, fix_fc=True, fix_pf=True,
        invs=CORE_SAFE + ['ReplacedOnlyIfReplacementAccepted'],
    ),
    'mut_drop_old_input': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=False, desc=False,
        chain=False, evict=False, rates=(18,),
        mut='drop_old_input',
    ),
    'mut_allow_unconf': cfg(
        mode='normal', extra_conf=False, unconf=True, prio=False, desc=False,
        chain=False, evict=False, rates=(60,),
        mut='allow_unconf_input',
    ),
    'mut_zero_locktime': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=False, desc=False,
        chain=False, evict=False, rates=(18,),
        mut='zero_locktime',
    ),
    'mut_stall_sign': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=False, desc=False,
        chain=False, evict=False, rates=(18,),
        mut='stall_sign', invs=[], live=True,
        props=['PendingBumpResolves'],
    ),
    'mut_stall_commit': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=False, desc=True,
        chain=False, evict=False, rates=(18,),
        mut='stall_commit', invs=[], live=True,
        props=['SignedBumpEventuallyResolves'],
    ),
    'witness_change_drop': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=False, desc=False,
        chain=False, evict=False, rates=(32,),
        invs=['WNoChangeDrop'],
    ),
    'witness_extra_coin': cfg(
        mode='normal', extra_conf=True, unconf=False, prio=False, desc=False,
        chain=False, evict=False, rates=(60,),
        invs=['WNoExtraConfCoin'],
    ),
    'witness_reorg_recov': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=False, desc=False,
        chain=True, evict=False, rates=(18,),
        invs=['WNoReorgRecovery'],
    ),
    'witness_cpfp_bump': cfg(
        mode='cpfp', extra_conf=False, unconf=False, prio=False, desc=False,
        chain=False, evict=False, rates=(25,),
        invs=['WNoCpfpBump'],
    ),
    'witness_bricked_ab': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=True, desc=False,
        chain=False, evict=True, rates=(18,),
        fix_mr=False, fix_fc=False, fix_pf=False,
        invs=['WNoBrickedAfterAbandon'],
    ),
    'normal_core': cfg(
        mode='normal', extra_conf=True, unconf=False, prio=True, desc=True,
        chain=False, evict=False, rates=(10, 18, 32, 60),
        fix_mr=False, fix_fc=False, fix_pf=False,
        invs=[], link=True,
    ),
    'reorg_reload_core': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=True, desc=False,
        chain=True, evict=True, rates=(18, 32),
        fix_mr=False, fix_fc=False, fix_pf=False,
        invs=[], link=True,
    ),
    'unconf_core': cfg(
        mode='normal', extra_conf=False, unconf=True, prio=False, desc=False,
        chain=False, evict=False, rates=(18, 60),
        fix_mr=False, fix_fc=False, fix_pf=False,
        invs=[], link=True,
    ),
    'two_change_core': cfg(
        mode='two_change', extra_conf=False, unconf=False, prio=False, desc=False,
        chain=True, evict=True, rates=(0, 5, 6),
        fix_mr=False, fix_fc=False, fix_pf=False,
        invs=[], link=True,
    ),
    'cpfp_core': cfg(
        mode='cpfp', extra_conf=False, unconf=False, prio=True, desc=False,
        chain=True, evict=False, rates=(10, 25),
        fix_mr=False, fix_fc=False, fix_pf=False,
        invs=[], link=True,
    ),
    'cpfp_desc_core': cfg(
        mode='cpfp', extra_conf=False, unconf=False, prio=False, desc=True,
        chain=False, evict=True, rates=(10, 25),
        fix_mr=False, fix_fc=False, fix_pf=False,
        invs=[], link=True,
    ),
    'guard_mark_repl_core': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=True, desc=False,
        chain=False, evict=False, rates=(18,),
        fix_mr=True, fix_fc=False, fix_pf=False,
        invs=[], link=True,
    ),
    'guard_fee_chk_core': cfg(
        mode='two_change', extra_conf=False, unconf=False, prio=False, desc=False,
        chain=False, evict=False, rates=(5,),
        fix_mr=False, fix_fc=True, fix_pf=False,
        invs=[], link=True,
    ),
    'guard_prio_fee_core': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=True, desc=False,
        chain=False, evict=False, rates=(18,),
        fix_mr=False, fix_fc=False, fix_pf=True,
        invs=[], link=True,
    ),
    'mut_skip_desc_core': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=False, desc=True,
        chain=False, evict=False, rates=(18,),
        fix_mr=False, fix_fc=False, fix_pf=False,
        mut='skip_desc_check', invs=[], link=True,
    ),
    'mut_allow_unc_core': cfg(
        mode='normal', extra_conf=False, unconf=True, prio=False, desc=False,
        chain=False, evict=False, rates=(60,),
        fix_mr=False, fix_fc=False, fix_pf=False,
        mut='allow_unconf_input', invs=[], link=True,
    ),
    'mut_skip_mine_core': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=False, desc=False,
        chain=True, evict=False, rates=(18,),
        fix_mr=False, fix_fc=False, fix_pf=False,
        mut='skip_mined_check', invs=[], link=True,
    ),
    'mut_no_mm_bf_core': cfg(
        mode='cpfp', extra_conf=False, unconf=False, prio=False, desc=False,
        chain=False, evict=False, rates=(25,),
        fix_mr=False, fix_fc=False, fix_pf=False,
        mut='ignore_miniminer_bump', invs=[], link=True,
    ),
    'mut_keep_chg_core': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=False, desc=False,
        chain=False, evict=False, rates=(32,),
        fix_mr=False, fix_fc=False, fix_pf=False,
        mut='keep_dust_change', invs=[], link=True,
    ),
    'mut_no_pers_core': cfg(
        mode='normal', extra_conf=False, unconf=False, prio=True, desc=False,
        chain=False, evict=True, rates=(18,),
        fix_mr=False, fix_fc=False, fix_pf=False,
        mut='no_persist_replaced', invs=[], link=True,
    ),
}

cfgmeta.run(D, CFGS)
