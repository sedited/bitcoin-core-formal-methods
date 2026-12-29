import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'PermittedTransitionInv',
    'NonRetargetStable',
    'NoRetargetStable',
    'MinDiffRule',
    'RetargetBound',
    'VBMonotonic',
    'VBPeriodConstant',
    'VBMinActRespected',
    'VBAlwaysNever',
    'VBSinceAligned',
    'DeployActiveAtMatchesPrev',
]

def tset(xs):
    return '{' + ', '.join(str(x) for x in xs) + '}'

def bstr(b):
    return 'TRUE' if b else 'FALSE'

def cfg(
    interval=2,
    spacing=4,
    pow_limit=512,
    init_bits=64,
    min_diff=False,
    no_retarget=False,
    bip94=False,
    vb_period=2,
    vb_threshold=2,
    vb_start=4,
    vb_timeout=16,
    vb_minact=0,
    steps=(1, 4, 40),
    use_sig=False,
    max_h=5,
    mut='none',
    invs=SAFE,
    props=(),
):
    defs = dict(
        Interval=interval,
        TargetSpacing=spacing,
        PowLimit=pow_limit,
        InitBits=init_bits,
        AllowMinDiff=bstr(min_diff),
        NoRetarget=bstr(no_retarget),
        EnforceBIP94=bstr(bip94),
        VBPeriod=vb_period,
        VBThreshold=vb_threshold,
        VBStart=vb_start,
        VBTimeout=vb_timeout,
        VBMinAct=vb_minact,
        TimeSteps=tset(steps),
        UseSig=bstr(use_sig),
        MaxH=max_h,
        Mut='"%s"' % mut,
    )
    return dict(defs=defs, invs=invs, props=list(props))

CFGS = {
    'retarget_periods': cfg(steps=(1, 4, 40), max_h=6, props=['ComponentSteps']),
    'retarget_compact': cfg(pow_limit=67108863, init_bits=36984440, steps=(1, 4, 40), max_h=6, props=['ComponentSteps']),
    'mindiff_compact': cfg(interval=3, min_diff=True, bip94=True, pow_limit=40000001, init_bits=36984440, steps=(2, 10), max_h=6, props=['ComponentSteps']),
    'min_difficulty': cfg(interval=3, min_diff=True, steps=(2, 10), max_h=6, props=['ComponentSteps']),
    'timewarp_testnet4': cfg(interval=3, min_diff=True, bip94=True, steps=(2, 10), max_h=6, props=['ComponentSteps']),
    'no_retargeting': cfg(no_retarget=True, steps=(1, 20), max_h=5, props=['ComponentSteps']),
    'vb_signalling': cfg(steps=(8,), use_sig=True, vb_start=4, vb_timeout=24, vb_minact=8, max_h=9, props=['ComponentSteps']),
    'vb_period1': cfg(steps=(4,), use_sig=True, vb_period=1, vb_threshold=1, vb_start=0, vb_timeout=12, vb_minact=3, max_h=4, props=['ComponentSteps']),
    'vb_always': cfg(steps=(4,), use_sig=False, vb_start=-1, vb_timeout=20, max_h=4, props=['ComponentSteps']),
    'vb_never': cfg(steps=(4,), use_sig=False, vb_start=-2, vb_timeout=20, max_h=4, props=['ComponentSteps']),
    'deploy_status': cfg(steps=(4,), use_sig=True, vb_start=0, vb_timeout=16, vb_minact=0, max_h=7, props=['ComponentSteps']),
    'unfloored_timespan': cfg(steps=(1, 4), max_h=3, mut='no_clamp_low'),
    'uncapped_timespan': cfg(steps=(4, 40), max_h=3, mut='no_clamp_high'),
    'no_walkback': cfg(interval=3, min_diff=True, steps=(2, 10), max_h=4, mut='no_mindiff_walkback'),
    'no_timewarp': cfg(interval=3, min_diff=True, bip94=True, steps=(2, 10), max_h=4, mut='no_bip94'),
    'early_activation': cfg(steps=(4,), use_sig=True, vb_start=0, vb_timeout=20, vb_minact=8, max_h=6, mut='vb_ignore_minact'),
    'deploy_active_at_self': cfg(steps=(4,), use_sig=True, vb_start=0, vb_timeout=16, vb_minact=0, max_h=6, mut='deploy_active_at_self'),
    'vb_wrong_since': cfg(steps=(4,), use_sig=False, vb_start=0, vb_timeout=16, max_h=3, mut='vb_wrong_since'),
    'difficulty_rises': cfg(steps=(4, 20), max_h=3, invs=['WNoRetargetUp']),
    'difficulty_drops': cfg(steps=(1, 4), max_h=3, invs=['WNoRetargetDown']),
    'deployment_activates': cfg(steps=(4,), use_sig=True, vb_start=0, vb_timeout=20, max_h=6, invs=['WNoActive']),
    'deployment_fails': cfg(steps=(8,), use_sig=False, vb_start=4, vb_timeout=16, max_h=5, invs=['WNoFailed']),
    'retarget_periods_core': cfg(steps=(1, 4, 16, 40), max_h=5, invs=[]),
    'retarget_compact_core': cfg(pow_limit=67108863, init_bits=36984440, steps=(1, 4, 16, 40), max_h=5, invs=[]),
    'mindiff_compact_core': cfg(interval=3, min_diff=True, bip94=True, pow_limit=40000001, init_bits=36984440, steps=(2, 10), max_h=5, invs=[]),
    'perm_no_round_core': cfg(pow_limit=67108863, init_bits=36984440, steps=(1, 4), max_h=3, mut='perm_no_round', invs=[]),
    'min_difficulty_core': cfg(interval=3, min_diff=True, steps=(2, 10), max_h=5, invs=[]),
    'timewarp_testnet4_core': cfg(interval=3, min_diff=True, bip94=True, steps=(2, 10), max_h=5, invs=[]),
    'no_retargeting_core': cfg(no_retarget=True, steps=(1, 20), max_h=4, invs=[]),
    'vb_signalling_core': cfg(steps=(8,), use_sig=True, vb_start=4, vb_timeout=24, vb_minact=8, max_h=9, invs=[]),
    'vb_period1_core': cfg(steps=(4,), use_sig=True, vb_period=1, vb_threshold=1, vb_start=0, vb_timeout=8, vb_minact=3, max_h=4, invs=[]),
    'vb_always_core': cfg(steps=(4,), use_sig=False, vb_start=-1, vb_timeout=20, max_h=4, invs=[]),
    'vb_never_core': cfg(steps=(4,), use_sig=False, vb_start=-2, vb_timeout=20, max_h=4, invs=[]),
    'deploy_status_core': cfg(steps=(4,), use_sig=True, vb_start=0, vb_timeout=16, vb_minact=0, max_h=7, invs=[]),
    'unfloored_timespan_core': cfg(steps=(1, 4), max_h=3, mut='no_clamp_low', invs=[]),
    'uncapped_timespan_core': cfg(steps=(4, 40), max_h=3, mut='no_clamp_high', invs=[]),
    'no_walkback_core': cfg(interval=3, min_diff=True, steps=(2, 10), max_h=4, mut='no_mindiff_walkback', invs=[]),
    'no_timewarp_core': cfg(interval=3, min_diff=True, bip94=True, steps=(2, 10), max_h=4, mut='no_bip94', invs=[]),
    'permitted_no_upper': cfg(steps=(4, 16), max_h=3, mut='perm_no_upper', invs=[]),
    'permitted_no_lower': cfg(steps=(4, 16), max_h=3, mut='perm_no_lower', invs=[]),
    'permitted_any_bits': cfg(steps=(4,), max_h=2, mut='perm_allow_nonretarget', invs=[]),
    'timeout_before_lockin': cfg(steps=(8,), use_sig=True, vb_start=4, vb_timeout=16, max_h=5, mut='vb_timeout_before_lockin', invs=[]),
    'early_activation_core': cfg(steps=(4,), use_sig=True, vb_start=0, vb_timeout=20, vb_minact=8, max_h=6, mut='vb_ignore_minact', invs=[]),
    'starts_after_start': cfg(steps=(4,), use_sig=False, vb_start=4, vb_timeout=20, max_h=4, mut='vb_strict_gt', invs=[]),
    'deploy_active_self_core': cfg(steps=(4,), use_sig=True, vb_start=0, vb_timeout=16, vb_minact=0, max_h=6, mut='deploy_active_at_self', invs=[]),
    'vb_wrong_since_core': cfg(steps=(4,), use_sig=False, vb_start=0, vb_timeout=16, max_h=3, mut='vb_wrong_since', invs=[]),
}

cfgmeta.run(D, CFGS, mod='Pow')
