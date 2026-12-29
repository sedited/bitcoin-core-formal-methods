import sys
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')
INV = ['TypeOK', 'NoOrphans', 'NoConflicts', 'NotConfirmed', 'DepsComplete', 'DepsSound', 'NotOversized',
       'DQEmpty', 'FeesMatch', 'NoFlags', 'RmReorgInputs']

def B(x):
    return 'TRUE' if x else 'FALSE'


def cfg(cluster=6, pool=6, dq=6, ops=4, reorg=1, prio=0, nonfinal=(), drop=(), cal='none', mc='MCClusterMempool',
        extra=(), props=(), spec='Spec', nfat=(0,), fee=False, relay=0, incr=0, den=1, confl=100, nbytes=0,
        trucmax=0, trucchild=1, decay=False, expiry=False, reasons=False, vsize=600, seq=None, allow_no_readd=False):
    return dict(cluster=cluster, pool=pool, dq=dq, ops=ops, reorg=reorg, prio=prio, nonfinal=list(nonfinal),
                drop=list(drop), cal=cal, mc=mc, extra=list(extra), props=list(props), spec=spec,
                nfat=list(nfat), fee=fee, relay=relay, incr=incr, den=den, confl=confl, nbytes=nbytes, trucmax=trucmax,
                trucchild=trucchild, decay=decay, expiry=expiry, reasons=reasons, vsize=vsize,
                seq=dict(seq or {}), allow_no_readd=allow_no_readd)

ROUNDS = {
    'smoke': {
        'smoke_three_ops': cfg(ops=3),
    },
    'cal': {
        'stale_deps': cfg(reorg=2, cal='noupdate', drop=['NoOrphans', 'RmReorgInputs']),
        'reorg_no_trim': cfg(cluster=2, reorg=2, cal='notrim'),
        'failed_readd_desc': cfg(reorg=2, cal='nofailrm'),
        'evicted_desc_kept': cfg(dq=1, reorg=2, cal='noevictrm'),
        'conflict_not_removed': cfg(cal='noconfrm'),
        'conflict_desc_kept': cfg(cal='noconfdesc'),
        'delta_dropped': cfg(prio=2, cal='nodelta'),
        'limit_evicts_any': cfg(pool=2, cal='limitany', drop=['NoOrphans', 'DepsComplete', 'DepsSound']),
        'replaced_kept': cfg(cal='norbfrm'),
        'block_tx_kept': cfg(cal='noblkrm', drop=['NoOrphans', 'NoConflicts']),
        'cluster_unchecked': cfg(cluster=2, cal='noclusterchk', drop=['NoFlags']),
        'deps_unrestricted': cfg(cal='nodeprestrict'),
        'readds_one_tx': cfg(reorg=2, cal='onereadd', drop=['NoOrphans', 'DepsComplete', 'RmReorgInputs']),
        'failed_readd_spenders': cfg(reorg=2, cal='nofailrm', drop=['NoOrphans']),
    },
    'm1': {
        'six_reorg': cfg(),
        'six_reorgs': cfg(reorg=2),
        'six_cluster': cfg(cluster=2, reorg=2),
        'six_small_dpool': cfg(dq=1, reorg=2),
        'six_pool': cfg(pool=2, reorg=2),
        'six_prioritise': cfg(prio=2, reorg=2),
        'six_nonfinal': cfg(nonfinal=[6], reorg=2),
        'six_all_ops4': cfg(cluster=2, pool=3, dq=1, prio=2, nonfinal=[6], reorg=2),
        'six_all_ops5': cfg(cluster=2, pool=3, dq=1, ops=5, prio=1, nonfinal=[6], reorg=2),
        'nine_readd_replaces': cfg(reorg=2, props=['WReAddRbf'], mc='MCClusterMempool2'),
        'six_package_accept': cfg(ops=2, reorg=0, extra=['PkgAccept']),
    },
}
MC2 = 'MCClusterMempool2'
ROUNDS['calpkg'] = {
    'package_spends_conflict': cfg(ops=2, reorg=0, cal='pkgconf', extra=['PkgAccept']),
    'child_without_parent': cfg(ops=1, reorg=0, cal='pkgbug'),
}
MC3 = 'MCClusterMempool3'
ROUNDS['mc3'] = {
    'truc_basic': cfg(ops=2, mc=MC3),
    'truc_readd_replaces': cfg(ops=2, props=['WReAddRbf'], mc=MC3),
    'evicts_truc_sibling': cfg(ops=2, cal='trucsib', mc=MC3),
    'truc_sibling_replace': cfg(ops=2, cal='trucsib', drop=INV, props=['WReAddRbf'], mc=MC3),
}
ROUNDS['wit'] = {
    'full_cluster': cfg(cluster=2, extra=['WFullCluster']),
    'tx_replaced': cfg(props=['WRbf']),
    'package_replaces_tx': cfg(props=['WPkgRbf'], mc=MC2),
    'accept_evicts_limit': cfg(pool=2, props=['WLimitATMP']),
    'block_conflict_removal': cfg(props=['WConnConflict']),
    'dpool_eviction': cfg(dq=1, reorg=2, props=['WEvict']),
    'readd_with_child': cfg(reorg=2, props=['WReAddChild']),
    'readd_fails': cfg(reorg=2, props=['WReAddFail']),
    'readd_keeps_priority': cfg(prio=1, reorg=2, props=['WReAddPrio']),
    'reorg_adds_deps': cfg(reorg=2, props=['WUpdate']),
    'update_trims_pool': cfg(cluster=2, reorg=2, props=['WTrim']),
    'reorg_removes_tx': cfg(nonfinal=[6], reorg=2, props=['WRmReorg']),
    'reorg_keeps_nonfinal': cfg(nonfinal=[6], nfat=[], reorg=2, props=['WRmReorgKeep']),
    'reorg_limit_eviction': cfg(pool=2, reorg=2, props=['WLimitReorg']),
    'gap_step_change': cfg(reorg=2, props=['WGap']),
    'invalidated_block_readd': cfg(reorg=2, props=['WInvReAdd']),
    'reorg_removal_32838': cfg(ops=2, nonfinal=[6], props=['W32838']),
}
ROUNDS['m2'] = {
    'nine_reorg': cfg(cluster=3, pool=4, dq=2, mc=MC2),
    'nine_reorgs': cfg(cluster=3, pool=4, dq=2, reorg=2, mc=MC2),
    'nine_cluster': cfg(cluster=2, pool=4, dq=2, reorg=2, mc=MC2),
    'nine_small_dpool': cfg(cluster=3, pool=4, dq=1, reorg=2, mc=MC2),
    'nine_pool': cfg(cluster=3, pool=3, dq=2, reorg=2, mc=MC2),
    'nine_prioritise': cfg(cluster=3, pool=4, dq=2, prio=1, reorg=2, mc=MC2),
    'nine_all_ops4': cfg(cluster=2, pool=3, dq=2, prio=1, nonfinal=[4], reorg=2, mc=MC2),
    'nine_all_ops5': cfg(cluster=2, pool=3, dq=2, ops=5, prio=1, nonfinal=[4], reorg=2, mc=MC2),
}
FX = {m: m[2:] for m in ['MCRbf', 'MCTrim', 'MCTruc', 'MCDust', 'MCDust2', 'MCPin', 'MCPinTruc']}
FX.update(MCMempoolLink='LK', MCMempoolLink2='LK2', MCMempoolLinkFee='LF', MCMempoolLinkTruc='LT', MCMempoolLinkTrucMax='LTM', MCMempoolRef='Ref',
          MCMempoolLinkTrucPkg='LTP', MCMempoolLinkTrucSib='LTS', MCMempoolLinkReorgCb='LRC',
          MCMempoolLinkBip68Drop='LBD', MCMempoolLinkDeepInv='LDI', MCMempoolLinkBip68Lp='LBL',
          MCClusterMempoolIntent='LI', MCMempoolLinkIntent='LI')
F = dict(fee=True, reorg=0, ops=3)
FR = dict(F, relay=1, incr=1, den=2)
ROUNDS['fee'] = {
    'rbf_rules': cfg(confl=1, props=['RbfNoWorse', 'RelayPaid', 'ConflictCap'], mc='MCRbf', **FR),
    'lower_absolute_fee': cfg(confl=1, cal='norule3', props=['RbfNoWorse', 'RelayPaid'], mc='MCRbf', **FR),
    'relay_package_fee': cfg(extra=['MinRelayMet', 'PkgFeeAccept'], mc='MCTrim', **FR),
    'pool_trim': cfg(pool=2, extra=['MinFeeMet'], props=['TrimOrder', 'MinFeeRises'], mc='MCTrim', **dict(FR, ops=4)),
    'byte_trim': cfg(nbytes=3, extra=['MinFeeMet'], props=['TrimOrder', 'MinFeeRises'], mc='MCTrim', **dict(FR, ops=4)),
    'min_fee_decay': cfg(pool=2, decay=True, extra=['MinFeeMet'], props=['TrimOrder', 'MinFeeRises'], mc='MCTrim', **dict(FR, ops=4)),
    'truc_rules': cfg(extra=['TrucOK'], props=['RbfNoWorse'], mc='MCTruc', **F),
    'ephemeral_dust': cfg(extra=['DustOK'], mc='MCDust', **FR),
    'ephemeral_dust_reorg': cfg(extra=['ReAddFree'], mc='MCDust', **dict(FR, reorg=1)),
    'pin_free_large': cfg(extra=['PinFreeBig'], mc='MCPin', **F),
    'truc_fees': cfg(ops=2, mc=MC3, fee=True),
    'old_floor_dust': cfg(cal='m3old', extra=['MinRelayMet'], mc='MCDust2', **FR),
    'intent_truc_dust_reorg': cfg(pool=4, prio=1, nonfinal=[4], nfat=[0],
                                  extra=['ReorgFinalOK', 'MempoolBoundOK', 'NoDepCycle', 'ReorgValidKept'],
                                  mc='MCClusterMempoolIntent', **dict(FR, reorg=1)),
    'intent_truc_dust_fee': cfg(pool=2, prio=0, confl=1, nonfinal=[4], nfat=[0],
                                extra=['ReorgFinalOK', 'MempoolBoundOK', 'NoDepCycle', 'MinFeeMet'],
                                props=['TrimOrder', 'MinFeeRises', 'RbfNoWorse', 'RelayPaid', 'ConflictCap'],
                                mc='MCClusterMempoolIntent', **dict(FR, reorg=1)),
}
ROUNDS['calfee'] = {
    'rbf_without_fees': cfg(props=['RbfNoWorse'], mc='MCRbf', **dict(F, fee=False)),
    'no_diagram': cfg(cal='nodiagram', props=['RbfNoWorse'], mc='MCRbf', **F),
    'old_rbf_rules': cfg(cal='rbfold', props=['RbfNoWorse'], mc='MCRbf', **F),
    'no_incremental_fee': cfg(cal='norule4', props=['RelayPaid'], mc='MCRbf', **FR),
    'conflict_cap_unchecked': cfg(confl=1, cal='noconfcap', props=['ConflictCap'], mc='MCRbf', **FR),
    'min_relay_unchecked': cfg(cal='nominrelay', extra=['MinRelayMet'], mc='MCTrim', **FR),
    'old_floor': cfg(cal='m3old', extra=['PkgFeeAccept'], mc='MCTrim', **FR),
    'trim_best': cfg(pool=2, cal='trimtop', props=['TrimOrder'], mc='MCTrim', **dict(FR, ops=4)),
    'min_fee_unchecked': cfg(pool=2, cal='nominfee', extra=['MinFeeMet'], mc='MCTrim', **dict(FR, ops=4)),
    'trim_keeps_minfee': cfg(pool=2, cal='nominbump', props=['MinFeeRises'], mc='MCTrim', **dict(FR, ops=4)),
    'trim_evicts_any': cfg(pool=2, cal='trimany', props=['MinFeeRises'], mc='MCTrim', **dict(FR, ops=4)),
    'truc_off': cfg(cal='notruc', extra=['TrucOK'], mc='MCTruc', **F),
    'unspent_dust_allowed': cfg(cal='noeph', extra=['DustOK'], mc='MCDust', **FR),
    'readd_dust_unchecked': cfg(cal='m2old', extra=['ReAddFree'], mc='MCDust', **dict(FR, reorg=1)),
    'old_rbf_pinning': cfg(confl=1, cal='rbfold', extra=['PinFreeBig'], mc='MCPin', **F),
    'truc_sibling_fees': cfg(ops=2, cal='trucsib', mc=MC3, fee=True),
}
ROUNDS['witfee'] = {
    'truc_reorg_broken': cfg(extra=['TrucOK'], mc='MCTruc', **dict(F, reorg=1)),
    'dust_rbf_broken': cfg(extra=['DustOK'], mc='MCDust2', **FR),
    'pinning_possible': cfg(extra=['PinFree'], mc='MCPin', **F),
    'truc_pinning_possible': cfg(extra=['PinFree'], mc='MCPinTruc', **F),
    'relay_rbf_broken': cfg(extra=['MinRelayMet'], mc='MCDust2', **FR),
    'dust_reorg_broken': cfg(extra=['DustOK'], mc='MCDust', **dict(FR, reorg=1)),
    'rise_without_eviction': cfg(pool=2, props=['WTrimNew'], mc='MCTrim', **dict(FR, ops=4)),
}
LK = dict(mc='MCMempoolLink', spec='LinkSpec', fee=True, relay=1, incr=1, den=2)
LK2 = dict(LK, mc='MCMempoolLink2', pool=9)
LF = dict(mc='MCMempoolLinkFee', spec='LinkSpec', fee=True, reorg=0, ops=4, relay=1, incr=1, den=2)
LT = dict(LF, mc='MCMempoolLinkTruc', pool=7)
LTM = dict(LF, mc='MCMempoolLinkTrucMax', ops=3)
ROUNDS['ref'] = {
    'refines_core': cfg(ops=3, reorg=1, prio=1, expiry=True, mc='MCMempoolRef',
                           drop=INV, extra=['RefTypeOK', 'RefNoConflicts', 'RefDepsComplete', 'RefDepsSound', 'RefHelpers'],
                           props=['RefSpec']),
    'refines_fee_policy': cfg(ops=3, reorg=0, fee=True, relay=1, incr=1, den=2, nbytes=3, decay=True, expiry=True,
                          trucmax=16, mc='MCMempoolRef',
                          drop=INV, extra=['RefTypeOK', 'RefNoConflicts', 'RefDepsComplete', 'RefDepsSound', 'RefTrucOK', 'RefHelpers'],
                          props=['RefSpec']),
}
ROUNDS['link'] = {
    'six_reorg_core': cfg(**LK),
    'six_reorgs_core': cfg(reorg=2, **LK),
    'six_cluster_core': cfg(cluster=2, reorg=2, **LK),
    'six_pool_core': cfg(nbytes=2, reorg=2, **LK),
    'six_prioritise_core': cfg(prio=1, **LK),
    'six_nonfinal_core': cfg(nonfinal=[6], reorg=2, **LK),
    'nine_reorg_core': cfg(cluster=3, **LK2),
    'nine_reorgs_core': cfg(cluster=3, reorg=2, **LK2),
    'nine_cluster_core': cfg(cluster=2, reorg=2, **LK2),
    'delta_dropped_core': cfg(prio=1, reorg=2, cal='nodelta', **LK),
    'stale_deps_core': cfg(reorg=2, cal='noupdate', **LK),
    'replaced_kept_core': cfg(cal='norbfrm', **LK),
    'six_reorgs_expiry': cfg(reorg=2, expiry=True, **LK),
    'six_pool_expiry': cfg(nbytes=2, reorg=2, expiry=True, **LK),
    'fee_basic': cfg(**LF),
    'fee_pool_limit': cfg(nbytes=3, **LF),
    'fee_decay': cfg(nbytes=2, decay=True, **LF),
    'fee_byte_limit': cfg(nbytes=2, **LF),
    'fee_reorg': cfg(**dict(LF, reorg=1)),
    'fee_prioritise': cfg(prio=1, **dict(LF, ops=3)),
    'truc_policy_basic': cfg(**LT),
    'truc_policy_reorg': cfg(**dict(LT, reorg=1)),
    'no_diagram_core': cfg(cal='nodiagram', **LF),
    'trim_best_core': cfg(nbytes=3, cal='trimtop', **LF),
    'old_floor_core': cfg(cal='m3old', **LF),
    'decay_without_block': cfg(nbytes=2, decay=True, cal='nodecayfblk', **LF),
    'byte_trim_best': cfg(nbytes=2, cal='trimtop', **LF),
    'bytes_keep_minfee': cfg(nbytes=2, cal='nominbump', **LF),
    'bytes_minfee_unchecked': cfg(nbytes=2, cal='nominfee', **LF),
    'truc_off_core': cfg(cal='notruc', **LT),
    'fee_expiry': cfg(expiry=True, **dict(LF, ops=3)),
    'expiry_keeps_desc': cfg(expiry=True, cal='expiry_nodesc', **dict(LF, ops=3)),
    'truc_policy_cap': cfg(trucmax=16, **LTM),
    'truc_cap_off': cfg(trucmax=0, **LTM),
    'fee_removal_reasons': cfg(nbytes=2, expiry=True, reasons=True, **dict(LF, ops=3)),
    'wrong_removal_reason': cfg(nbytes=2, expiry=True, reasons=True, cal='badreason', **dict(LF, ops=3)),
    'truc_pkg_checks': cfg(mc='MCMempoolLinkTrucPkg', spec='LinkSpec', pool=12, ops=2, reorg=0, fee=True, relay=1, incr=1, den=2, vsize=1000),
    'truc_sib_reorg': cfg(mc='MCMempoolLinkTrucSib', spec='LinkSpec', pool=4, ops=4, reorg=1, fee=True, relay=1, incr=1, den=2),
    'reorg_cb_bip68': cfg(mc='MCMempoolLinkReorgCb', spec='LinkSpec', pool=4, ops=3, reorg=1, nonfinal=[2, 4], nfat=[0], fee=True, relay=1, incr=1, den=2, seq={2: 1}),
    'reorg_bip68_drop': cfg(mc='MCMempoolLinkBip68Drop', spec='LinkSpec', pool=2, ops=3, reorg=1, nonfinal=[2], nfat=[0, 1, 3], fee=True, relay=1, incr=1, den=2, seq={2: 2}),
    'reorg_bip68_valid_lp': cfg(mc='MCMempoolLinkBip68Lp', spec='LinkSpec', pool=1, ops=2, reorg=1, nonfinal=[1], nfat=[0], fee=True, relay=1, incr=1, den=2, seq={1: 102}),
    'reorg_deep_inv_chk': cfg(mc='MCMempoolLinkDeepInv', spec='LinkSpec', pool=2, ops=1, reorg=1, prio=2, fee=True, relay=1, incr=1, den=2, allow_no_readd=True),
    'intent_truc_dust_link': cfg(mc='MCMempoolLinkIntent', spec='LinkSpec', pool=4, ops=3, reorg=1, prio=1, nonfinal=[4], nfat=[0], fee=True, relay=1, incr=1, den=2),
}

MAX = {
    'byte_trim': 'MaxMempoolTx,MaxMempoolSize,MaxClusterTx,MaxClusterCount',
    'rbf_rules': 'MaxRbfConflictClusters,MaxClusterCount',
    'six_cluster': 'MaxReorgOversizedTxs,MaxClusterCount',
}

if __name__ == '__main__':
    if sys.argv[1:2] == ['--max']:
        print(MAX[sys.argv[2]])
        sys.exit(0)
    want = sys.argv[1:] or list(ROUNDS)
    names = []
    for rnd, cfgs in ROUNDS.items():
        for name, c in cfgs.items():
            x = FX.get(c['mc'], 'MC')
            consts = [
                'Txs <- TxsMC', 'In <- InMC', 'Out <- OutMC', 'Genesis <- GenesisMC',
                'Blocks <- BlocksMC', 'Par <- ParMC', 'BTx <- BTxMC', 'Packages <- PackagesMC',
                'NonFinal = {' + ', '.join(map(str, c['nonfinal'])) + '}',
                'NonFinalAt = {' + ', '.join(map(str, c['nfat'])) + '}',
                f'MaxCluster = {c["cluster"]}', f'MaxPool = {c["pool"]}', f'MaxDQ = {c["dq"]}',
                f'MaxOps = {c["ops"]}', f'MaxReorg = {c["reorg"]}', f'MaxPrio = {c["prio"]}', f'Cal = "{c["cal"]}"',
                f'Fee <- Fee{x}', f'Size <- Size{x}', f'Truc <- Truc{x}', f'Dust <- Dust{x}', f'Rank <- Rank{x}',
                f'FeeMode = {B(c["fee"])}', f'MinRelay = {c["relay"]}', f'Incr = {c["incr"]}', f'RateDen = {c["den"]}',
                f'MaxConfl = {c["confl"]}', f'MaxBytes = {c["nbytes"]}', f'TrucMax = {c["trucmax"]}',
                f'TrucChildMax = {c["trucchild"]}', f'Decay = {B(c["decay"])}', f'ExpiryOn = {B(c["expiry"])}',
            ]
            if c['spec'] == 'LinkSpec':
                consts += [f'TrackReasons = {B(c["reasons"])}', f'AllowNoReadd = {B(c["allow_no_readd"])}']
            invs = [] if c['spec'] == 'LinkSpec' else [i for i in INV + c['extra'] if i not in c['drop'] and i != 'TypeOK']
            txt = cfgmeta.fmt_cfg(c['spec'], consts, invs, c['props'], indent='    ')
            p = D + name + '.cfg'
            old = None
            if os.path.exists(p):
                with open(p) as rf:
                    old = rf.read()
            if old != txt:
                with open(p, 'w') as f:
                    f.write(txt)
            if rnd in want:
                names.append(f'{c["mc"]}:{name}')
    print(' '.join(names))
    ALL = {n: c for r in ROUNDS.values() for n, c in r.items()}
    cfgmeta.write(D, kind={'truc_sibling_replace': 'mutant', 'lower_absolute_fee': 'equivalent', 'old_floor_dust': 'equivalent',
                           'fee_basic': 'link_cal', 'fee_decay': 'link_cal', 'fee_byte_limit': 'link_cal',
                           'six_prioritise_core': 'link_cal', 'nine_readd_replaces': 'unreachable', 'truc_readd_replaces': 'unreachable'},
                  mut=dict({n: c['cal'] for n, c in ALL.items() if c['cal'] != 'none'},
                              rbf_without_fees='FeeMode=FALSE', truc_cap_off='TrucMax=0'),
                  witness={n: c['extra'] + c['props'] for r in ('wit', 'witfee') for n, c in ROUNDS[r].items()},
                  module={n: c['mc'] for n, c in ALL.items()})
