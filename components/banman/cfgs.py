import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'DiskMatchesClean',
    'ActiveBanOnDisk',
    'DirtyHasExpiredOnDisk',
    'BannedViewConsistent',
    'BloomEmptyAtZero',
    'ExpiryMonotone',
    'UnbanExact',
    'ClearPreservesDisc',
    'ReloadResetsDisc',
]


def cfg(n=2, has_subnet=1, default_ban=2, maxt=4, gen_cap=0, bloom_only=False, mut='none', invs=SAFE, mod='BanMan', props=()):
    defs = dict(
        N=n,
        HasSubnet=has_subnet,
        DefaultBan=default_ban,
        MaxT=maxt,
        GenCap=gen_cap,
        BloomOnly='TRUE' if bloom_only else 'FALSE',
        Mut='"%s"' % mut,
    )
    return dict(defs=defs, invs=invs, mod=mod, props=list(props))


CFGS = {
    'ip_expiry': cfg(n=2, has_subnet=0, default_ban=2, maxt=4),
    'subnet_bans': cfg(n=2, has_subnet=1, default_ban=2, maxt=4),
    'three_ips_subnet': cfg(n=3, has_subnet=1, default_ban=2, maxt=3),
    'filter_rollover': cfg(n=2, has_subnet=0, default_ban=2, maxt=1, gen_cap=2, bloom_only=True),
    'dedup_discourage': cfg(n=4, has_subnet=0, default_ban=2, maxt=1, gen_cap=1, bloom_only=True, mut='dedup_discourage', invs=SAFE + ['NoSingleIpFlush']),
    'reban_shortens': cfg(n=1, has_subnet=0, default_ban=2, maxt=3, mut='shorten_ban'),
    'expiry_banned': cfg(n=1, has_subnet=0, default_ban=2, maxt=4, mut='isbanned_le'),
    'early_sweep': cfg(n=1, has_subnet=0, default_ban=2, maxt=4, mut='sweep_ge'),
    'wipes_discouraged': cfg(n=1, has_subnet=0, default_ban=2, maxt=3, mut='clear_discouraged'),
    'unban_subnet': cfg(n=2, has_subnet=1, default_ban=2, maxt=3, mut='unban_subnet'),
    'discourage_persists': cfg(n=1, has_subnet=0, default_ban=2, maxt=3, mut='persist_discouraged'),
    'banned_via_subnet': cfg(n=2, has_subnet=1, default_ban=2, maxt=3, invs=['WNoSubnetOnlyBan']),
    'ban_lapses': cfg(n=2, has_subnet=0, default_ban=2, maxt=4, invs=['WNoExpiryBoundary']),
    'address_discouraged': cfg(n=2, has_subnet=0, default_ban=2, maxt=3, invs=['WNoDiscouraged']),
    'ip_flushes_filter': cfg(n=2, has_subnet=0, default_ban=2, maxt=1, gen_cap=2, bloom_only=True, invs=['NoSingleIpFlush']),
    'ip_expiry_core': cfg(n=1, has_subnet=0, default_ban=2, maxt=4, invs=[]),
    'subnet_bans_core': cfg(n=2, has_subnet=1, default_ban=2, maxt=3, invs=[]),
    'filter_rollover_core': cfg(n=2, has_subnet=0, default_ban=2, maxt=1, gen_cap=2, bloom_only=True, invs=[]),
    'reban_shortens_core': cfg(n=1, has_subnet=0, default_ban=2, maxt=3, mut='shorten_ban', invs=[]),
    'expiry_banned_core': cfg(n=1, has_subnet=0, default_ban=2, maxt=4, mut='isbanned_le', invs=[]),
    'early_sweep_core': cfg(n=1, has_subnet=0, default_ban=2, maxt=4, mut='sweep_ge', invs=[]),
    'wipes_discouraged_core': cfg(n=1, has_subnet=0, default_ban=2, maxt=3, mut='clear_discouraged', invs=[]),
    'unban_subnet_core': cfg(n=2, has_subnet=1, default_ban=2, maxt=3, mut='unban_subnet', invs=[]),
    'discourage_persists_core': cfg(n=1, has_subnet=0, default_ban=2, maxt=3, mut='persist_discouraged', invs=[]),
    'dedup_discourage_core': cfg(n=2, has_subnet=0, default_ban=2, maxt=1, gen_cap=2, bloom_only=True, mut='dedup_discourage', invs=[]),
    'filter_two_generations': cfg(n=2, has_subnet=0, default_ban=2, maxt=1, gen_cap=2, bloom_only=True, mut='two_gen', invs=[]),
    'refines_two_ips': cfg(n=2, has_subnet=0, default_ban=2, maxt=4,
                           invs=['RefTypeOK', 'RefHelpers'], mod='BanManRef', props=['RefSpec']),
    'refines_subnet': cfg(n=2, has_subnet=1, default_ban=2, maxt=3,
                            invs=['RefTypeOK', 'RefHelpers'], mod='BanManRef', props=['RefSpec']),
    'refines_filter': cfg(n=2, has_subnet=0, default_ban=2, maxt=1, gen_cap=2, bloom_only=True,
                           invs=['RefTypeOK', 'RefHelpers'], mod='BanManRef', props=['RefSpec']),
}

LINK = cfgmeta.link_rows(D)


def emit(name, c):
    is_link = name in LINK
    extra = []
    if is_link:
        n = c['defs']['N']
        acts = ['ClearBanned', 'GetBanned', 'DumpBanlist', 'Reload', 'ReloadAfterTick', 'Tick']
        for s in range(1, n + c['defs']['HasSubnet'] + 1):
            extra.extend([
                'BanDefault_%d == TRUE /\\ BanDefault(%d)' % (s, s),
                'BanRel_%d_1 == ~BloomOnly /\\ BanAction(%d, 1, FALSE)' % (s, s),
                'BanRel_%d_2 == ~BloomOnly /\\ BanAction(%d, 2, FALSE)' % (s, s),
                'BanAbs_%d_1 == ~BloomOnly /\\ BanAction(%d, 1, TRUE)' % (s, s),
                'BanAbs_%d_2 == ~BloomOnly /\\ BanAction(%d, 2, TRUE)' % (s, s),
                'UnbanSub_%d == TRUE /\\ UnbanSub(%d)' % (s, s),
            ])
            acts.extend(['BanDefault_%d' % s, 'BanRel_%d_1' % s, 'BanRel_%d_2' % s, 'BanAbs_%d_1' % s, 'BanAbs_%d_2' % s, 'UnbanSub_%d' % s])
        for a in range(1, n + 1):
            extra.append('Discourage_%d == TRUE /\\ Discourage(%d)' % (a, a))
            acts.append('Discourage_%d' % a)
        extra = cfgmeta.link_tla(acts, extra)
    cfgmeta.emit_mc(D, name, c['mod'], c['defs'], 'LinkSpec' if is_link else 'Spec', c['invs'], c.get('props', ()), extra)


cfgmeta.run(D, CFGS, emit, kind={'dedup_discourage_core': 'fix_cal'},
            witness={'ip_flushes_filter': 'NoSingleIpFlush'}, mut={'dedup_discourage': ''},
            fix={'dedup_discourage': CFGS['dedup_discourage']['defs']['Mut'].strip('"')})
