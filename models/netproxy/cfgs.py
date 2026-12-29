import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'OnlynetNoEscape',
    'ProxyNoDirectSocketLeak',
    'ProxyNoDirectDNSLeak',
    'PrivacyNetsRequireProxy',
    'InitRejectsImpossibleOnlynet',
    'InvalidConfigNeverDials',
    'PerNetProxyConsistent',
]

ALL_ONLYNET = (
    '{{}, {"ipv4"}, {"ipv6"}, {"onion"}, {"i2p"}, {"cjdns"}, '
    '{"ipv4", "ipv6"}, {"onion", "i2p"}, {"ipv4", "onion"}}'
)
CORE_ONLYNET = '{{}, {"ipv4"}, {"onion"}, {"i2p"}, {"cjdns"}, {"onion", "i2p"}}'
ALL_PROXY = '{"none", "all", "ipv4", "ipv6", "onion", "cjdns", "i2p"}'
GLOBAL_PROXY = '{"none", "all"}'

def cfg(onlynet=CORE_ONLYNET, proxy=GLOBAL_PROXY, onion='{"default", "custom", "disabled"}',
        listenonion='{FALSE}', i2p='{FALSE, TRUE}', cjdns='{FALSE, TRUE}', dns='{FALSE, TRUE}',
        dseed='{"auto", "off", "on"}', shapes='{"bracketed", "bare", "open_only", "close_only"}', mut='none', invs=SAFE):
    defs = dict(
        OnlynetModes=onlynet,
        ProxyModes=proxy,
        OnionModes=onion,
        ListenOnionModes=listenonion,
        I2PModes=i2p,
        CjdnsModes=cjdns,
        DnsModes=dns,
        DnsseedModes=dseed,
        SubnetShapes=shapes,
        Mut='"%s"' % mut,
    )
    return dict(defs=defs, invs=invs)

CFGS = {
    'all_option_combinations': cfg(onlynet=ALL_ONLYNET, proxy=ALL_PROXY, listenonion='{FALSE, TRUE}'),
    'onlynet_bypass_outbound': cfg(onlynet='{{"onion"}}', proxy='{"all"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{TRUE}', dseed='{"auto"}', mut='onlynet_bypass_outbound'),
    'feeler_ignores_onlynet': cfg(onlynet='{{"onion"}}', proxy='{"all"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{TRUE}', dseed='{"auto"}', mut='feeler_ignores_onlynet'),
    'proxy_bypass_direct': cfg(onlynet='{{}}', proxy='{"all"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{TRUE}', dseed='{"auto"}', mut='proxy_bypass_direct'),
    'manual_bypass_proxy': cfg(onlynet='{{}}', proxy='{"all"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{TRUE}', dseed='{"auto"}', mut='manual_bypass_proxy'),
    'dns_leak_proxy': cfg(onlynet='{{}}', proxy='{"all"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{TRUE}', dseed='{"auto"}', mut='dns_leak_with_proxy'),
    'dns_leak_dns0': cfg(onlynet='{{}}', proxy='{"none"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{FALSE}', dseed='{"off"}', mut='dns_leak_with_dns0'),
    'dnsseed_ignores_proxy': cfg(onlynet='{{}}', proxy='{"all"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{TRUE}', dseed='{"on"}', mut='dnsseed_ignores_proxy'),
    'subnet_allows_dns': cfg(onlynet='{{}}', proxy='{"none"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{TRUE}', dseed='{"off"}', mut='subnet_allows_dns'),
    'per_net_proxy_sets_all': cfg(onlynet='{{}}', proxy='{"cjdns"}', onion='{"default"}', i2p='{FALSE}', cjdns='{TRUE}', dns='{FALSE}', dseed='{"off"}', mut='per_net_proxy_sets_all'),
    'onion_via_proxy': cfg(onlynet='{{"onion"}}', proxy='{"all"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{FALSE}', dseed='{"auto"}', invs=['WNoOnionOnlyProxy']),
    'ipv4_global_proxy': cfg(onlynet='{{}}', proxy='{"all"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{TRUE}', dseed='{"off"}', invs=['WNoGlobalProxyHost']),
    'i2p_via_proxy': cfg(onlynet='{{"i2p"}}', proxy='{"none"}', onion='{"default"}', i2p='{TRUE}', cjdns='{FALSE}', dns='{FALSE}', dseed='{"auto"}', invs=['WNoI2POnly']),
    'cjdns_direct_dial': cfg(onlynet='{{}}', proxy='{"all"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{FALSE}', dseed='{"off"}', invs=['WNoCjdnsFlip']),
    'cjdns_via_proxy': cfg(onlynet='{{"cjdns"}}', proxy='{"all"}', onion='{"default"}', i2p='{FALSE}', cjdns='{TRUE}', dns='{FALSE}', dseed='{"auto"}', invs=['WNoCjdnsOnlyProxy']),
    'cjdns_per_net_proxy': cfg(onlynet='{{"cjdns"}}', proxy='{"cjdns"}', onion='{"default"}', i2p='{FALSE}', cjdns='{TRUE}', dns='{FALSE}', dseed='{"auto"}', invs=['WNoCjdnsPerNetProxy']),
    'onion_listenonion_valid': cfg(onlynet='{{"onion"}}', proxy='{"none"}', onion='{"default"}', listenonion='{TRUE}', i2p='{FALSE}', cjdns='{FALSE}', dns='{FALSE}', dseed='{"auto"}', invs=['WNoListenOnionOnlynet']),
    'option_matrix': cfg(onlynet=CORE_ONLYNET, proxy=GLOBAL_PROXY, onion='{"default", "custom", "disabled"}', i2p='{FALSE, TRUE}', cjdns='{FALSE, TRUE}', dns='{FALSE, TRUE}', dseed='{"auto", "off"}', invs=[]),
    'per_net_proxy_matrix': cfg(onlynet='{{}, {"ipv4"}, {"onion"}, {"cjdns"}}', proxy=ALL_PROXY, onion='{"default", "disabled"}', listenonion='{FALSE, TRUE}', i2p='{FALSE}', cjdns='{TRUE}', dns='{TRUE}', dseed='{"auto"}', invs=[]),
    'dnsseed_on_matrix': cfg(onlynet=CORE_ONLYNET, proxy=GLOBAL_PROXY, onion='{"default"}', i2p='{FALSE, TRUE}', cjdns='{FALSE, TRUE}', dns='{TRUE}', dseed='{"on"}', invs=[]),
    'onlynet_bypass_core': cfg(onlynet='{{"onion"}}', proxy='{"all"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{TRUE}', dseed='{"auto"}', mut='onlynet_bypass_outbound', invs=[]),
    'feeler_onlynet_core': cfg(onlynet='{{"onion"}}', proxy='{"all"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{TRUE}', dseed='{"auto"}', mut='feeler_ignores_onlynet', invs=[]),
    'proxy_bypass_core': cfg(onlynet='{{}}', proxy='{"all"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{TRUE}', dseed='{"auto"}', mut='proxy_bypass_direct', invs=[]),
    'manual_bypass_core': cfg(onlynet='{{}}', proxy='{"all"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{TRUE}', dseed='{"auto"}', mut='manual_bypass_proxy', invs=[]),
    'leak_proxy_core': cfg(onlynet='{{}}', proxy='{"all"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{TRUE}', dseed='{"auto"}', mut='dns_leak_with_proxy', invs=[]),
    'leak_dns0_core': cfg(onlynet='{{}}', proxy='{"none"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{FALSE}', dseed='{"off"}', mut='dns_leak_with_dns0', invs=[]),
    'dnsseed_proxy_core': cfg(onlynet='{{}}', proxy='{"all"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{TRUE}', dseed='{"on"}', mut='dnsseed_ignores_proxy', invs=[]),
    'subnet_dns_core': cfg(onlynet='{{}}', proxy='{"none"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{TRUE}', dseed='{"off"}', mut='subnet_allows_dns', invs=[]),
    'bracket_either_core': cfg(onlynet='{{}}', proxy='{"none"}', onion='{"default"}', i2p='{FALSE}', cjdns='{FALSE}', dns='{TRUE}', dseed='{"off"}', mut='bracket_either', invs=[]),
    'per_net_proxy_all_core': cfg(onlynet='{{}}', proxy='{"cjdns"}', onion='{"default"}', i2p='{FALSE}', cjdns='{TRUE}', dns='{FALSE}', dseed='{"off"}', mut='per_net_proxy_sets_all', invs=[]),
    'ignore_listenonion_core': cfg(onlynet='{{"onion"}}', proxy='{"none"}', onion='{"default"}', listenonion='{TRUE}', i2p='{FALSE}', cjdns='{FALSE}', dns='{FALSE}', dseed='{"auto"}', mut='ignore_listenonion', invs=[]),
}

cfgmeta.run(D, CFGS, mod='NetProxy')
