import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'NoDowngradeAfterV2Handshake',
    'NoDowngradeAfterAnyRecv',
    'ReconnectPreservesConnTypeAndProxy',
    'NoReconnectWhenNetworkInactive',
    'NoV1ReconnectLoop',
    'GrantConserved',
    'HandshakeRequiresReadyTransport',
    'FeatureNegRequiresVersion',
]

def tla_set(items):
    return '{' + ', '.join('"%s"' % x for x in items) + '}'

def cfg(peer_proto='v1', conn_types=('FULL', 'BLOCK'), proxy_modes=('DIRECT', 'PROXY'),
        net_toggle=False, early_bytes=False, post_disc=False, feature_neg=True,
        mut='none', invs=SAFE, props=(), live=False, link=False):
    defs = dict(
        PeerProto='"%s"' % peer_proto,
        ConnTypes=tla_set(conn_types),
        ProxyModes=tla_set(proxy_modes),
        AllowNetToggle='TRUE' if net_toggle else 'FALSE',
        AllowEarlyBytes='TRUE' if early_bytes else 'FALSE',
        AllowPostDisc='TRUE' if post_disc else 'FALSE',
        AllowFeatureNeg='TRUE' if feature_neg else 'FALSE',
        Mut='"%s"' % mut,
    )
    if link:
        return dict(mod='TransportConnLink', spec='LinkSpec', defs=defs, invs=[], props=[])
    return dict(mod='TransportConn', spec='LiveSpec' if live else 'Spec', defs=defs, invs=list(invs), props=list(props))

CFGS = {
    'v1_reconn_full': cfg(peer_proto='v1', net_toggle=True, early_bytes=True, post_disc=True, feature_neg=True),
    'v2_direct_full': cfg(peer_proto='v2', net_toggle=True, early_bytes=True, post_disc=True, feature_neg=True),
    'v1_reconn_live': cfg(peer_proto='v1', live=True, props=['EventuallyHandshaked', 'ReconnAlwaysDrained']),
    'v2_direct_live': cfg(peer_proto='v2', live=True, props=['EventuallyHandshaked', 'ReconnAlwaysDrained']),
    'downgrade_after_v2': cfg(peer_proto='v2', conn_types=('FULL',), proxy_modes=('DIRECT',), post_disc=True, feature_neg=False, mut='downgrade_after_v2'),
    'ignore_recv_empty': cfg(peer_proto='v1', conn_types=('FULL',), proxy_modes=('DIRECT',), early_bytes=True, feature_neg=False, mut='ignore_recv_empty'),
    'lose_conn_type': cfg(peer_proto='v1', conn_types=('BLOCK',), proxy_modes=('DIRECT',), feature_neg=False, mut='lose_conn_type'),
    'drop_proxy_override': cfg(peer_proto='v1', conn_types=('FULL',), proxy_modes=('PROXY',), feature_neg=False, mut='drop_proxy_override'),
    'reconn_when_inactive': cfg(peer_proto='v1', conn_types=('FULL',), proxy_modes=('DIRECT',), net_toggle=True, feature_neg=False, mut='reconn_when_inactive'),
    'open_when_inactive': cfg(peer_proto='v1', conn_types=('FULL',), proxy_modes=('DIRECT',), net_toggle=True, feature_neg=False, mut='open_when_inactive'),
    'v1_reconn_loop': cfg(peer_proto='v1', conn_types=('FULL',), proxy_modes=('DIRECT',), post_disc=True, feature_neg=False, mut='v1_reconn_loop'),
    'drop_v1_reconn_live': cfg(peer_proto='v1', conn_types=('FULL',), proxy_modes=('DIRECT',), feature_neg=False, mut='drop_v1_reconn', live=True, props=['EventuallyHandshaked']),
    'reconn_stays_v2_live': cfg(peer_proto='v1', conn_types=('FULL',), proxy_modes=('DIRECT',), feature_neg=False, mut='reconn_stays_v2', invs=[], live=True, props=['EventuallyHandshaked']),
    'reaches_v1_handshake': cfg(peer_proto='v1', conn_types=('BLOCK',), proxy_modes=('PROXY',), feature_neg=True, invs=['WNoV1BlockProxyHandshake']),
    'reaches_v2_handshake': cfg(peer_proto='v2', conn_types=('FULL',), proxy_modes=('PROXY',), feature_neg=True, invs=['WNoV2FullProxyHandshake']),
    'v1_reconn_core': cfg(peer_proto='v1', early_bytes=True, post_disc=True, feature_neg=True, link=True),
    'v2_direct_core': cfg(peer_proto='v2', early_bytes=True, post_disc=True, feature_neg=True, link=True),
    'net_inactive_core': cfg(peer_proto='v1', conn_types=('FULL',), proxy_modes=('PROXY',), net_toggle=True, feature_neg=False, link=True),
    'lose_type_core': cfg(peer_proto='v1', conn_types=('BLOCK',), proxy_modes=('DIRECT',), feature_neg=False, mut='lose_conn_type', link=True),
    'drop_proxy_core': cfg(peer_proto='v1', conn_types=('FULL',), proxy_modes=('PROXY',), feature_neg=False, mut='drop_proxy_override', link=True),
    'net_off_reconn_core': cfg(peer_proto='v1', conn_types=('FULL',), proxy_modes=('DIRECT',), net_toggle=True, feature_neg=False, mut='reconn_when_inactive', link=True),
    'downgrade_v2_core': cfg(peer_proto='v2', conn_types=('FULL',), proxy_modes=('DIRECT',), post_disc=True, feature_neg=False, mut='downgrade_after_v2', link=True),
    'ignore_recv_core': cfg(peer_proto='v1', conn_types=('FULL',), proxy_modes=('DIRECT',), early_bytes=True, feature_neg=False, mut='ignore_recv_empty', link=True),
}

cfgmeta.run(D, CFGS, witness={'reaches_v1_handshake': ['WNoV1BlockProxyHandshake'], 'reaches_v2_handshake': ['WNoV2FullProxyHandshake']})
