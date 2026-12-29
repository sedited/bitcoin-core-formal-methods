import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

CONN_SAFE = [
    'NoDataReplyDesyncInv',
    'NoDroppedDataOnResetInv',
    'HandlerFIFOInv',
    'AsyncNeverPopsHandlerInv',
    'DisconnectClearsStateInv',
    'ReplyBoundedInv',
    'MessageClearedAfterDispatchInv',
]

CTRL_SAFE = [
    'AuthPriorityInv',
    'SafeCookieAuthInv',
    'NoOversizedCookieInv',
    'NoPersistNewKeyInv',
    'NoMalformedKeyInv',
    'LocalServiceConsistentInv',
    'OnlynetRespectedInv',
    'SocksProxyValidInv',
    'PowRetryInv',
    'BackoffBoundedInv',
    'BackoffGrowsOnAuthFailInv',
    'NoZombieOnErrorInv',
]

CTRL_UNFIXED_SAFE = [
    i for i in CTRL_SAFE if i not in ('BackoffGrowsOnAuthFailInv', 'NoZombieOnErrorInv')
]

def b(v):
    return 'TRUE' if v else 'FALSE'

def conn_cfg(mode, max_h=2, max_l=2, fix_data=False, fix_hup=False, mut='none', invs=CONN_SAFE, live=False, props=()):
    return dict(
        mod='TorConnection',
        defs=dict(
            Mode='"%s"' % mode,
            MaxHandlers=max_h,
            MaxLines=max_l,
            FixDataBlock=b(fix_data),
            FixWaitPollHup=b(fix_hup),
            Mut='"%s"' % mut,
        ),
        invs=invs,
        live=live,
        props=list(props),
    )

def ctrl_cfg(mode, init_b=65536, max_b=39321600, fix_cookie=False, fix_key=False, fix_bo=False, fix_zomb=False, mut='none', invs=CTRL_SAFE, live=False, props=()):
    return dict(
        mod='TorController',
        defs=dict(
            Mode='"%s"' % mode,
            InitBackoff=init_b,
            MaxBackoff=max_b,
            FixOversizedCookie=b(fix_cookie),
            FixPersistNewKey=b(fix_key),
            FixBackoffReset=b(fix_bo),
            FixDisconnectOnError=b(fix_zomb),
            Mut='"%s"' % mut,
        ),
        invs=invs,
        live=live,
        props=list(props),
    )

CFGS = {
    'reply_framing': conn_cfg('conn_framing', max_h=2, max_l=2),
    'reply_block_parsed': conn_cfg('conn_data', max_h=2, max_l=3, fix_data=True),
    'drains_before_reset': conn_cfg('conn_wait_hup', max_h=2, max_l=2, fix_hup=True),
    'line_parsing': conn_cfg('parse', max_h=1, max_l=2, invs=['ParseValidInv']),
    'null_auth': ctrl_cfg('ctrl_auth_null', invs=CTRL_UNFIXED_SAFE),
    'password_auth': ctrl_cfg('ctrl_auth_pw', invs=CTRL_UNFIXED_SAFE),
    'safecookie_auth': ctrl_cfg('ctrl_auth_safecookie', fix_cookie=True, fix_key=True, fix_bo=True, fix_zomb=True),
    'cookie_size_limited': ctrl_cfg('ctrl_auth_safecookie', fix_cookie=True, fix_zomb=True, invs=['NoOversizedCookieInv']),
    'returned_key_persisted': ctrl_cfg('ctrl_onion_lifecycle', fix_key=True, fix_bo=True, fix_zomb=True,
                                       invs=['NoPersistNewKeyInv', 'NoMalformedKeyInv', 'LocalServiceConsistentInv', 'PowRetryInv']),
    'socks_setup': ctrl_cfg('ctrl_socks',
                            invs=['SocksProxyValidInv', 'OnlynetRespectedInv']),
    'reconnect_cycle': ctrl_cfg('ctrl_reconnect', fix_bo=True, fix_zomb=True,
                                invs=['BackoffBoundedInv', 'BackoffGrowsOnAuthFailInv', 'NoZombieOnErrorInv', 'LocalServiceConsistentInv']),
    'backoff_grows': ctrl_cfg('ctrl_reconnect', fix_bo=True, fix_zomb=True, invs=['BackoffGrowsOnAuthFailInv']),
    'error_disconnects': ctrl_cfg('ctrl_auth_safecookie', fix_cookie=True, fix_zomb=True, invs=['NoZombieOnErrorInv']),
    'reply_desync': conn_cfg('conn_data', max_h=2, max_l=3, fix_data=False, invs=['NoDataReplyDesyncInv']),
    'dropped_data_on_reset': conn_cfg('conn_wait_hup', max_h=2, max_l=2, fix_hup=False, invs=['NoDroppedDataOnResetInv']),
    'oversized_cookie': ctrl_cfg('ctrl_auth_safecookie', fix_cookie=False, invs=['NoOversizedCookieInv']),
    'sentinel_key_persisted': ctrl_cfg('ctrl_onion_lifecycle', fix_key=False, invs=['NoPersistNewKeyInv']),
    'backoff_reset': ctrl_cfg('ctrl_reconnect', fix_bo=False, fix_zomb=True, invs=['BackoffGrowsOnAuthFailInv']),
    'zombie_connection': ctrl_cfg('ctrl_auth_safecookie', fix_zomb=False, invs=['NoZombieOnErrorInv']),
    'lifo_handlers': conn_cfg('conn_framing', max_h=2, max_l=2, mut='lifo_handlers', invs=['HandlerFIFOInv']),
    'async_pops': conn_cfg('conn_framing', max_h=2, max_l=2, mut='async_consumes_handler', invs=['AsyncNeverPopsHandlerInv']),
    'state_kept': conn_cfg('conn_framing', max_h=2, max_l=2, mut='no_clear_on_disc', invs=['DisconnectClearsStateInv']),
    'unbounded_lines': conn_cfg('conn_framing', max_h=2, max_l=2, mut='no_line_limit', invs=['ReplyBoundedInv']),
    'message_kept': conn_cfg('conn_framing', max_h=2, max_l=2, mut='no_msg_clear', invs=['MessageClearedAfterDispatchInv']),
    'optargs_ignored': conn_cfg('parse', max_h=1, max_l=2, mut='parse_no_optargs', invs=['ParseValidInv']),
    'octal_misparsed': conn_cfg('parse', max_h=1, max_l=2, mut='parse_bad_octal', invs=['ParseValidInv']),
    'cookie_preferred': ctrl_cfg('ctrl_auth_null', fix_cookie=True, mut='prefer_cookie_over_null', invs=['AuthPriorityInv']),
    'hash_unchecked': ctrl_cfg('ctrl_auth_safecookie', fix_cookie=True, mut='skip_server_hash_check', invs=['SafeCookieAuthInv']),
    'nonce_unchecked': ctrl_cfg('ctrl_auth_safecookie', fix_cookie=True, mut='skip_nonce_len_check', invs=['SafeCookieAuthInv']),
    'retry_missing': ctrl_cfg('ctrl_onion_lifecycle', fix_key=True, mut='no_pow_retry', invs=['PowRetryInv']),
    'onion_kept': ctrl_cfg('ctrl_onion_lifecycle', fix_key=True, mut='no_remove_local', invs=['LocalServiceConsistentInv']),
    'malformed_key': ctrl_cfg('ctrl_onion_lifecycle', fix_key=True, mut='use_malformed_key', invs=['NoMalformedKeyInv']),
    'no_fallback': ctrl_cfg('ctrl_socks', mut='no_socks_fallback', invs=['SocksProxyValidInv']),
    'onlynet_ignored': ctrl_cfg('ctrl_socks', mut='always_add_reachable', invs=['OnlynetRespectedInv']),
    'backoff_uncapped': ctrl_cfg('ctrl_reconnect', mut='no_backoff_cap', invs=['BackoffBoundedInv']),
    'multiline_dispatched': conn_cfg('conn_framing', max_h=2, max_l=2, invs=['WNoMultilineDispatch']),
    'async_reply_skipped': conn_cfg('conn_framing', max_h=2, max_l=2, invs=['WNoAsyncSkipped']),
    'line_limit_hit': conn_cfg('conn_framing', max_h=2, max_l=2, invs=['WNoLimitHit']),
    'safecookie_authed': ctrl_cfg('ctrl_auth_safecookie', fix_cookie=True, invs=['WNoSafeCookieAuthed']),
    'retried_with_pow': ctrl_cfg('ctrl_onion_lifecycle', fix_key=True, invs=['WNoPowRetried']),
    'service_persisted': ctrl_cfg('ctrl_onion_lifecycle', fix_key=True, invs=['WNoServicePersisted']),
    'socks_configured': ctrl_cfg('ctrl_socks', invs=['WNoSocksConfigured']),
    'backoff_capped': ctrl_cfg('ctrl_reconnect', invs=['WNoBackoffCapped']),
    'reply_framing_core': conn_cfg('link_framing', max_h=2, max_l=2, invs=[]),
    'reply_desync_core': conn_cfg('link_data_bug', max_h=2, max_l=3, fix_data=False, invs=[]),
    'dropped_data_reset_core': conn_cfg('link_wait_hup', max_h=1, max_l=2, fix_hup=False, invs=[]),
    'line_parsing_core': conn_cfg('link_parse', max_h=1, max_l=2, invs=[]),
    'auth_negotiation': ctrl_cfg('link_auth', fix_cookie=False, fix_zomb=False, invs=[]),
    'socks_setup_core': ctrl_cfg('link_socks', invs=[]),
    'onion_lifecycle': ctrl_cfg('link_onion', fix_key=False, invs=[]),
    'reconnect_cycle_core': ctrl_cfg('link_reconnect', fix_bo=False, fix_zomb=False, invs=[]),
    'lifo_handlers_core': conn_cfg('link_framing', max_h=2, max_l=2, mut='lifo_handlers', invs=[]),
    'async_pops_core': conn_cfg('link_framing', max_h=2, max_l=2, mut='async_consumes_handler', invs=[]),
    'state_kept_core': conn_cfg('link_framing', max_h=2, max_l=2, mut='no_clear_on_disc', invs=[]),
    'unbounded_lines_core': conn_cfg('link_framing', max_h=2, max_l=2, mut='no_line_limit', invs=[]),
    'message_kept_core': conn_cfg('link_framing', max_h=2, max_l=2, mut='no_msg_clear', invs=[]),
    'optargs_ignored_core': conn_cfg('link_parse', max_h=1, max_l=2, mut='parse_no_optargs', invs=[]),
    'octal_misparsed_core': conn_cfg('link_parse', max_h=1, max_l=2, mut='parse_bad_octal', invs=[]),
    'cookie_preferred_core': ctrl_cfg('link_auth', mut='prefer_cookie_over_null', invs=[]),
    'hash_unchecked_core': ctrl_cfg('link_auth', mut='skip_server_hash_check', invs=[]),
    'nonce_unchecked_core': ctrl_cfg('link_auth', mut='skip_nonce_len_check', invs=[]),
    'retry_missing_core': ctrl_cfg('link_onion', mut='no_pow_retry', invs=[]),
    'onion_kept_core': ctrl_cfg('link_onion', mut='no_remove_local', invs=[]),
    'malformed_key_core': ctrl_cfg('link_onion', mut='use_malformed_key', invs=[]),
    'no_fallback_core': ctrl_cfg('link_socks', mut='no_socks_fallback', invs=[]),
    'onlynet_ignored_core': ctrl_cfg('link_socks', mut='always_add_reachable', invs=[]),
    'backoff_uncapped_core': ctrl_cfg('link_reconnect', mut='no_backoff_cap', invs=[]),
    'wait_reset_live': conn_cfg('conn_wait_hup', max_h=2, max_l=2, fix_hup=True, live=True,
                                props=['PendingWireEventuallyDispatched']),
    'reset_reply_stalls': conn_cfg('conn_wait_hup', max_h=2, max_l=2, fix_hup=False, invs=[], live=True,
                                   props=['PendingWireEventuallyDispatched']),
    'safecookie_auth_live': ctrl_cfg('ctrl_auth_safecookie', fix_cookie=True, fix_key=True, fix_bo=True, fix_zomb=True,
                                     live=True, props=['ConnectedResolvesAuth', 'PendingCmdsEventuallyDrain']),
    'socks_setup_live': ctrl_cfg('ctrl_socks', fix_zomb=True, invs=['SocksProxyValidInv', 'OnlynetRespectedInv'],
                                 live=True, props=['ConnectedResolvesAuth', 'PendingCmdsEventuallyDrain', 'SocksEventuallyConfigured']),
    'zombie_conn_stalls': ctrl_cfg('ctrl_auth_safecookie', fix_cookie=True, fix_key=True, fix_bo=True, fix_zomb=False,
                                   invs=[], live=True, props=['ConnectedResolvesAuth']),
    'socks_no_fallback_stalls': ctrl_cfg('ctrl_socks', fix_zomb=True, mut='no_socks_fallback', invs=[], live=True,
                                         props=['SocksEventuallyConfigured']),
}

cfgmeta.run(D, CFGS)
