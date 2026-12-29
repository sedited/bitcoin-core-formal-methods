import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'LiveInboundBounded',
    'NoBanNeverEvicted',
    'NoBanNeverDiscouraged',
    'DownloadNotNoBan',
    'OnionNeverDiscouraged',
    'OnionNoAddressWhitelist',
    'GrantConservation',
    'NoV2FallbackDoubleAttempt',
    'NoAddrManRefreshOnBlockRelay',
    'ClearPreservesDiscouraged',
    'ComponentInvs',
]

def cfg(slot4='NONE', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='IP1', mut='none', invs=SAFE, fix=None, witness=False, props=(), live=False):
    defs = dict(
        Slot4Perm='"%s"' % slot4,
        EnableIn='TRUE' if enable_in else 'FALSE',
        OutMode='"%s"' % out_mode,
        EnableTxCap='TRUE' if enable_txcap else 'FALSE',
        BanMode='"%s"' % ban_mode,
        Mut='"%s"' % (fix or mut),
    )
    return dict(defs=defs, invs=invs, fix=fix, witness=witness, props=list(props), live=live)

CFGS = {
    'inbound_eviction': cfg(slot4='NONE', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='ALL'),
    'noban_slot': cfg(slot4='NOBAN', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='ALL'),
    'onion_slot': cfg(slot4='ONION', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='IP1'),
    'outbound_all': cfg(slot4='NONE', enable_in=False, out_mode='ALL', enable_txcap=False, ban_mode='IP1'),
    'outbound_blockrelay': cfg(slot4='NONE', enable_in=False, out_mode='BLOCK', enable_txcap=False, ban_mode='IP1'),
    'inbound_outbound': cfg(slot4='NONE', enable_in=True, out_mode='FULL', enable_txcap=False, ban_mode='IP1'),
    'inbound_eviction_live': cfg(slot4='NONE', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='ALL', live=True, props=['ZombiesReaped']),
    'outbound_all_live': cfg(slot4='NONE', enable_in=False, out_mode='ALL', enable_txcap=False, ban_mode='IP1', live=True, props=['OutZombiesReaped', 'ReconnDrains']),
    'inbound_outbound_live': cfg(slot4='NONE', enable_in=True, out_mode='FULL', enable_txcap=False, ban_mode='IP1', live=True, props=['ZombiesReaped', 'OutZombiesReaped', 'ReconnDrains']),
    'reap_stalls_live': cfg(slot4='NONE', enable_in=True, out_mode='FULL', enable_txcap=False, ban_mode='IP1', mut='stall_reap', live=True, props=['ZombiesReaped', 'OutZombiesReaped']),
    'reconn_stalls_live': cfg(slot4='NONE', enable_in=False, out_mode='ALL', enable_txcap=False, ban_mode='IP1', mut='stall_reconn', live=True, props=['ReconnDrains']),
    'zombie_skipped': cfg(slot4='NONE', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='IP1', fix='skip_disconnecting_inbound', invs=SAFE + ['NoPhantomFullDrop', 'NoDoubleEvictOnZombie']),
    'phantom_skipped': cfg(slot4='NOBAN', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='IP1', fix='skip_disconnecting_inbound', invs=SAFE + ['NoPhantomFullDrop', 'NoDoubleEvictOnZombie']),
    'discouraged_first': cfg(slot4='NONE', enable_in=True, out_mode='FULL', enable_txcap=False, ban_mode='IP1', fix='live_discouraged_evict', invs=SAFE + ['EvictDiscouragedSiblingFirst']),
    'discouraged_skipped': cfg(slot4='NONE', enable_in=False, out_mode='ALL', enable_txcap=False, ban_mode='IP1', fix='skip_connected_on_discouraged', invs=SAFE + ['NoAddrManRefreshOnDiscouraged']),
    'no_reconnect': cfg(slot4='NONE', enable_in=False, out_mode='ALL', enable_txcap=False, ban_mode='IP1', fix='no_reconn_when_banned', invs=SAFE + ['NoReconnQueuedForBanned', 'NoBannedOutboundOpen']),
    'noban_exempt': cfg(slot4='NONE', enable_in=True, out_mode='NONE', enable_txcap=True, ban_mode='IP1', fix='noban_exempt_tx_relay_cap', invs=SAFE + ['NoBanNeverDisconnected']),
    'phantom_full_drop': cfg(slot4='NOBAN', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='IP1', invs=['NoPhantomFullDrop']),
    'zombie_double_evict': cfg(slot4='NONE', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='IP1', invs=['NoDoubleEvictOnZombie']),
    'stale_sibling_kept': cfg(slot4='NONE', enable_in=True, out_mode='FULL', enable_txcap=False, ban_mode='NONE', invs=['EvictDiscouragedSiblingFirst'], witness=True),
    'discouraged_refresh': cfg(slot4='NONE', enable_in=False, out_mode='FULL', enable_txcap=False, ban_mode='IP1', invs=['NoAddrManRefreshOnDiscouraged'], witness=True),
    'reconnect_queued_banned': cfg(slot4='NONE', enable_in=False, out_mode='FULL', enable_txcap=False, ban_mode='IP1', invs=['NoReconnQueuedForBanned'], witness=True),
    'manual_to_banned': cfg(slot4='NONE', enable_in=False, out_mode='MANUAL', enable_txcap=False, ban_mode='IP1', invs=['WReachedManualBannedOpen']),
    'noban_txcap_disconnect': cfg(slot4='NONE', enable_in=True, out_mode='NONE', enable_txcap=True, ban_mode='NONE', invs=['NoBanNeverDisconnected'], witness=True),
    'download_noban': cfg(slot4='NONE', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='ALL', mut='download_implies_noban', invs=SAFE),
    'discouraged_cleared': cfg(slot4='NONE', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='ALL', mut='clear_clears_disc', invs=SAFE),
    'fallback_attempt': cfg(slot4='NONE', enable_in=False, out_mode='FULL', enable_txcap=False, ban_mode='IP1', mut='v2_fallback_counts_attempt', invs=SAFE),
    'blockrelay_refresh': cfg(slot4='NONE', enable_in=False, out_mode='BLOCK', enable_txcap=False, ban_mode='IP1', mut='block_relay_calls_connected', invs=SAFE),
    'onion_whitelisted': cfg(slot4='ONION', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='NONE', mut='onion_gets_whitelist', invs=SAFE),
    'discouraged_evicted': cfg(slot4='NONE', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='NONE', invs=['WReachedDiscouragedEvict']),
    'stale_sibling_spared': cfg(slot4='NONE', enable_in=True, out_mode='FULL', enable_txcap=False, ban_mode='NONE', invs=['WReachedStaleSiblingSpared']),
    'v2_fallback_handshake': cfg(slot4='NONE', enable_in=False, out_mode='FULL', enable_txcap=False, ban_mode='NONE', invs=['WReachedV2FallbackHandshake']),
    'blockrelay_no_refresh': cfg(slot4='NONE', enable_in=False, out_mode='BLOCK', enable_txcap=False, ban_mode='NONE', invs=['WReachedBlockRelayNoRefresh']),
    'onion_inbound_misbehaves': cfg(slot4='ONION', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='NONE', invs=['WReachedOnionMisbehave']),
    'inbound_eviction_core': cfg(slot4='NONE', enable_in=True, out_mode='NONE', enable_txcap=True, ban_mode='ALL', invs=[]),
    'noban_slot_core': cfg(slot4='NOBAN', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='NONE', invs=[]),
    'onion_slot_core': cfg(slot4='ONION', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='NONE', invs=[]),
    'outbound_all_core': cfg(slot4='NONE', enable_in=False, out_mode='ALL', enable_txcap=False, ban_mode='IP1', invs=[]),
    'inbound_outbound_core': cfg(slot4='NONE', enable_in=True, out_mode='FULL', enable_txcap=False, ban_mode='NONE', invs=[]),
    'phantom_skipped_core': cfg(slot4='NOBAN', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='NONE', mut='skip_disconnecting_inbound', invs=[]),
    'discouraged_first_core': cfg(slot4='NONE', enable_in=True, out_mode='FULL', enable_txcap=False, ban_mode='NONE', mut='live_discouraged_evict', invs=[]),
    'discouraged_skipped_core': cfg(slot4='NONE', enable_in=False, out_mode='FULL', enable_txcap=False, ban_mode='NONE', mut='skip_connected_on_discouraged', invs=[]),
    'no_reconnect_core': cfg(slot4='NONE', enable_in=False, out_mode='MANUAL', enable_txcap=False, ban_mode='IP1', mut='no_reconn_when_banned', invs=[]),
    'noban_exempt_core': cfg(slot4='NONE', enable_in=True, out_mode='NONE', enable_txcap=True, ban_mode='NONE', mut='noban_exempt_tx_relay_cap', invs=[]),
    'download_noban_core': cfg(slot4='NONE', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='ALL', mut='download_implies_noban', invs=[]),
    'discouraged_cleared_core': cfg(slot4='NONE', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='ALL', mut='clear_clears_disc', invs=[]),
    'fallback_attempt_core': cfg(slot4='NONE', enable_in=False, out_mode='FULL', enable_txcap=False, ban_mode='NONE', mut='v2_fallback_counts_attempt', invs=[]),
    'blockrelay_refresh_core': cfg(slot4='NONE', enable_in=False, out_mode='BLOCK', enable_txcap=False, ban_mode='NONE', mut='block_relay_calls_connected', invs=[]),
    'onion_whitelisted_core': cfg(slot4='ONION', enable_in=True, out_mode='NONE', enable_txcap=False, ban_mode='NONE', mut='onion_gets_whitelist', invs=[]),
}

cfgmeta.run(D, CFGS, mod='NetEvict', kind={'discouraged_first_core': 'fix_cal', 'no_reconnect_core': 'fix_cal',
                       'noban_exempt_core': 'fix_cal',
                       'discouraged_skipped_core': 'fix_cal',
                       'phantom_skipped_core': 'fix_cal', 'discouraged_refresh': 'bug',
                       'noban_txcap_disconnect': 'bug', 'reconnect_queued_banned': 'bug',
                       'stale_sibling_kept': 'bug'},
              fix={n: c['fix'] for n, c in CFGS.items() if c['fix']}, mut={n: '' for n, c in CFGS.items() if c['fix']},
              witness={n: c['invs'] for n, c in CFGS.items() if c['witness']})
