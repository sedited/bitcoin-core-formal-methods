import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

SAFE = [
    'DescendantInvalidated',
    'BestHeaderNeverInvalid',
    'NoBanNeverDiscouraged',
    'BadI1SenderPunished',
    'LowWorkPresyncNoBlockIndex',
    'LaggingUnprotectedPeerEvicted',
    'BlockRelayNeverProtected',
    'DisconnectedPeerClean',
    'VsBlockCheckedFired',
    'VsTimeoutDecayDecoupled',
    'VsUpdatedTipCoalesced',
    'ComponentInvs',
]

def cfg(mode='invfork', role='block', with_vs=False, direct_fetch=False, hsync_timeout_first=False, mut='none', invs=SAFE, witness=False, live=False, props=(), link=False):
    d = dict(
        defs=dict(
            Mode='"%s"' % mode,
            P1Role='"%s"' % role,
            Mut='"%s"' % mut,
            WithVs='TRUE' if with_vs else 'FALSE',
            DirectFetch='TRUE' if direct_fetch else 'FALSE',
            HsyncTimeoutFirst='TRUE' if hsync_timeout_first else 'FALSE',
        ),
        invs=invs,
        witness=witness,
        live=live,
        props=list(props),
    )
    if link:
        d['mod'] = 'SyncStallLink'
        d['spec'] = 'LinkSpec'
        d['type_ok'] = 'LinkTypeOK'
    return d

CFGS = {
    'invfork_block_relay': cfg(mode='invfork', role='block'),
    'invfork_full_relay': cfg(mode='invfork', role='full'),
    'invfork_noban_peer': cfg(mode='invfork', role='noban'),
    'invfork_direct_fetch': cfg(mode='invfork', role='block', direct_fetch=True, invs=SAFE + ['ValidAnnouncedBlockDownloadable']),
    'hsync_block_relay': cfg(mode='hsync', role='block'),
    'hsync_full_relay': cfg(mode='hsync', role='full'),
    'hsync_noban_peer': cfg(mode='hsync', role='noban'),
    'invfork_async_signals': cfg(mode='invfork', role='block', with_vs=True),
    'block_checked_skipped': cfg(mode='invfork', role='block', with_vs=True, mut='vs_skip_block_checked'),
    'timeout_decay_async': cfg(mode='invfork', role='block', with_vs=True, invs=['WNoVsTimeoutDecay']),
    'fetch_after_badfork': cfg(mode='invfork', role='block', mut='fix_avail_invalid', invs=SAFE + ['ValidAnnouncedBlockDownloadable']),
    'invalid_peer_evicted': cfg(mode='invfork', role='block', mut='fix_evict_invalid', invs=SAFE + ['InvalidChainPeerEvicted']),
    'protection_dropped': cfg(mode='invfork', role='full', mut='fix_protect_invalid', invs=SAFE + ['ProtectedPeerHasValidChain']),
    'presync_not_evicted': cfg(mode='hsync', role='block', mut='fix_evict_presync', invs=SAFE + ['ActiveHeadersSyncNotEvicted']),
    'invalid_block_purged': cfg(mode='invfork', role='block', mut='fix_purge_invalid_inflight', invs=SAFE + ['NoInvalidBlockInFlight', 'StaleTipNotSuppressed']),
    'lowwork_peer_dropped': cfg(mode='hsync', role='full', mut='fix_lowwork_disconnect', invs=SAFE + ['LowWorkPeerDisconnectedInIBD']),
    'fork_poisons_best': cfg(mode='invfork', role='block', invs=['ValidAnnouncedBlockDownloadable']),
    'invalid_peer_escapes': cfg(mode='invfork', role='block', invs=['InvalidChainPeerEvicted']),
    'protection_kept': cfg(mode='invfork', role='full', invs=['ProtectedPeerHasValidChain'], witness=True),
    'presync_peer_evicted': cfg(mode='hsync', role='block', invs=['ActiveHeadersSyncNotEvicted']),
    'invalid_stays_inflight': cfg(mode='invfork', role='block', invs=['NoInvalidBlockInFlight'], witness=True),
    'stale_tip_unsuppressed': cfg(mode='invfork', role='block', invs=['StaleTipNotSuppressed']),
    'lowwork_holds_slot': cfg(mode='hsync', role='full', invs=['LowWorkPeerDisconnectedInIBD'], witness=True),
    'descendants_not_failed': cfg(mode='invfork', role='block', mut='no_descendant_fail'),
    'presync_accepts_early': cfg(mode='hsync', role='block', mut='presync_accepts_early'),
    'lagging_not_evicted': cfg(mode='hsync', role='block', mut='lagging_not_evicted'),
    'noban_peer_discouraged': cfg(mode='invfork', role='noban', mut='noban_discouraged'),
    'header_sender_unpunished': cfg(mode='invfork', role='block', mut='skip_i1_punish'),
    'best_known_poisoned': cfg(mode='invfork', role='block', invs=['WNoBug1PoisonedAvail']),
    'eviction_bypassed': cfg(mode='invfork', role='block', invs=['WNoBug2aInvalidEvictBypass']),
    'invfork_keeps_protection': cfg(mode='invfork', role='full', invs=['WNoInvalidProtectKept']),
    'presync_peer_eviction': cfg(mode='hsync', role='block', invs=['WNoBug3PresyncEvict']),
    'redownload_peer_probed': cfg(mode='hsync', role='block', invs=['WNoBug3RedownProbe']),
    'cached_invalid_punished': cfg(mode='invfork', role='block', invs=['WNoCachedInvalidPunish']),
    'lowwork_starves_peer': cfg(mode='hsync', role='full', invs=['WNoLowWorkStarvesP2']),
    'headers_sync_completes': cfg(mode='hsync', role='full', invs=['WNoHsyncComplete']),
    'noban_lowwork_dropped': cfg(mode='hsync', role='noban', invs=['WNoNoBanLowWorkDisc']),
    'invfork_block_core': cfg(mode='invfork', role='block', invs=[], link=True),
    'invfork_full_core': cfg(mode='invfork', role='full', invs=[], link=True),
    'invfork_noban_core': cfg(mode='invfork', role='noban', invs=[], link=True),
    'invfork_direct_core': cfg(mode='invfork', role='block', direct_fetch=True, invs=[], link=True),
    'hsync_block_core': cfg(mode='hsync', role='block', invs=[], link=True),
    'hsync_full_core': cfg(mode='hsync', role='full', invs=[], link=True),
    'hsync_noban_core': cfg(mode='hsync', role='noban', invs=[], link=True),
    'hsync_timeout_core': cfg(mode='hsync', role='block', hsync_timeout_first=True, invs=[], link=True),
    'hsync_timeout_noban_core': cfg(mode='hsync', role='noban', hsync_timeout_first=True, invs=[], link=True),
    'badfork_fetch_core': cfg(mode='invfork', role='block', mut='fix_avail_invalid', invs=[], link=True),
    'invalid_evicted_core': cfg(mode='invfork', role='block', mut='fix_evict_invalid', invs=[], link=True),
    'protection_dropped_core': cfg(mode='invfork', role='full', mut='fix_protect_invalid', invs=[], link=True),
    'presync_spared_core': cfg(mode='hsync', role='block', mut='fix_evict_presync', invs=[], link=True),
    'invalid_purged_core': cfg(mode='invfork', role='block', mut='fix_purge_invalid_inflight', invs=[], link=True),
    'lowwork_dropped_core': cfg(mode='hsync', role='full', mut='fix_lowwork_disconnect', invs=[], link=True),
    'descendants_core': cfg(mode='invfork', role='block', mut='no_descendant_fail', invs=[], link=True),
    'presync_early_core': cfg(mode='hsync', role='block', mut='presync_accepts_early', invs=[], link=True),
    'lagging_peer_core': cfg(mode='hsync', role='block', mut='lagging_not_evicted', invs=[], link=True),
    'noban_discouraged_core': cfg(mode='invfork', role='noban', mut='noban_discouraged', invs=[], link=True),
    'sender_unpunished_core': cfg(mode='invfork', role='block', mut='skip_i1_punish', invs=[], link=True),
    'no_direct_fetch_core': cfg(mode='invfork', role='block', direct_fetch=True, mut='no_direct_fetch', invs=[], link=True),
    'hsync_no_timeout_core': cfg(mode='hsync', role='block', hsync_timeout_first=True, mut='no_hsync_timeout', invs=[], link=True),
    'hsync_live_progress': cfg(mode='hsync', role='block', live=True, invs=SAFE, props=['HsyncEventuallyProgresses']),
    'invfork_live_recovery': cfg(mode='invfork', role='block', with_vs=True, live=True, invs=SAFE,
                                 props=['InFlightEventuallyClears', 'StaleTipTriggersExtra', 'VsQueueDrains', 'TipEventuallyAnnounced']),
    'hsync_stall_no_evict': cfg(mode='hsync', role='block', mut='lagging_not_evicted', live=True, invs=[],
                                props=['HsyncEventuallyProgresses']),
    'hsync_stall_no_timeout': cfg(mode='hsync', role='block', mut='no_evict_or_hsync_timeout', live=True, invs=[],
                                  props=['HsyncEventuallyProgresses']),
    'invfork_no_dl_timeout': cfg(mode='invfork', role='block', mut='no_dl_timeout', live=True, invs=SAFE,
                                 props=['InFlightEventuallyClears', 'StaleTipTriggersExtra']),
}

LINK = cfgmeta.link_rows(D)
FIXED = {n: c['defs']['Mut'].strip('"') for n, c in CFGS.items() if c['defs']['Mut'].startswith('"fix_') and n not in LINK}
cfgmeta.run(D, CFGS, mod='SyncStall', kind={'badfork_fetch_core': 'fix_cal', 'invalid_evicted_core': 'fix_cal',
                       'presync_spared_core': 'fix_cal', 'lowwork_dropped_core': 'fix_cal',
                       'protection_dropped_core': 'fix_cal', 'invalid_purged_core': 'fix_cal'},
              fix=FIXED, mut={n: '' for n in FIXED}, witness={n: c['invs'] for n, c in CFGS.items() if c['witness']})
