import os
import sys

_ROOT_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(_ROOT_DIR, 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')

FLOW_INVS = [
    'TypeOK',
    'BelowSendCapNeverPaused',
    'StalledPeerDisconnectedAt20m',
    'EmptyQueueNeverPaused',
    'UploadTargetBlocksUnpermittedHist',
]

def fcfg(mut='none', invs=None, props=(), live=False):
    return dict(
        mod='FlowThrottle',
        defs=dict(Mut='"%s"' % mut),
        invs=FLOW_INVS if invs is None else invs,
        props=list(props),
        live=live,
        deadlock=False,
    )

CFGS = {
    'flow_control': fcfg(),
    'flow_control_live': fcfg(live=True, props=['RecvQueueDrains', 'RecvUnpauses', 'StalledPeerResolves']),
    'poll_stalls_live': fcfg(mut='stall_poll', live=True, props=['RecvQueueDrains', 'RecvUnpauses']),
    'stall_never_disc_live': fcfg(mut='stall_never_disc', invs=['TypeOK', 'BelowSendCapNeverPaused', 'EmptyQueueNeverPaused', 'UploadTargetBlocksUnpermittedHist'], live=True, props=['StalledPeerResolves']),
    'stalled_disconnected': fcfg(invs=['TypeOK', 'WStalledDisconnects']),
    'recv_flood_pauses': fcfg(invs=['TypeOK', 'WRecvFloodPauses']),
    'upload_target_download': fcfg(invs=['TypeOK', 'WUploadTargetAllowsDownload']),
    'small_send_pauses': fcfg(mut='small_send_pauses'),
    'small_send_stall': fcfg(mut='small_send_pauses', invs=['TypeOK', 'SmallSendNoStallTimer']),
    'stalled_peer_kept': fcfg(mut='stall_never_disc'),
    'empty_queue_paused': fcfg(mut='empty_queue_stays_paused'),
    'upload_target_ignored': fcfg(mut='upload_ignores_target'),
    'flow_control_core': fcfg(invs=['TypeOK']),
    'small_pauses_core': fcfg(mut='small_send_pauses', invs=['TypeOK']),
    'stalled_kept_core': fcfg(mut='stall_never_disc', invs=['TypeOK']),
    'empty_paused_core': fcfg(mut='empty_queue_stays_paused', invs=['TypeOK']),
    'upload_ignored_core': fcfg(mut='upload_ignores_target', invs=['TypeOK']),
}

if __name__ == '__main__':
    cfgmeta.run(D, CFGS, type_inv=None)
