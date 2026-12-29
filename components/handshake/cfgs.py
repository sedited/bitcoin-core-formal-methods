import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')
ALL = ['version', 'verack', 'wtxidrelay', 'sendaddrv2', 'sendtxrcncl', 'sendheaders', 'sendcmpct', 'feature',
       'feefilter', 'ping']
NEG = ['version', 'verack', 'wtxidrelay', 'sendaddrv2', 'sendtxrcncl', 'feature']
VERS = [31799, 70015, 70016, 70017]
SAFE = ['WtxidBoth', 'Addrv2Sent', 'ReconNeedsWtxid']
ACT = ['FeaturesFrozen', 'LateNegDisconnects', 'EarlyIgnored']


def cfg(conn, b=4, types=ALL, vers=VERS, pver=70017, honest=False, recon=True, mut='none', inv=SAFE, props=ACT,
        live=False, mod='Handshake', paddr='routable'):
    t = 'SPECIFICATION %s\nCONSTANTS\n' % ('LiveSpec' if live else 'Spec')
    t += '    Conn = "%s"\n    PAddr = "%s"\n    Vers = {%s}\n    PVer = %d\n' % (conn, paddr, ', '.join(map(str, vers)), pver)
    t += '    Honest = %s\n    ReconOn = %s\n' % ('TRUE' if honest else 'FALSE', 'TRUE' if recon else 'FALSE')
    t += '    Types = {%s}\n    B = %d\n    Mut = "%s"\n' % (', '.join('"%s"' % x for x in types), b, mut)
    t += 'INVARIANTS\n' + ''.join('    %s\n' % i for i in ['TypeOK'] + list(inv))
    if props:
        t += 'PROPERTIES\n' + ''.join('    %s\n' % p for p in props)
    return (mod, t + 'CHECK_DEADLOCK FALSE\n')


def live(conn, pver, recon=True, mut='none'):
    return cfg(conn, b=0, pver=pver, honest=True, recon=recon, mut=mut, live=True,
               inv=SAFE + ['Agree', 'HonestStays'], props=ACT + ['Completes'])


CFGS = {
    'adversarial_inbound_b4': cfg('in'),
    'adversarial_outbound_b4': cfg('out'),
    'inbound_norecon': cfg('in', recon=False),
    'outbound_norecon': cfg('out', recon=False),
    'adversarial_inbound_b5': cfg('in', b=5),
    'adversarial_outbound_b5': cfg('out', b=5),
    'adversarial_block_b4': cfg('block'),
    'inbound_negotiation_b5': cfg('in', b=5, types=NEG, vers=VERS[1:]),
    'outbound_negotiation_b5': cfg('out', b=5, types=NEG, vers=VERS[1:]),
    'honest_inbound_70017': live('in', 70017),
    'honest_outbound_70017': live('out', 70017),
    'honest_inbound_70016': live('in', 70016),
    'honest_outbound_70016': live('out', 70016),
    'honest_inbound_70015': live('in', 70015),
    'honest_outbound_70015': live('out', 70015),
    'honest_inbound_norecon': live('in', 70017, recon=False),
    'adversarial_inbound_b2': cfg('in', b=2, inv=[], props=[]),
    'adversarial_outbound_b2': cfg('out', b=2, inv=[], props=[]),
    'inbound_negotiation_b3': cfg('in', b=3, types=NEG, vers=VERS[1:], inv=[], props=[]),
    'outbound_negotiation_b3': cfg('out', b=3, types=NEG, vers=VERS[1:], inv=[], props=[]),
    'outbound_neg_norecon': cfg('out', b=3, types=NEG, vers=VERS[1:], recon=False, inv=[], props=[]),
    'inbound_recon_neg': cfg('in', b=4, types=NEG[:3] + ['sendtxrcncl'], vers=VERS[2:], inv=[], props=[]),
    'inbound_current_version': cfg('in', b=3, vers=VERS[3:], inv=[], props=[]),
    'outbound_current_version': cfg('out', b=3, vers=VERS[3:], inv=[], props=[]),
    'block_relay_negotiation': cfg('block', b=3, types=NEG, vers=VERS[1:], inv=[], props=[]),
    'block_relay_current': cfg('block', b=3, vers=VERS[3:], inv=[], props=[]),
    'local_addr_inbound': cfg('in', b=2, types=NEG, vers=VERS[2:], paddr='local', inv=[], props=[]),
    'local_addr_outbound': cfg('out', b=2, types=NEG, vers=VERS[2:], paddr='local', inv=[], props=[]),
    'block_relay_flag_core': cfg('block', b=1, types=['version', 'verack'], vers=VERS[3:], mut='blockrelayflag', inv=[], props=[]),
    'recon_kept_core': cfg('in', b=3, types=NEG[:3] + ['sendtxrcncl'], vers=VERS[2:], mut='noforget', inv=[], props=[]),
    'your_addr_core': cfg('in', b=1, types=['version'], vers=VERS[3:], paddr='local', mut='youraddr', inv=[], props=[]),
    'long_subversion': cfg('in', b=2, types=['version_long', 'verack'], vers=VERS[3:], inv=[], props=[]),
    'subversion_over_256': cfg('in', b=2, types=['version_long', 'verack'], vers=VERS[3:], mut='subver_over256', inv=[], props=[]),
    'late_wtxidrelay_core': cfg('in', b=3, types=NEG, vers=VERS[1:], mut='latewtx', inv=[], props=[]),
    'lowversion_wtxid_core': cfg('in', b=3, types=NEG, vers=VERS[1:], mut='wtxnover', inv=[], props=[]),
    'late_feature_core': cfg('in', b=3, vers=VERS[3:], mut='latefeature', inv=[], props=[]),
    'early_feefilter_core': cfg('out', b=3, vers=VERS[3:], mut='earlyfee', inv=[], props=[]),
    'early_messages_core': cfg('in', b=2, mut='noverguard', inv=[], props=[]),
    'unanswered_version_core': cfg('in', b=2, mut='noreply', inv=[], props=[]),
    'late_wtxidrelay': cfg('in', mut='latewtx', inv=[], props=['FeaturesFrozen']),
    'late_sendaddrv2': cfg('out', mut='lateaddrv2', inv=[], props=['FeaturesFrozen']),
    'late_feature': cfg('in', mut='latefeature', inv=[], props=['LateNegDisconnects']),
    'lowversion_wtxid': cfg('in', mut='wtxnover', inv=['WtxidBoth'], props=[]),
    'early_feefilter': cfg('out', mut='earlyfee', inv=[], props=['EarlyIgnored']),
    'early_messages': cfg('in', mut='noverguard', inv=[], props=['EarlyIgnored']),
    'recon_not_forgotten': cfg('in', mut='noforget', inv=['ReconNeedsWtxid'], props=[]),
    'unanswered_version': live('in', 70017, mut='noreply'),
    'wtxidrelay_negotiated': cfg('in', inv=['WNoWtx'], props=[]),
    'addrv2_negotiated': cfg('out', inv=['WNoA2'], props=[]),
    'recon_negotiated': cfg('in', inv=['WNoRecon'], props=[]),
    'recon_forgotten': cfg('in', inv=['WNoForget'], props=[]),
    'disconnect_after_verack': cfg('out', inv=['WNoLateDisc'], props=[]),
    'early_sendcmpct': cfg('in', inv=['WNoEarlyCmpct'], props=[]),
    'application_message': cfg('out', inv=['WNoApp'], props=[]),
    'feefilter_received': cfg('in', inv=['WNoFee'], props=[]),
    'refines_inbound': cfg('in', b=3, types=NEG, vers=VERS[1:],
                           inv=['RefTypeOK', 'RefReconValid', 'RefHelpers'], props=['RefSpec'], mod='HandshakeRef'),
    'refines_outbound': cfg('out', b=3, types=NEG, vers=VERS[1:],
                            inv=['RefTypeOK', 'RefReconValid', 'RefHelpers'], props=['RefSpec'], mod='HandshakeRef'),
    'refines_honest_inbound': cfg('in', b=0, pver=70017, honest=True, recon=True,
                                inv=['RefTypeOK', 'RefReconValid', 'RefHelpers'], props=['RefSpec'], mod='HandshakeRef'),
    'refines_honest_outbound': cfg('out', b=0, pver=70017, honest=True, recon=True,
                                 inv=['RefTypeOK', 'RefReconValid', 'RefHelpers'], props=['RefSpec'], mod='HandshakeRef'),
}

cfgmeta.run(D, CFGS)
