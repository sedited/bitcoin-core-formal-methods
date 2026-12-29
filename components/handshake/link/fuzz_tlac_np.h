#ifndef HANDSHAKE_FUZZ_TLAC_NP_H
#define HANDSHAKE_FUZZ_TLAC_NP_H

#include <net.h>
#include <net_processing.h>

class TxReconciliationTracker;

const TxReconciliationTracker* HsReconTracker(PeerManager& pm);
int HsReconState(const TxReconciliationTracker* tracker, NodeId id);

#endif
