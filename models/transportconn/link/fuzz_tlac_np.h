#ifndef TRANSPORTCONN_FUZZ_TLAC_NP_H
#define TRANSPORTCONN_FUZZ_TLAC_NP_H

#include <net.h>
#include <net_processing.h>

bool TcPeerWtxidRelay(PeerManager& pm, NodeId id);
bool TcPeerWantsAddrV2(PeerManager& pm, NodeId id);

#endif
