#ifndef EVICTION_FUZZ_TLAC_NP_H
#define EVICTION_FUZZ_TLAC_NP_H

#include <net.h>
#include <net_processing.h>

#include <chrono>

struct ChainSyncView {
    bool found{false};
    std::chrono::seconds timeout{0};
    int work_height{-1};
    bool sent_getheaders{false};
    bool protect{false};
};

ChainSyncView ChainSyncState(PeerManager& pm, NodeId id);
int ProtectedOutboundCount(PeerManager& pm);

#endif
