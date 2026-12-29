#ifndef HEADERSSYNC_FUZZ_TLAC_NP_H
#define HEADERSSYNC_FUZZ_TLAC_NP_H

#include <net.h>
#include <net_processing.h>
#include <uint256.h>

#include <memory>

class HeadersSyncState;

struct HsPeerView {
    bool found{false};
    bool recent{false};
    uint256 unk{};
    std::unique_ptr<HeadersSyncState> sync;
};

HsPeerView HsPeerState(PeerManager& pm, NodeId id);
bool HsOutProtected(PeerManager& pm, NodeId id);

#endif
