#ifndef BLOCKDOWNLOAD_FUZZ_TLAC_NP_H
#define BLOCKDOWNLOAD_FUZZ_TLAC_NP_H

#include <net.h>
#include <net_processing.h>
#include <uint256.h>

#include <optional>

std::optional<bool> BdStalling(PeerManager& pm, NodeId id);
std::optional<uint256> BdUnknownBlock(PeerManager& pm, NodeId id);

#endif
