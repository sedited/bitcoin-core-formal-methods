#include <addrman.h>
#include <arith_uint256.h>
#include <banman.h>
#include <blockencodings.h>
#include <blockfilter.h>
#include <chain.h>
#include <chainparams.h>
#include <common/bloom.h>
#include <consensus/amount.h>
#include <consensus/params.h>
#include <consensus/validation.h>
#include <core_memusage.h>
#include <crypto/siphash.h>
#include <deploymentstatus.h>
#include <flatfile.h>
#include <index/blockfilterindex.h>
#include <kernel/types.h>
#include <logging.h>
#include <merkleblock.h>
#include <net.h>
#include <net_permissions.h>
#include <net_processing.h>
#include <netaddress.h>
#include <netbase.h>
#include <netmessagemaker.h>
#include <node/blockstorage.h>
#include <node/connection_types.h>
#include <node/protocol_version.h>
#include <node/timeoffsets.h>
#include <node/txdownloadman.h>
#include <node/txorphanage.h>
#include <node/txreconciliation.h>
#include <node/warnings.h>
#include <policy/feerate.h>
#include <policy/fees/block_policy_estimator.h>
#include <policy/packages.h>
#include <policy/policy.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <private_broadcast.h>
#include <protocol.h>
#include <random.h>
#include <scheduler.h>
#include <script/script.h>
#include <serialize.h>
#include <span.h>
#include <streams.h>
#include <sync.h>
#include <tinyformat.h>
#include <txmempool.h>
#include <uint256.h>
#include <util/bitdeque.h>
#include <util/check.h>
#include <util/hasher.h>
#include <util/strencodings.h>
#include <util/time.h>
#include <util/tokenbucket.h>
#include <util/trace.h>
#include <validation.h>

#include <algorithm>
#include <array>
#include <atomic>
#include <compare>
#include <cstddef>
#include <deque>
#include <exception>
#include <functional>
#include <future>
#include <initializer_list>
#include <iterator>
#include <limits>
#include <list>
#include <map>
#include <memory>
#include <optional>
#include <queue>
#include <ranges>
#include <ratio>
#include <set>
#include <span>
#include <typeinfo>
#include <unordered_set>
#include <utility>
#include <vector>

#include "fuzz_tlac_np.h"

#define private public
#include <net_processing.cpp>
#undef private

ChainSyncView ChainSyncState(PeerManager& pm, NodeId id)
{
    ChainSyncView v;
    auto& impl = static_cast<PeerManagerImpl&>(pm);
    LOCK(cs_main);
    const CNodeState* st = impl.State(id);
    if (!st) return v;
    v.found = true;
    v.timeout = st->m_chain_sync.m_timeout;
    v.work_height = st->m_chain_sync.m_work_header ? st->m_chain_sync.m_work_header->nHeight : -1;
    v.sent_getheaders = st->m_chain_sync.m_sent_getheaders;
    v.protect = st->m_chain_sync.m_protect;
    return v;
}

int ProtectedOutboundCount(PeerManager& pm)
{
    auto& impl = static_cast<PeerManagerImpl&>(pm);
    LOCK(cs_main);
    return impl.m_outbound_peers_with_protect_from_disconnect;
}
