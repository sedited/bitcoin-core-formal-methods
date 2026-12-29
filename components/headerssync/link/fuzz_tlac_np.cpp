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

HsPeerView HsPeerState(PeerManager& pm, NodeId id)
{
    HsPeerView v;
    auto& impl = static_cast<PeerManagerImpl&>(pm);
    PeerRef peer = impl.GetPeerRef(id);
    if (!peer) return v;
    v.found = true;
    {
        LOCK(cs_main);
        if (const CNodeState* st = impl.State(id)) {
            v.unk = st->hashLastUnknownBlock;
        }
    }
    {
        LOCK(NetEventsInterface::g_msgproc_mutex);
        v.recent = !(NodeClock::now() - peer->m_last_getheaders_timestamp > HEADERS_RESPONSE_TIME);
    }
    LOCK(peer->m_headers_sync_mutex);
    if (peer->m_headers_sync) v.sync = std::make_unique<HeadersSyncState>(*peer->m_headers_sync);
    return v;
}

bool HsOutProtected(PeerManager& pm, NodeId id)
{
    LOCK(cs_main);
    const CNodeState* st = static_cast<PeerManagerImpl&>(pm).State(id);
    return st != nullptr && st->m_chain_sync.m_protect;
}
