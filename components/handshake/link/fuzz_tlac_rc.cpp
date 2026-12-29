#include <common/system.h>
#include <net.h>
#include <sync.h>
#include <util/check.h>
#include <util/log.h>
#include <util/not_null.h>

#include <memory>
#include <tuple>
#include <unordered_map>
#include <variant>

class TxReconciliationTracker;
int HsReconState(const TxReconciliationTracker* tracker, NodeId id);

#define private public
#include <node/txreconciliation.cpp>
#undef private

int HsReconState(const TxReconciliationTracker* tracker, NodeId id)
{
    if (!tracker) return 0;
    LOCK(tracker->m_impl->m_txreconciliation_mutex);
    auto it = tracker->m_impl->m_states.find(id);
    if (it == tracker->m_impl->m_states.end()) return 0;
    return std::holds_alternative<TxReconciliationState>(it->second) ? 2 : 1;
}
