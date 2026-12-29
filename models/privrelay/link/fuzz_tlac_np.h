#ifndef PRIVRELAY_FUZZ_TLAC_NP_H
#define PRIVRELAY_FUZZ_TLAC_NP_H

#include <net_processing.h>
#include <private_broadcast.h>
#include <scheduler.h>

void PrivRelayReattempt(PeerManager& pm, CScheduler& sched);
PrivateBroadcast& PrivRelayStore(PeerManager& pm);

#endif
