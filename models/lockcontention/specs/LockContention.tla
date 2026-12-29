---- MODULE LockContention ----
EXTENDS Naturals, FiniteSets, TLC, Util

CONSTANTS
    MaxSteps, Mut, DiskLen, PublishLen, FixDiskOffLock,
    CostPing, CostTx, CostOrph, CostHdr, CostGbt,
    WirePing, WireTx, WireOrph, WireHdr, WireGbt,
    MemPing, MemTxPersist, MemTxTrans, MemOrphPersist, MemOrphTrans, MemHdrTrans, MemGbtPersist, MemGbtTrans

VARIABLES held, orderViol, ownerOk, csMainCount, mpCsCount, vNodesCount, csUnits, maxHoldUnit, wireUnits, persistMemUnits, peakMemUnits, lastMsg, steps,
    netState, openState, valPhase, valLeft, netWait, tpc, released
connVars == <<netState, openState, valPhase, valLeft, netWait>>
threadVars == <<tpc, released>>
vars == <<held, orderViol, ownerOk, csMainCount, mpCsCount, vNodesCount, csUnits, maxHoldUnit, wireUnits, persistMemUnits, peakMemUnits, lastMsg, steps, connVars, threadVars>>

Locks == {"msgproc", "cs_main", "mempool_cs", "cs_vNodes"}
Threads == {"msghand", "net", "rpc", "val", "opencon"}
ThreadPcs == {
    "idle", "mh_msg", "mh_cs", "mh_mp", "mh_vn", "mh_mp_bad", "mh_cs_bad",
    "net_cs", "net_vn",
    "rpc_cs", "rpc_mp", "rpc_cs_rel", "rpc_mp_only",
    "val_cs", "val_mp", "val_cs_rel",
    "oc_cs"
}

Rank(l) ==
    IF l = "msgproc" THEN 1
    ELSE IF l = "cs_main" THEN 2
    ELSE IF l = "mempool_cs" THEN 3
    ELSE 4

Init ==
    /\ held = [l \in Locks |-> "none"]
    /\ orderViol = FALSE
    /\ ownerOk = TRUE
    /\ csMainCount = 0
    /\ mpCsCount = 0
    /\ vNodesCount = 0
    /\ csUnits = 0
    /\ maxHoldUnit = 0
    /\ wireUnits = 0
    /\ persistMemUnits = 0
    /\ peakMemUnits = 0
    /\ lastMsg = "none"
    /\ steps = 0
    /\ netState = "run"
    /\ openState = "idle"
    /\ valPhase = "idle"
    /\ valLeft = 0
    /\ netWait = 0
    /\ tpc = [t \in Threads |-> "idle"]
    /\ released = FALSE

MsgPing ==
    /\ steps < MaxSteps
    /\ \A l \in Locks : held[l] = "none"
    /\ csMainCount' = IF Mut = "ping_no_csmain" THEN csMainCount ELSE csMainCount + 1
    /\ mpCsCount' = IF Mut = "ping_mpcs" THEN mpCsCount + 1 ELSE mpCsCount
    /\ vNodesCount' = vNodesCount
    /\ csUnits' = csUnits + CostPing
    /\ maxHoldUnit' = Max(maxHoldUnit, CostPing)
    /\ wireUnits' = wireUnits + WirePing
    /\ peakMemUnits' = Max(peakMemUnits, persistMemUnits + MemPing)
    /\ lastMsg' = "ping"
    /\ steps' = steps + 1
    /\ UNCHANGED <<held, orderViol, ownerOk, persistMemUnits, connVars, threadVars>>

MsgTxValid ==
    /\ steps < MaxSteps
    /\ \A l \in Locks : held[l] = "none"
    /\ csMainCount' = IF Mut = "tx_no_csmain" THEN csMainCount ELSE csMainCount + 1
    /\ mpCsCount' = IF Mut = "tx_no_mpcs" THEN mpCsCount ELSE mpCsCount + 1
    /\ vNodesCount' = vNodesCount
    /\ csUnits' = csUnits + CostTx
    /\ maxHoldUnit' = Max(maxHoldUnit, CostTx)
    /\ wireUnits' = wireUnits + WireTx
    /\ LET np == persistMemUnits + MemTxPersist
       IN /\ persistMemUnits' = np
          /\ peakMemUnits' = Max(peakMemUnits, np + MemTxTrans)
    /\ orderViol' = IF Mut = "order_inv" THEN TRUE ELSE orderViol
    /\ lastMsg' = "tx_valid"
    /\ steps' = steps + 1
    /\ UNCHANGED <<held, ownerOk, connVars, threadVars>>

MsgTxOrphan ==
    /\ steps < MaxSteps
    /\ \A l \in Locks : held[l] = "none"
    /\ csMainCount' = csMainCount + 1
    /\ mpCsCount' = mpCsCount + 1
    /\ vNodesCount' = vNodesCount
    /\ csUnits' = csUnits + CostOrph
    /\ maxHoldUnit' = Max(maxHoldUnit, CostOrph)
    /\ wireUnits' = wireUnits + WireOrph
    /\ LET np == persistMemUnits + MemOrphPersist
       IN /\ persistMemUnits' = np
          /\ peakMemUnits' = Max(peakMemUnits, np + MemOrphTrans)
    /\ lastMsg' = "tx_orphan"
    /\ steps' = steps + 1
    /\ UNCHANGED <<held, orderViol, ownerOk, connVars, threadVars>>

MsgHeaders ==
    /\ steps < MaxSteps
    /\ \A l \in Locks : held[l] = "none"
    /\ csMainCount' = csMainCount + 1
    /\ mpCsCount' = mpCsCount
    /\ vNodesCount' = vNodesCount
    /\ csUnits' = csUnits + CostHdr
    /\ maxHoldUnit' = Max(maxHoldUnit, CostHdr)
    /\ wireUnits' = wireUnits + WireHdr
    /\ peakMemUnits' = Max(peakMemUnits, persistMemUnits + MemHdrTrans)
    /\ lastMsg' = "headers"
    /\ steps' = steps + 1
    /\ UNCHANGED <<held, orderViol, ownerOk, persistMemUnits, connVars, threadVars>>

MsgGetBlockTxn ==
    /\ steps < MaxSteps
    /\ \A l \in Locks : held[l] = "none"
    /\ csMainCount' = csMainCount + 1
    /\ mpCsCount' = mpCsCount
    /\ vNodesCount' = vNodesCount
    /\ csUnits' = csUnits + CostGbt
    /\ maxHoldUnit' = Max(maxHoldUnit, CostGbt)
    /\ wireUnits' = wireUnits + WireGbt
    /\ LET np == persistMemUnits + MemGbtPersist
       IN /\ persistMemUnits' = np
          /\ peakMemUnits' = Max(peakMemUnits, np + MemGbtTrans)
    /\ lastMsg' = "getblocktxn"
    /\ steps' = steps + 1
    /\ UNCHANGED <<held, orderViol, ownerOk, connVars, threadVars>>

RpcMempoolRead ==
    /\ steps < MaxSteps
    /\ \A l \in Locks : held[l] = "none"
    /\ csMainCount' = csMainCount
    /\ mpCsCount' = mpCsCount + 1
    /\ vNodesCount' = vNodesCount
    /\ csUnits' = csUnits
    /\ maxHoldUnit' = maxHoldUnit
    /\ wireUnits' = wireUnits
    /\ lastMsg' = "rpc_mp"
    /\ steps' = steps + 1
    /\ UNCHANGED <<held, orderViol, ownerOk, persistMemUnits, peakMemUnits, connVars, threadVars>>

NetForEachNode ==
    /\ steps < MaxSteps
    /\ netState = "run"
    /\ \A l \in Locks : held[l] = "none"
    /\ csMainCount' = csMainCount
    /\ mpCsCount' = mpCsCount
    /\ vNodesCount' = vNodesCount + 1
    /\ csUnits' = csUnits
    /\ maxHoldUnit' = maxHoldUnit
    /\ wireUnits' = wireUnits
    /\ lastMsg' = "net_nodes"
    /\ steps' = steps + 1
    /\ UNCHANGED <<held, orderViol, ownerOk, persistMemUnits, peakMemUnits, connVars, threadVars>>

CsMainBusy(t) == held["cs_main"] \notin {"none", t}

NetWaitTick == IF netState # "run" /\ held["cs_main"] = "msghand" THEN netWait + 1 ELSE netWait

ValBegin ==
    /\ steps < MaxSteps
    /\ valPhase = "idle"
    /\ IF FixDiskOffLock
       THEN UNCHANGED held
       ELSE /\ held["cs_main"] = "none"
            /\ held' = [held EXCEPT !["cs_main"] = "msghand"]
    /\ valPhase' = "disk"
    /\ valLeft' = DiskLen
    /\ steps' = steps + 1
    /\ UNCHANGED <<orderViol, ownerOk, csMainCount, mpCsCount, vNodesCount, csUnits, maxHoldUnit, wireUnits, persistMemUnits, peakMemUnits, lastMsg, netState, openState, netWait, threadVars>>

ValDisk ==
    /\ steps < MaxSteps
    /\ valPhase = "disk"
    /\ valLeft > 0
    /\ valLeft' = valLeft - 1
    /\ netWait' = NetWaitTick
    /\ steps' = steps + 1
    /\ UNCHANGED <<held, orderViol, ownerOk, csMainCount, mpCsCount, vNodesCount, csUnits, maxHoldUnit, wireUnits, persistMemUnits, peakMemUnits, lastMsg, netState, openState, valPhase, threadVars>>

ValPublish ==
    /\ steps < MaxSteps
    /\ valPhase = "disk"
    /\ valLeft = 0
    /\ IF FixDiskOffLock
       THEN /\ held["cs_main"] = "none"
            /\ held' = [held EXCEPT !["cs_main"] = "msghand"]
       ELSE UNCHANGED held
    /\ valPhase' = "publish"
    /\ valLeft' = PublishLen
    /\ steps' = steps + 1
    /\ UNCHANGED <<orderViol, ownerOk, csMainCount, mpCsCount, vNodesCount, csUnits, maxHoldUnit, wireUnits, persistMemUnits, peakMemUnits, lastMsg, netState, openState, netWait, threadVars>>

ValMem ==
    /\ steps < MaxSteps
    /\ valPhase = "publish"
    /\ valLeft > 0
    /\ valLeft' = valLeft - 1
    /\ netWait' = NetWaitTick
    /\ steps' = steps + 1
    /\ UNCHANGED <<held, orderViol, ownerOk, csMainCount, mpCsCount, vNodesCount, csUnits, maxHoldUnit, wireUnits, persistMemUnits, peakMemUnits, lastMsg, netState, openState, valPhase, threadVars>>

ValEnd ==
    /\ steps < MaxSteps
    /\ valPhase = "publish"
    /\ valLeft = 0
    /\ ownerOk' = (ownerOk /\ held["cs_main"] = "msghand")
    /\ held' = [held EXCEPT !["cs_main"] = "none"]
    /\ valPhase' = "idle"
    /\ netWait' = 0
    /\ steps' = steps + 1
    /\ UNCHANGED <<orderViol, csMainCount, mpCsCount, vNodesCount, csUnits, maxHoldUnit, wireUnits, persistMemUnits, peakMemUnits, lastMsg, netState, openState, valLeft, threadVars>>

NetReapBlock ==
    /\ steps < MaxSteps
    /\ netState = "run"
    /\ CsMainBusy("net")
    /\ netState' = "reap"
    /\ steps' = steps + 1
    /\ UNCHANGED <<held, orderViol, ownerOk, csMainCount, mpCsCount, vNodesCount, csUnits, maxHoldUnit, wireUnits, persistMemUnits, peakMemUnits, lastMsg, openState, valPhase, valLeft, netWait, threadVars>>

NetReap ==
    /\ steps < MaxSteps
    /\ netState \in {"run", "reap"}
    /\ (Mut \in {"reap_no_csmain", "reap_no_block"} \/ held["cs_main"] = "none")
    /\ netState' = "run"
    /\ netWait' = 0
    /\ csMainCount' = IF Mut = "reap_no_csmain" THEN csMainCount ELSE csMainCount + 1
    /\ steps' = steps + 1
    /\ UNCHANGED <<held, orderViol, ownerOk, mpCsCount, vNodesCount, csUnits, maxHoldUnit, wireUnits, persistMemUnits, peakMemUnits, lastMsg, openState, valPhase, valLeft, threadVars>>

NetAcceptBlock ==
    /\ steps < MaxSteps
    /\ netState = "run"
    /\ CsMainBusy("net")
    /\ netState' = "accept"
    /\ steps' = steps + 1
    /\ UNCHANGED <<held, orderViol, ownerOk, csMainCount, mpCsCount, vNodesCount, csUnits, maxHoldUnit, wireUnits, persistMemUnits, peakMemUnits, lastMsg, openState, valPhase, valLeft, netWait, threadVars>>

NetAccept ==
    /\ steps < MaxSteps
    /\ netState \in {"run", "accept"}
    /\ (Mut = "init_no_csmain" \/ held["cs_main"] = "none")
    /\ netState' = "run"
    /\ netWait' = 0
    /\ csMainCount' = IF Mut = "init_no_csmain" THEN csMainCount ELSE csMainCount + 1
    /\ steps' = steps + 1
    /\ UNCHANGED <<held, orderViol, ownerOk, mpCsCount, vNodesCount, csUnits, maxHoldUnit, wireUnits, persistMemUnits, peakMemUnits, lastMsg, openState, valPhase, valLeft, threadVars>>

OpenInitBlock ==
    /\ steps < MaxSteps
    /\ openState = "idle"
    /\ CsMainBusy("opencon")
    /\ openState' = "init"
    /\ steps' = steps + 1
    /\ UNCHANGED <<held, orderViol, ownerOk, csMainCount, mpCsCount, vNodesCount, csUnits, maxHoldUnit, wireUnits, persistMemUnits, peakMemUnits, lastMsg, netState, valPhase, valLeft, netWait, threadVars>>

OpenInit ==
    /\ steps < MaxSteps
    /\ (Mut = "init_no_csmain" \/ held["cs_main"] = "none")
    /\ openState' = "idle"
    /\ csMainCount' = IF Mut = "init_no_csmain" THEN csMainCount ELSE csMainCount + 1
    /\ steps' = steps + 1
    /\ UNCHANGED <<held, orderViol, ownerOk, mpCsCount, vNodesCount, csUnits, maxHoldUnit, wireUnits, persistMemUnits, peakMemUnits, lastMsg, netState, valPhase, valLeft, netWait, threadVars>>

AcquireLock(t, l, nextPc) ==
    /\ held[l] = "none"
    /\ held' = [held EXCEPT ![l] = t]
    /\ orderViol' = (orderViol \/ (\E l2 \in Locks : held[l2] = t /\ Rank(l2) >= Rank(l)))
    /\ tpc' = [tpc EXCEPT ![t] = nextPc]
    /\ UNCHANGED <<ownerOk, csMainCount, mpCsCount, vNodesCount, csUnits, maxHoldUnit, wireUnits, persistMemUnits, peakMemUnits, lastMsg, steps, connVars, released>>

ReleaseLock(t, l, nextPc) ==
    /\ held' = [held EXCEPT ![l] = "none"]
    /\ ownerOk' = (ownerOk /\ held[l] = t)
    /\ tpc' = [tpc EXCEPT ![t] = nextPc]
    /\ released' = TRUE
    /\ UNCHANGED <<orderViol, csMainCount, mpCsCount, vNodesCount, csUnits, maxHoldUnit, wireUnits, persistMemUnits, peakMemUnits, lastMsg, steps, connVars>>

MhEnter == tpc["msghand"] = "idle" /\ AcquireLock("msghand", "msgproc", "mh_msg")
MhCs == tpc["msghand"] = "mh_msg" /\ Mut # "order_inv" /\ AcquireLock("msghand", "cs_main", "mh_cs")
MhMp == tpc["msghand"] = "mh_cs" /\ AcquireLock("msghand", "mempool_cs", "mh_mp")
MhVn == tpc["msghand"] = "mh_mp" /\ AcquireLock("msghand", "cs_vNodes", "mh_vn")
MhBadMp == tpc["msghand"] = "mh_msg" /\ Mut = "order_inv" /\ AcquireLock("msghand", "mempool_cs", "mh_mp_bad")
MhBadCs == tpc["msghand"] = "mh_mp_bad" /\ AcquireLock("msghand", "cs_main", "mh_cs_bad")
MhRelVn == tpc["msghand"] = "mh_vn" /\ ReleaseLock("msghand", "cs_vNodes", "mh_mp")
MhRelMp == tpc["msghand"] = "mh_mp" /\ ReleaseLock("msghand", "mempool_cs", "mh_cs")
MhRelCs == tpc["msghand"] = "mh_cs" /\ ReleaseLock("msghand", "cs_main", "mh_msg")
MhRelMsg == tpc["msghand"] = "mh_msg" /\ ReleaseLock("msghand", "msgproc", "idle")
MhBadRelCs == tpc["msghand"] = "mh_cs_bad" /\ ReleaseLock("msghand", "cs_main", "mh_mp_bad")
MhBadRelMp == tpc["msghand"] = "mh_mp_bad" /\ ReleaseLock("msghand", "mempool_cs", "mh_msg")

NetAcqCs == tpc["net"] = "idle" /\ AcquireLock("net", "cs_main", "net_cs")
NetRelCs == tpc["net"] = "net_cs" /\ ReleaseLock("net", "cs_main", "idle")
NetAcqVn == tpc["net"] = "idle" /\ AcquireLock("net", "cs_vNodes", "net_vn")
NetRelVn == tpc["net"] = "net_vn" /\ ReleaseLock("net", "cs_vNodes", "idle")

RpcAcqCs == tpc["rpc"] = "idle" /\ AcquireLock("rpc", "cs_main", "rpc_cs")
RpcAcqMp == tpc["rpc"] = "rpc_cs" /\ AcquireLock("rpc", "mempool_cs", "rpc_mp")
RpcRelMp == tpc["rpc"] = "rpc_mp" /\ ReleaseLock("rpc", "mempool_cs", "rpc_cs_rel")
RpcRelCs == tpc["rpc"] = "rpc_cs_rel" /\ ReleaseLock("rpc", "cs_main", "idle")
RpcAcqMpOnly == tpc["rpc"] = "idle" /\ AcquireLock("rpc", "mempool_cs", "rpc_mp_only")
RpcRelMpOnly == tpc["rpc"] = "rpc_mp_only" /\ ReleaseLock("rpc", "mempool_cs", "idle")
RpcBadRelMp == tpc["rpc"] = "idle" /\ Mut = "owner_inv" /\ ReleaseLock("rpc", "mempool_cs", "idle")

ValAcqCs == tpc["val"] = "idle" /\ AcquireLock("val", "cs_main", "val_cs")
ValAcqMp == tpc["val"] = "val_cs" /\ AcquireLock("val", "mempool_cs", "val_mp")
ValRelMp == tpc["val"] = "val_mp" /\ ReleaseLock("val", "mempool_cs", "val_cs_rel")
ValRelCs == tpc["val"] = "val_cs_rel" /\ ReleaseLock("val", "cs_main", "idle")

OcAcqCs == tpc["opencon"] = "idle" /\ AcquireLock("opencon", "cs_main", "oc_cs")
OcRelCs == tpc["opencon"] = "oc_cs" /\ ReleaseLock("opencon", "cs_main", "idle")

Next ==
    \/ MsgPing
    \/ MsgTxValid
    \/ MsgTxOrphan
    \/ MsgHeaders
    \/ MsgGetBlockTxn
    \/ RpcMempoolRead
    \/ NetForEachNode

ConnNext ==
    \/ ValBegin
    \/ ValDisk
    \/ ValPublish
    \/ ValMem
    \/ ValEnd
    \/ NetReapBlock
    \/ NetReap
    \/ NetAcceptBlock
    \/ NetAccept
    \/ OpenInitBlock
    \/ OpenInit

FullNext ==
    \/ MhEnter \/ MhCs \/ MhMp \/ MhVn \/ MhBadMp \/ MhBadCs
    \/ MhRelVn \/ MhRelMp \/ MhRelCs \/ MhRelMsg \/ MhBadRelCs \/ MhBadRelMp
    \/ NetAcqCs \/ NetRelCs \/ NetAcqVn \/ NetRelVn
    \/ RpcAcqCs \/ RpcAcqMp \/ RpcRelMp \/ RpcRelCs \/ RpcAcqMpOnly \/ RpcRelMpOnly \/ RpcBadRelMp
    \/ ValAcqCs \/ ValAcqMp \/ ValRelMp \/ ValRelCs
    \/ OcAcqCs \/ OcRelCs

Spec == Init /\ [][Next]_vars

FullSpec == Init /\ [][FullNext]_vars

ConnSpec == Init /\ [][ConnNext]_vars

TypeOK ==
    /\ held \in [Locks -> Threads \cup {"none"}]
    /\ orderViol \in BOOLEAN
    /\ ownerOk \in BOOLEAN
    /\ csMainCount \in Nat
    /\ mpCsCount \in Nat
    /\ vNodesCount \in Nat
    /\ csUnits \in Nat
    /\ maxHoldUnit \in Nat
    /\ wireUnits \in Nat
    /\ persistMemUnits \in Nat
    /\ peakMemUnits \in Nat
    /\ lastMsg \in {"none", "ping", "tx_valid", "tx_orphan", "headers", "getblocktxn", "rpc_mp", "net_nodes"}
    /\ steps \in 0..MaxSteps
    /\ netState \in {"run", "reap", "accept"}
    /\ openState \in {"idle", "init"}
    /\ valPhase \in {"idle", "disk", "publish"}
    /\ valLeft \in Nat
    /\ netWait \in Nat
    /\ tpc \in [Threads -> ThreadPcs]
    /\ released \in BOOLEAN

TotalCsUnits == csUnits
MaxHoldUnits == maxHoldUnit
PeakMemMiB == peakMemUnits

LockOrderOK == ~orderViol

LockOwnershipOK == ownerOk

PingZeroMpCs == lastMsg = "ping" => mpCsCount = 0 \/ steps > 1

HandlerLocksMatch ==
    [][ /\ (MsgPing => csMainCount' = csMainCount + 1 /\ mpCsCount' = mpCsCount /\ vNodesCount' = vNodesCount)
        /\ (MsgTxValid => csMainCount' = csMainCount + 1 /\ mpCsCount' = mpCsCount + 1 /\ vNodesCount' = vNodesCount)
        /\ (MsgTxOrphan => csMainCount' = csMainCount + 1 /\ mpCsCount' = mpCsCount + 1 /\ vNodesCount' = vNodesCount)
        /\ (MsgHeaders => csMainCount' = csMainCount + 1 /\ mpCsCount' = mpCsCount /\ vNodesCount' = vNodesCount)
        /\ (MsgGetBlockTxn => csMainCount' = csMainCount + 1 /\ mpCsCount' = mpCsCount /\ vNodesCount' = vNodesCount)
        /\ (RpcMempoolRead => csMainCount' = csMainCount /\ mpCsCount' = mpCsCount + 1 /\ vNodesCount' = vNodesCount)
        /\ (NetForEachNode => csMainCount' = csMainCount /\ mpCsCount' = mpCsCount /\ vNodesCount' = vNodesCount + 1) ]_vars

NetNeverWaitsCsMain == netState = "run"

NetWaitBounded == netWait <= PublishLen

WNoContention == ~(csMainCount > 0 /\ mpCsCount > 0)
WNoFullLockChain == ~(\E t \in Threads : held["msgproc"] = t /\ held["cs_main"] = t /\ held["mempool_cs"] = t /\ held["cs_vNodes"] = t)
WNoRelease == ~(released /\ \A l \in Locks : held[l] = "none")
WNoOrphan == lastMsg # "tx_orphan"
WNoHeaders == lastMsg # "headers"
WNoGbt == lastMsg # "getblocktxn"
WNoRpcMp == lastMsg # "rpc_mp"
WNoNetNodes == lastMsg # "net_nodes"

====
