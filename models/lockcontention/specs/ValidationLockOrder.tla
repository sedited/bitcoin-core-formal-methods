---- MODULE ValidationLockOrder ----
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS
  LimitThresh,
  MaxQueue,
  Mut

VARIABLES
  held,
  waitLock,
  waitBarrier,
  pc,
  viQueue,
  orderViol,
  ownerOk,
  syncPrecondViol,
  barrierPrecondViol

vars == <<held, waitLock, waitBarrier, pc, viQueue,
          orderViol, ownerOk, syncPrecondViol, barrierPrecondViol>>

Threads == {"msghand", "b-scheduler", "net", "rpc", "val"}

Locks == {
  "msgproc",
  "chainstate",
  "cs_main",
  "mempool_cs",
  "tx_download",
  "peer_mutex",
  "cs_wallet",
  "fee_est",
  "cs_vNodes"
}

Subs == {"peerman", "fee_est", "base_index", "wallet"}

AsyncKinds == {
  "TxAdded",
  "TxRemoved",
  "ChainStateFlushed",
  "MempoolRemovedForBlock",
  "BlockConnected",
  "BlockDisconnected",
  "UpdatedBlockTip"
}

SyncKinds == {
  "ActiveTipChange",
  "BlockChecked",
  "NewPoWValidBlock"
}

AbcAsyncKinds == {
  "ChainStateFlushed",
  "MempoolRemovedForBlock",
  "BlockConnected",
  "UpdatedBlockTip"
}

Pcs == {
  "idle",
  "mh_blk_msg",
  "mh_accept_cs",
  "mh_pow_vn",
  "mh_abc_enter",
  "mh_abc_limit",
  "mh_abc_cs",
  "mh_abc_mp",
  "mh_abc_connect",
  "mh_abc_tip",
  "mh_abc_done",
  "mh_tx_msg",
  "mh_tx_dl",
  "mh_tx_dl_done",
  "mh_tx_cs",
  "mh_tx_enq",
  "val_inv_limit",
  "val_inv_cs",
  "val_inv_mp",
  "val_inv_disc",
  "val_inv_tip",
  "val_inv_done",
  "rpc_w_rel",
  "rpc_w_sync",
  "rpc_cs_rel",
  "rpc_cs_sync",
  "rpc_read_cs",
  "rpc_read_mp",
  "rpc_read_done",
  "rpc_fee_done",
  "bs_txdl",
  "bs_peer",
  "bs_fee_cs",
  "bs_fee_est",
  "bs_idx_cs",
  "bs_wal_w",
  "bs_wal_cs",
  "bs_wal_mp",
  "bs_bad_cs",
  "bs_done",
  "net_peer_done",
  "net_vn_done"
}

ViAsyncActive == pc["b-scheduler"] # "idle"

SyncActiveNow ==
  \/ pc["msghand"] \in {"mh_pow_vn", "mh_abc_tip", "mh_abc_done"}
  \/ pc["val"] \in {"val_inv_tip", "val_inv_done"}

VS == INSTANCE ValidationSignals_If WITH
  VsSubs <- Subs,
  VsAsyncKinds <- AsyncKinds,
  VsSyncKinds <- SyncKinds,
  VsLimitThresh <- LimitThresh,
  absSubs <- Subs,
  absQueue <- viQueue,
  absAsyncActive <- ViAsyncActive,
  absSyncActive <- SyncActiveNow,
  absStopped <- FALSE

Rank(l) ==
  IF l = "msgproc" THEN 1
  ELSE IF l = "chainstate" THEN 2
  ELSE IF l = "cs_wallet" THEN 3
  ELSE IF l = "cs_main" THEN 4
  ELSE IF l = "tx_download" THEN 5
  ELSE IF l = "mempool_cs" THEN 6
  ELSE IF l = "fee_est" THEN 7
  ELSE IF l = "peer_mutex" THEN 8
  ELSE 9

BschedLocks ==
  IF Mut = "bsched_chainstate_deadlock"
  THEN {"tx_download", "peer_mutex", "cs_main", "fee_est", "cs_wallet", "mempool_cs", "chainstate"}
  ELSE {"tx_download", "peer_mutex", "cs_main", "fee_est", "cs_wallet", "mempool_cs"}

QueueDrained == VS!VsQueueLen(viQueue) = 0 /\ ~ViAsyncActive

WaitsOn(t1, t2) ==
  \/ (waitLock[t1] # "none" /\ held[waitLock[t1]] = t2)
  \/ (waitBarrier[t1] /\ t2 = "b-scheduler" /\ ~QueueDrained)

Wait2(a, b) ==
  WaitsOn(a, b) \/ \E m \in Threads : WaitsOn(a, m) /\ WaitsOn(m, b)

Wait4(a, b) ==
  Wait2(a, b) \/ \E m \in Threads : Wait2(a, m) /\ Wait2(m, b)

HasDeadlockCycle ==
  \E t \in Threads :
    Wait4(t, t) \/ \E m \in Threads : Wait4(t, m) /\ WaitsOn(m, t)

TryAcquire(t, l, nextPc) ==
  /\ ~waitBarrier[t]
  /\ IF held[l] = "none" THEN
       /\ held' = [held EXCEPT ![l] = t]
       /\ waitLock' = [waitLock EXCEPT ![t] = "none"]
       /\ orderViol' = (orderViol \/ (\E l2 \in Locks : held[l2] = t /\ Rank(l2) >= Rank(l)))
       /\ pc' = [pc EXCEPT ![t] = nextPc]
     ELSE
       /\ waitLock[t] = "none"
       /\ waitLock' = [waitLock EXCEPT ![t] = l]
       /\ UNCHANGED <<held, orderViol, pc>>

ReleaseOne(t, l, nextPc) ==
  /\ waitLock[t] = "none"
  /\ ~waitBarrier[t]
  /\ ownerOk' = (ownerOk /\ held[l] = t)
  /\ held' = [held EXCEPT ![l] = "none"]
  /\ pc' = [pc EXCEPT ![t] = nextPc]
  /\ UNCHANGED <<waitLock, orderViol>>

ReleaseAllHeld(t, nextPc) ==
  /\ waitLock[t] = "none"
  /\ ~waitBarrier[t]
  /\ held' = [l \in Locks |-> IF held[l] = t THEN "none" ELSE held[l]]
  /\ pc' = [pc EXCEPT ![t] = nextPc]
  /\ UNCHANGED <<waitLock, orderViol, ownerOk>>

EnqMaybe(k) ==
  IF VS!VsQueueLen(viQueue) < MaxQueue
  THEN VS!VsEnqueue(viQueue, k)
  ELSE viQueue

Init ==
  /\ held = [l \in Locks |-> "none"]
  /\ waitLock = [t \in Threads |-> "none"]
  /\ waitBarrier = [t \in Threads |-> FALSE]
  /\ pc = [t \in Threads |-> "idle"]
  /\ viQueue = <<>>
  /\ orderViol = FALSE
  /\ ownerOk = TRUE
  /\ syncPrecondViol = FALSE
  /\ barrierPrecondViol = FALSE

MhStartBlock ==
  /\ pc["msghand"] = "idle"
  /\ TryAcquire("msghand", "msgproc", "mh_blk_msg")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

MhAcceptCs ==
  /\ pc["msghand"] = "mh_blk_msg"
  /\ TryAcquire("msghand", "cs_main", "mh_accept_cs")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

MhNewPowValid ==
  /\ pc["msghand"] = "mh_accept_cs"
  /\ TryAcquire("msghand", "cs_vNodes", "mh_pow_vn")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

MhNewPowDone ==
  /\ pc["msghand"] = "mh_pow_vn"
  /\ waitLock["msghand"] = "none"
  /\ ~waitBarrier["msghand"]
  /\ ownerOk' = (ownerOk /\ held["cs_vNodes"] = "msghand" /\ held["cs_main"] = "msghand")
  /\ held' = [held EXCEPT !["cs_vNodes"] = "none", !["cs_main"] = "none"]
  /\ pc' = [pc EXCEPT !["msghand"] = "mh_abc_enter"]
  /\ UNCHANGED <<waitLock, waitBarrier, viQueue,
                 orderViol, syncPrecondViol, barrierPrecondViol>>

MhAcceptFailBlockChecked ==
  /\ pc["msghand"] = "mh_accept_cs"
  /\ waitLock["msghand"] = "none"
  /\ ~waitBarrier["msghand"]
  /\ syncPrecondViol' = (syncPrecondViol \/ held["cs_main"] # "msghand" \/ held["peer_mutex"] = "msghand")
  /\ ReleaseAllHeld("msghand", "idle")
  /\ UNCHANGED <<waitBarrier, viQueue, barrierPrecondViol>>

MhAcceptSkipPow ==
  /\ pc["msghand"] = "mh_accept_cs"
  /\ ReleaseOne("msghand", "cs_main", "mh_abc_enter")
  /\ UNCHANGED <<waitBarrier, viQueue, syncPrecondViol, barrierPrecondViol>>

MhAbcEnter ==
  /\ pc["msghand"] = "mh_abc_enter"
  /\ TryAcquire("msghand", "chainstate", "mh_abc_limit")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

MhAbcLimitWait ==
  /\ pc["msghand"] = "mh_abc_limit"
  /\ waitLock["msghand"] = "none"
  /\ ~waitBarrier["msghand"]
  /\ VS!VsOverLimit(viQueue, LimitThresh)
  /\ barrierPrecondViol' = (barrierPrecondViol \/ held["cs_main"] = "msghand")
  /\ waitBarrier' = [waitBarrier EXCEPT !["msghand"] = TRUE]
  /\ UNCHANGED <<held, waitLock, pc, viQueue,
                 orderViol, ownerOk, syncPrecondViol>>

MhAbcLimitDone ==
  /\ pc["msghand"] = "mh_abc_limit"
  /\ waitLock["msghand"] = "none"
  /\ IF waitBarrier["msghand"] THEN
       /\ QueueDrained
       /\ waitBarrier' = [waitBarrier EXCEPT !["msghand"] = FALSE]
       /\ pc' = [pc EXCEPT !["msghand"] = "mh_abc_cs"]
       /\ UNCHANGED barrierPrecondViol
     ELSE
       /\ ~VS!VsOverLimit(viQueue, LimitThresh)
       /\ barrierPrecondViol' = (barrierPrecondViol \/ held["cs_main"] = "msghand")
       /\ pc' = [pc EXCEPT !["msghand"] = "mh_abc_cs"]
       /\ UNCHANGED waitBarrier
  /\ UNCHANGED <<held, waitLock, viQueue,
                 orderViol, ownerOk, syncPrecondViol>>

MhAbcCs ==
  /\ pc["msghand"] = "mh_abc_cs"
  /\ TryAcquire("msghand", "cs_main", "mh_abc_mp")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

MhAbcMp ==
  /\ pc["msghand"] = "mh_abc_mp"
  /\ TryAcquire("msghand", "mempool_cs", "mh_abc_connect")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

MhAbcConnect ==
  /\ pc["msghand"] = "mh_abc_connect"
  /\ waitLock["msghand"] = "none"
  /\ ~waitBarrier["msghand"]
  /\ \E k \in AbcAsyncKinds :
       viQueue' = EnqMaybe(k)
  /\ syncPrecondViol' = (syncPrecondViol \/ held["cs_main"] # "msghand" \/ held["peer_mutex"] = "msghand")
  /\ IF Mut = "activetip_under_mempool" THEN
       /\ pc' = [pc EXCEPT !["msghand"] = "mh_abc_tip"]
       /\ UNCHANGED <<held, ownerOk>>
     ELSE
       /\ ownerOk' = (ownerOk /\ held["mempool_cs"] = "msghand")
       /\ held' = [held EXCEPT !["mempool_cs"] = "none"]
       /\ pc' = [pc EXCEPT !["msghand"] = "mh_abc_tip"]
  /\ UNCHANGED <<waitLock, waitBarrier, orderViol, barrierPrecondViol>>

MhAbcActiveTip ==
  /\ pc["msghand"] = "mh_abc_tip"
  /\ syncPrecondViol' = (syncPrecondViol \/ held["mempool_cs"] = "msghand" \/ held["tx_download"] = "msghand")
  /\ TryAcquire("msghand", "tx_download", "mh_abc_done")
  /\ UNCHANGED <<waitBarrier, viQueue, ownerOk, barrierPrecondViol>>

MhAbcDone ==
  /\ pc["msghand"] = "mh_abc_done"
  /\ ReleaseAllHeld("msghand", "idle")
  /\ UNCHANGED <<waitBarrier, viQueue, syncPrecondViol, barrierPrecondViol>>

MhStartTx ==
  /\ pc["msghand"] = "idle"
  /\ TryAcquire("msghand", "msgproc", "mh_tx_msg")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

MhTxDownloadAcquire ==
  /\ pc["msghand"] = "mh_tx_msg"
  /\ TryAcquire("msghand", "tx_download", "mh_tx_dl")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

MhTxDownloadMp ==
  /\ pc["msghand"] = "mh_tx_dl"
  /\ TryAcquire("msghand", "mempool_cs", "mh_tx_dl_done")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

MhTxDownloadDone ==
  /\ pc["msghand"] = "mh_tx_dl_done"
  /\ ReleaseAllHeld("msghand", "idle")
  /\ UNCHANGED <<waitBarrier, viQueue, syncPrecondViol, barrierPrecondViol>>

MhTxAtmpCs ==
  /\ pc["msghand"] = "mh_tx_msg"
  /\ TryAcquire("msghand", "cs_main", "mh_tx_cs")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

MhTxAtmpMp ==
  /\ pc["msghand"] = "mh_tx_cs"
  /\ TryAcquire("msghand", "mempool_cs", "mh_tx_enq")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

MhTxAtmpEnq ==
  /\ pc["msghand"] = "mh_tx_enq"
  /\ waitLock["msghand"] = "none"
  /\ ~waitBarrier["msghand"]
  /\ \E k \in {"TxAdded", "TxRemoved"} :
       viQueue' = EnqMaybe(k)
  /\ ReleaseAllHeld("msghand", "idle")
  /\ UNCHANGED <<waitBarrier, syncPrecondViol, barrierPrecondViol>>

ValStartInvalidate ==
  /\ pc["val"] = "idle"
  /\ TryAcquire("val", "chainstate", "val_inv_limit")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

ValInvLimitWait ==
  /\ pc["val"] = "val_inv_limit"
  /\ waitLock["val"] = "none"
  /\ ~waitBarrier["val"]
  /\ VS!VsOverLimit(viQueue, LimitThresh)
  /\ barrierPrecondViol' = (barrierPrecondViol \/ held["cs_main"] = "val")
  /\ waitBarrier' = [waitBarrier EXCEPT !["val"] = TRUE]
  /\ UNCHANGED <<held, waitLock, pc, viQueue,
                 orderViol, ownerOk, syncPrecondViol>>

ValInvLimitDone ==
  /\ pc["val"] = "val_inv_limit"
  /\ waitLock["val"] = "none"
  /\ IF waitBarrier["val"] THEN
       /\ QueueDrained
       /\ waitBarrier' = [waitBarrier EXCEPT !["val"] = FALSE]
       /\ pc' = [pc EXCEPT !["val"] = "val_inv_cs"]
       /\ UNCHANGED barrierPrecondViol
     ELSE
       /\ ~VS!VsOverLimit(viQueue, LimitThresh)
       /\ barrierPrecondViol' = (barrierPrecondViol \/ held["cs_main"] = "val")
       /\ pc' = [pc EXCEPT !["val"] = "val_inv_cs"]
       /\ UNCHANGED waitBarrier
  /\ UNCHANGED <<held, waitLock, viQueue,
                 orderViol, ownerOk, syncPrecondViol>>

ValInvCs ==
  /\ pc["val"] = "val_inv_cs"
  /\ TryAcquire("val", "cs_main", "val_inv_mp")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

ValInvMp ==
  /\ pc["val"] = "val_inv_mp"
  /\ TryAcquire("val", "mempool_cs", "val_inv_disc")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

ValInvDisconnect ==
  /\ pc["val"] = "val_inv_disc"
  /\ waitLock["val"] = "none"
  /\ ~waitBarrier["val"]
  /\ \E k \in {"BlockDisconnected", "TxRemoved"} :
       viQueue' = EnqMaybe(k)
  /\ IF Mut = "activetip_under_mempool" THEN
       /\ ownerOk' = (ownerOk /\ held["cs_main"] = "val")
       /\ held' = [held EXCEPT !["cs_main"] = "none"]
       /\ pc' = [pc EXCEPT !["val"] = "val_inv_tip"]
     ELSE
       /\ ownerOk' = (ownerOk /\ held["cs_main"] = "val" /\ held["mempool_cs"] = "val")
       /\ held' = [held EXCEPT !["cs_main"] = "none", !["mempool_cs"] = "none"]
       /\ pc' = [pc EXCEPT !["val"] = "val_inv_tip"]
  /\ UNCHANGED <<waitLock, waitBarrier,
                 orderViol, syncPrecondViol, barrierPrecondViol>>

ValInvActiveTip ==
  /\ pc["val"] = "val_inv_tip"
  /\ syncPrecondViol' = (syncPrecondViol \/ held["mempool_cs"] = "val" \/ held["tx_download"] = "val")
  /\ TryAcquire("val", "tx_download", "val_inv_done")
  /\ UNCHANGED <<waitBarrier, viQueue, ownerOk, barrierPrecondViol>>

ValInvDone ==
  /\ pc["val"] = "val_inv_done"
  /\ ReleaseAllHeld("val", "idle")
  /\ UNCHANGED <<waitBarrier, viQueue, syncPrecondViol, barrierPrecondViol>>

RpcStartWalletSync ==
  /\ pc["rpc"] = "idle"
  /\ TryAcquire("rpc", "cs_wallet", "rpc_w_rel")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

RpcWalletSyncRelease ==
  /\ pc["rpc"] = "rpc_w_rel"
  /\ IF Mut = "sync_under_cswallet" THEN
       /\ waitLock["rpc"] = "none"
       /\ ~waitBarrier["rpc"]
       /\ pc' = [pc EXCEPT !["rpc"] = "rpc_w_sync"]
       /\ UNCHANGED <<held, waitLock, orderViol, ownerOk>>
     ELSE
       ReleaseOne("rpc", "cs_wallet", "rpc_w_sync")
  /\ UNCHANGED <<waitBarrier, viQueue, syncPrecondViol, barrierPrecondViol>>

RpcWalletSyncWait ==
  /\ pc["rpc"] = "rpc_w_sync"
  /\ waitLock["rpc"] = "none"
  /\ ~waitBarrier["rpc"]
  /\ ~QueueDrained
  /\ barrierPrecondViol' = (barrierPrecondViol \/ held["cs_wallet"] = "rpc" \/ held["cs_main"] = "rpc")
  /\ waitBarrier' = [waitBarrier EXCEPT !["rpc"] = TRUE]
  /\ UNCHANGED <<held, waitLock, pc, viQueue,
                 orderViol, ownerOk, syncPrecondViol>>

RpcWalletSyncDone ==
  /\ pc["rpc"] = "rpc_w_sync"
  /\ waitLock["rpc"] = "none"
  /\ QueueDrained
  /\ barrierPrecondViol' = (barrierPrecondViol \/ held["cs_wallet"] = "rpc" \/ held["cs_main"] = "rpc")
  /\ waitBarrier' = [waitBarrier EXCEPT !["rpc"] = FALSE]
  /\ held' = [l \in Locks |-> IF held[l] = "rpc" THEN "none" ELSE held[l]]
  /\ pc' = [pc EXCEPT !["rpc"] = "idle"]
  /\ UNCHANGED <<waitLock, viQueue,
                 orderViol, ownerOk, syncPrecondViol>>

RpcStartIndexOrFeeSync ==
  /\ pc["rpc"] = "idle"
  /\ TryAcquire("rpc", "cs_main", "rpc_cs_rel")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

RpcCsSyncRelease ==
  /\ pc["rpc"] = "rpc_cs_rel"
  /\ IF Mut = "sync_under_csmain" THEN
       /\ waitLock["rpc"] = "none"
       /\ ~waitBarrier["rpc"]
       /\ pc' = [pc EXCEPT !["rpc"] = "rpc_cs_sync"]
       /\ UNCHANGED <<held, waitLock, orderViol, ownerOk>>
     ELSE
       ReleaseOne("rpc", "cs_main", "rpc_cs_sync")
  /\ UNCHANGED <<waitBarrier, viQueue, syncPrecondViol, barrierPrecondViol>>

RpcCsSyncWait ==
  /\ pc["rpc"] = "rpc_cs_sync"
  /\ waitLock["rpc"] = "none"
  /\ ~waitBarrier["rpc"]
  /\ ~QueueDrained
  /\ barrierPrecondViol' = (barrierPrecondViol \/ held["cs_main"] = "rpc")
  /\ waitBarrier' = [waitBarrier EXCEPT !["rpc"] = TRUE]
  /\ UNCHANGED <<held, waitLock, pc, viQueue,
                 orderViol, ownerOk, syncPrecondViol>>

RpcCsSyncDone ==
  /\ pc["rpc"] = "rpc_cs_sync"
  /\ waitLock["rpc"] = "none"
  /\ QueueDrained
  /\ barrierPrecondViol' = (barrierPrecondViol \/ held["cs_main"] = "rpc")
  /\ waitBarrier' = [waitBarrier EXCEPT !["rpc"] = FALSE]
  /\ held' = [l \in Locks |-> IF held[l] = "rpc" THEN "none" ELSE held[l]]
  /\ pc' = [pc EXCEPT !["rpc"] = "idle"]
  /\ UNCHANGED <<waitLock, viQueue,
                 orderViol, ownerOk, syncPrecondViol>>

RpcStartReadWallet ==
  /\ pc["rpc"] = "idle"
  /\ TryAcquire("rpc", "cs_wallet", "rpc_read_cs")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

RpcReadCs ==
  /\ pc["rpc"] = "rpc_read_cs"
  /\ TryAcquire("rpc", "cs_main", "rpc_read_mp")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

RpcReadMp ==
  /\ pc["rpc"] = "rpc_read_mp"
  /\ TryAcquire("rpc", "mempool_cs", "rpc_read_done")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

RpcReadDone ==
  /\ pc["rpc"] = "rpc_read_done"
  /\ ReleaseAllHeld("rpc", "idle")
  /\ UNCHANGED <<waitBarrier, viQueue, syncPrecondViol, barrierPrecondViol>>

RpcStartFeeRead ==
  /\ pc["rpc"] = "idle"
  /\ TryAcquire("rpc", "fee_est", "rpc_fee_done")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

RpcFeeDone ==
  /\ pc["rpc"] = "rpc_fee_done"
  /\ ReleaseOne("rpc", "fee_est", "idle")
  /\ UNCHANGED <<waitBarrier, viQueue, syncPrecondViol, barrierPrecondViol>>

BschedDispatch ==
  /\ pc["b-scheduler"] = "idle"
  /\ waitLock["b-scheduler"] = "none"
  /\ ~waitBarrier["b-scheduler"]
  /\ VS!VsQueueLen(viQueue) > 0
  /\ LET k == VS!VsHead(viQueue)
         nextPc ==
           IF k \in {"BlockConnected", "BlockDisconnected"} THEN
             IF Mut = "bsched_chainstate_deadlock" THEN "bs_bad_cs" ELSE "bs_txdl"
           ELSE IF k = "UpdatedBlockTip" THEN "bs_peer"
           ELSE IF k = "MempoolRemovedForBlock" THEN "bs_fee_cs"
           ELSE IF k = "ChainStateFlushed" THEN "bs_idx_cs"
           ELSE "bs_wal_w"
     IN /\ viQueue' = VS!VsDequeue(viQueue)
        /\ pc' = [pc EXCEPT !["b-scheduler"] = nextPc]
  /\ UNCHANGED <<held, waitLock, waitBarrier, orderViol, ownerOk,
                 syncPrecondViol, barrierPrecondViol>>

BschedTxDl ==
  /\ pc["b-scheduler"] = "bs_txdl"
  /\ "peerman" \in Subs
  /\ TryAcquire("b-scheduler", "tx_download", "bs_done")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

BschedBadChainstate ==
  /\ pc["b-scheduler"] = "bs_bad_cs"
  /\ TryAcquire("b-scheduler", "chainstate", "bs_done")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

BschedPeer ==
  /\ pc["b-scheduler"] = "bs_peer"
  /\ "peerman" \in Subs
  /\ TryAcquire("b-scheduler", "peer_mutex", "bs_done")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

BschedFeeCs ==
  /\ pc["b-scheduler"] = "bs_fee_cs"
  /\ "fee_est" \in Subs
  /\ TryAcquire("b-scheduler", "cs_main", "bs_fee_est")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

BschedFeeEst ==
  /\ pc["b-scheduler"] = "bs_fee_est"
  /\ TryAcquire("b-scheduler", "fee_est", "bs_done")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

BschedIndexCs ==
  /\ pc["b-scheduler"] = "bs_idx_cs"
  /\ "base_index" \in Subs
  /\ TryAcquire("b-scheduler", "cs_main", "bs_done")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

BschedWalletW ==
  /\ pc["b-scheduler"] = "bs_wal_w"
  /\ "wallet" \in Subs
  /\ TryAcquire("b-scheduler", "cs_wallet", "bs_wal_cs")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

BschedWalletCs ==
  /\ pc["b-scheduler"] = "bs_wal_cs"
  /\ TryAcquire("b-scheduler", "cs_main", "bs_wal_mp")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

BschedWalletMp ==
  /\ pc["b-scheduler"] = "bs_wal_mp"
  /\ TryAcquire("b-scheduler", "mempool_cs", "bs_done")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

BschedDone ==
  /\ pc["b-scheduler"] = "bs_done"
  /\ ReleaseAllHeld("b-scheduler", "idle")
  /\ UNCHANGED <<waitBarrier, viQueue, syncPrecondViol, barrierPrecondViol>>

NetAcquirePeer ==
  /\ pc["net"] = "idle"
  /\ TryAcquire("net", "peer_mutex", "net_peer_done")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

NetReleasePeer ==
  /\ pc["net"] = "net_peer_done"
  /\ ReleaseOne("net", "peer_mutex", "idle")
  /\ UNCHANGED <<waitBarrier, viQueue, syncPrecondViol, barrierPrecondViol>>

NetAcquireVNodes ==
  /\ pc["net"] = "idle"
  /\ TryAcquire("net", "cs_vNodes", "net_vn_done")
  /\ UNCHANGED <<waitBarrier, viQueue,
                 ownerOk, syncPrecondViol, barrierPrecondViol>>

NetReleaseVNodes ==
  /\ pc["net"] = "net_vn_done"
  /\ ReleaseOne("net", "cs_vNodes", "idle")
  /\ UNCHANGED <<waitBarrier, viQueue, syncPrecondViol, barrierPrecondViol>>

Next ==
  \/ MhStartBlock
  \/ MhAcceptCs
  \/ MhNewPowValid
  \/ MhNewPowDone
  \/ MhAcceptFailBlockChecked
  \/ MhAcceptSkipPow
  \/ MhAbcEnter
  \/ MhAbcLimitWait
  \/ MhAbcLimitDone
  \/ MhAbcCs
  \/ MhAbcMp
  \/ MhAbcConnect
  \/ MhAbcActiveTip
  \/ MhAbcDone
  \/ MhStartTx
  \/ MhTxDownloadAcquire
  \/ MhTxDownloadMp
  \/ MhTxDownloadDone
  \/ MhTxAtmpCs
  \/ MhTxAtmpMp
  \/ MhTxAtmpEnq
  \/ ValStartInvalidate
  \/ ValInvLimitWait
  \/ ValInvLimitDone
  \/ ValInvCs
  \/ ValInvMp
  \/ ValInvDisconnect
  \/ ValInvActiveTip
  \/ ValInvDone
  \/ RpcStartWalletSync
  \/ RpcWalletSyncRelease
  \/ RpcWalletSyncWait
  \/ RpcWalletSyncDone
  \/ RpcStartIndexOrFeeSync
  \/ RpcCsSyncRelease
  \/ RpcCsSyncWait
  \/ RpcCsSyncDone
  \/ RpcStartReadWallet
  \/ RpcReadCs
  \/ RpcReadMp
  \/ RpcReadDone
  \/ RpcStartFeeRead
  \/ RpcFeeDone
  \/ BschedDispatch
  \/ BschedTxDl
  \/ BschedBadChainstate
  \/ BschedPeer
  \/ BschedFeeCs
  \/ BschedFeeEst
  \/ BschedIndexCs
  \/ BschedWalletW
  \/ BschedWalletCs
  \/ BschedWalletMp
  \/ BschedDone
  \/ NetAcquirePeer
  \/ NetReleasePeer
  \/ NetAcquireVNodes
  \/ NetReleaseVNodes

Spec == Init /\ [][Next]_vars

BschedStep ==
  \/ BschedDispatch
  \/ BschedTxDl
  \/ BschedBadChainstate
  \/ BschedPeer
  \/ BschedFeeCs
  \/ BschedFeeEst
  \/ BschedIndexCs
  \/ BschedWalletW
  \/ BschedWalletCs
  \/ BschedWalletMp
  \/ BschedDone

MhProgressStep ==
  \/ MhAcceptCs
  \/ MhNewPowValid
  \/ MhNewPowDone
  \/ MhAcceptFailBlockChecked
  \/ MhAcceptSkipPow
  \/ MhAbcEnter
  \/ MhAbcLimitWait
  \/ MhAbcLimitDone
  \/ MhAbcCs
  \/ MhAbcMp
  \/ MhAbcConnect
  \/ MhAbcActiveTip
  \/ MhAbcDone
  \/ MhTxDownloadAcquire
  \/ MhTxDownloadMp
  \/ MhTxDownloadDone
  \/ MhTxAtmpCs
  \/ MhTxAtmpMp
  \/ MhTxAtmpEnq

ValProgressStep ==
  \/ ValInvLimitWait
  \/ ValInvLimitDone
  \/ ValInvCs
  \/ ValInvMp
  \/ ValInvDisconnect
  \/ ValInvActiveTip
  \/ ValInvDone

RpcProgressStep ==
  \/ RpcWalletSyncRelease
  \/ RpcWalletSyncWait
  \/ RpcWalletSyncDone
  \/ RpcCsSyncRelease
  \/ RpcCsSyncWait
  \/ RpcCsSyncDone
  \/ RpcReadCs
  \/ RpcReadMp
  \/ RpcReadDone
  \/ RpcFeeDone

NetReleaseStep ==
  \/ NetReleasePeer
  \/ NetReleaseVNodes

LiveSpec ==
  /\ Spec
  /\ SF_vars(BschedStep)
  /\ SF_vars(MhProgressStep)
  /\ SF_vars(ValProgressStep)
  /\ SF_vars(RpcProgressStep)
  /\ WF_vars(NetReleaseStep)

TypeOK ==
  /\ held \in [Locks -> Threads \cup {"none"}]
  /\ waitLock \in [Threads -> Locks \cup {"none"}]
  /\ waitBarrier \in [Threads -> BOOLEAN]
  /\ pc \in [Threads -> Pcs]
  /\ VS!AbsTypeOK
  /\ VS!AbsQueueBound(MaxQueue)
  /\ orderViol \in BOOLEAN
  /\ ownerOk \in BOOLEAN
  /\ syncPrecondViol \in BOOLEAN
  /\ barrierPrecondViol \in BOOLEAN

LockOrderOK == ~orderViol

LockOwnershipOK == ownerOk

SyncPrecondOK == ~syncPrecondViol

BarrierPrecondOK == ~barrierPrecondViol

SerialExecOK ==
  /\ VS!AbsTypeOK
  /\ ~VS!VsOverLimit(viQueue, MaxQueue)
  /\ (~ViAsyncActive => \A l \in Locks : held[l] # "b-scheduler")

NoDeadlockInv == ~HasDeadlockCycle

NoBarrierDeadlock ==
  /\ ~HasDeadlockCycle
  /\ \A t \in Threads :
       waitBarrier[t] =>
         \A l \in Locks : held[l] = t => l \notin BschedLocks

WNoLimitQueueWait == ~(waitBarrier["msghand"] \/ waitBarrier["val"])

BschedAlwaysFinishes ==
  (pc["b-scheduler"] # "idle") ~> (pc["b-scheduler"] = "idle")

MsghandProgress ==
  (pc["msghand"] # "idle") ~> (pc["msghand"] = "idle")

NetAlwaysReleases ==
  (pc["net"] # "idle") ~> (pc["net"] = "idle")

====
