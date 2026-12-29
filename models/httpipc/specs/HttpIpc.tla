---- MODULE HttpIpc ----
EXTENDS Naturals, FiniteSets

CONSTANTS
    EnableHttpClose,
    EnableWhitelist,
    EnableLifecycle,
    EnableLongpoll,
    Mut

VARIABLES
    closeHttpStatus,
    respConnClose,
    respDupConnKa,
    cliKeepAlive,
    cliDisconnected,
    wlMode,
    httpStatus,
    rpcReplyKind,
    lastRpcCall,
    ipcRetKind,
    ipcLastCall,
    warmup,
    rpcState,
    httpState,
    httpRpcReg,
    queuedReq,
    postIntSubmit,
    execAfterStop,
    tipHeight,
    lpShutdownFired,
    lpOutcome,
    lpInterruptedCount,
    lpTipReturned

vars == <<
    closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
    wlMode, httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
    warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
    tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned
>>

CloseStatuses == {0, 200, 500, 503}
WlModes == {"UNINIT", "NONE", "ALLOW_UPTIME", "REVOKED_FIRST", "REVOKED_SECOND", "DEFAULT_DENY"}
HttpStatuses == {0, 200, 204, 400, 403, 500}
RpcReplyKinds == {"NONE", "OK", "ERR_INVALID", "ERR_PARSE", "ERR_FORBIDDEN", "ERR_WARMUP", "ERR_SHUTDOWN", "BATCH_OK", "BATCH_MIXED", "BATCH_ERRS", "BATCH_REFUSED", "BATCH_DENIED", "NULL"}
RpcCallKinds == {"NONE", "SINGLE_UPTIME", "SINGLE_NOTIF", "BATCH_MISSING", "BATCH_NONOBJ", "BATCH_FORBID", "V1_UPTIME", "V2_UPTIME"}
IpcRetKinds == {"NONE", "OK", "NULL", "ERR_FORBIDDEN", "ERR_WARMUP", "ERR_SHUTDOWN"}
IpcCallKinds == {"NONE", "NOTIF", "FORBIDDEN", "UPTIME"}
WarmupStates == {"IN_WARMUP", "READY"}
SubsysStates == {"RUNNING", "INTERRUPTED", "STOPPED"}
QueuedReqStates == {"NONE", "QUEUED", "EXECUTED_OK", "REJECTED_WARMUP", "REJECTED_SHUTDOWN"}
PostIntStates == {"NONE", "REJECTED_503", "ACCEPTED"}
LpOutcomes == {"IDLE", "ONE_INT", "BOTH_INT", "ONE_INT_ONE_TIMEOUT", "ALL_TIP_CHANGED", "SHUTDOWN_ALL_INT"}

HasWhitelist(m) == m \in {"ALLOW_UPTIME", "REVOKED_FIRST", "REVOKED_SECOND"}

UptimeAllowed(m) ==
    IF m = "NONE" THEN TRUE
    ELSE IF m = "ALLOW_UPTIME" THEN TRUE
    ELSE IF m = "REVOKED_FIRST" THEN FALSE
    ELSE IF m = "REVOKED_SECOND" THEN (Mut # "fix_wl_intersection_order")
    ELSE FALSE

HelpAllowed(m) == (m = "NONE")

WaitSlots == {"w1", "w2"}

MpElState ==
    CASE rpcState = "RUNNING"     -> "run"
      [] rpcState = "INTERRUPTED" -> "exiting"
      [] OTHER                    -> "destroyed"

IpcHasErr ==
    (ipcLastCall = "FORBIDDEN" \/ (ipcLastCall = "UPTIME" /\ ~UptimeAllowed(wlMode))) /\ ipcRetKind # "ERR_FORBIDDEN"

HS == INSTANCE HTTPServer_If WITH
    Clients <- {"C"},
    MaxConn <- 1,
    QDepth <- 1,
    absConn <- [c \in {"C"} |-> IF cliDisconnected THEN "gone" ELSE "open"],
    absQLen <- IF queuedReq = "QUEUED" THEN 1 ELSE 0,
    absRunning <- (httpState = "RUNNING"),
    absInterrupted <- (httpState = "INTERRUPTED"),
    absStopAcc <- (httpState = "STOPPED")

MN == INSTANCE Mining_If WITH
    Slots <- WaitSlots,
    FeeThresh <- 1,
    absTip <- tipHeight + 1,
    absFees <- 0,
    absLive <- [s \in WaitSlots |-> EnableLongpoll /\ ~lpShutdownFired],
    absPrev <- [s \in WaitSlots |-> lpTipReturned + 1],
    absTfee <- [s \in WaitSlots |-> 0],
    absIntr <- [s \in WaitSlots |-> IF s = "w1" THEN lpInterruptedCount >= 1 ELSE lpInterruptedCount >= 2],
    absSubd <- [s \in WaitSlots |-> FALSE],
    absRunning <- ~lpShutdownFired

MPL == INSTANCE MpLoop_If WITH
    HasClientRef <- (EnableWhitelist \/ EnableLifecycle),
    absEl <- MpElState,
    absConn <- IF rpcState = "STOPPED" /\ httpState = "STOPPED" THEN "gone" ELSE "up",
    absPAlive <- (rpcState = "RUNNING"),
    absQAlive <- httpRpcReg,
    absRAlive <- ((EnableWhitelist \/ EnableLifecycle) /\ ipcLastCall = "NONE"),
    absHasErr <- IpcHasErr

SliceQueueFull == Mut # "mut_slice_ignores_queue" /\ ~HS!QueueAccepts(IF queuedReq = "QUEUED" THEN 1 ELSE 0, httpState = "RUNNING", httpState = "INTERRUPTED")

CanExecRpc ==
    IF warmup = "IN_WARMUP" THEN "WARMUP"
    ELSE IF ~MPL!CanServeSync(MpElState) /\ Mut = "fix_check_rpc_running" THEN "SHUTDOWN"
    ELSE "OK"

Init ==
    /\ closeHttpStatus = 0
    /\ respConnClose = FALSE
    /\ respDupConnKa = FALSE
    /\ cliKeepAlive = FALSE
    /\ cliDisconnected = FALSE
    /\ wlMode = IF EnableWhitelist THEN "UNINIT" ELSE "NONE"
    /\ httpStatus = 0
    /\ rpcReplyKind = "NONE"
    /\ lastRpcCall = "NONE"
    /\ ipcRetKind = "NONE"
    /\ ipcLastCall = "NONE"
    /\ warmup = IF EnableLifecycle THEN "IN_WARMUP" ELSE "READY"
    /\ rpcState = "RUNNING"
    /\ httpState = "RUNNING"
    /\ httpRpcReg = ~EnableWhitelist
    /\ queuedReq = "NONE"
    /\ postIntSubmit = "NONE"
    /\ execAfterStop = FALSE
    /\ tipHeight = 0
    /\ lpShutdownFired = FALSE
    /\ lpOutcome = "IDLE"
    /\ lpInterruptedCount = 0
    /\ lpTipReturned = 0

HttpNormalV11 ==
    /\ EnableHttpClose
    /\ closeHttpStatus = 0
    /\ httpState = "RUNNING"
    /\ closeHttpStatus' = IF SliceQueueFull THEN 503 ELSE 200
    /\ respConnClose' = FALSE
    /\ respDupConnKa' = FALSE
    /\ cliKeepAlive' = TRUE
    /\ cliDisconnected' = FALSE
    /\ UNCHANGED <<wlMode, httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

HttpReqCloseV11 ==
    /\ EnableHttpClose
    /\ closeHttpStatus = 0
    /\ httpState = "RUNNING"
    /\ closeHttpStatus' = IF SliceQueueFull THEN 503 ELSE 200
    /\ respConnClose' = TRUE
    /\ respDupConnKa' = FALSE
    /\ cliKeepAlive' = IF Mut = "mut_req_close_kept_alive" THEN TRUE ELSE HS!KeepAliveAfterReply(TRUE, FALSE, FALSE)
    /\ cliDisconnected' = IF Mut = "mut_req_close_kept_alive" THEN FALSE ELSE ~HS!KeepAliveAfterReply(TRUE, FALSE, FALSE)
    /\ UNCHANGED <<wlMode, httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

HttpBoomV11 ==
    /\ EnableHttpClose
    /\ closeHttpStatus = 0
    /\ httpState = "RUNNING"
    /\ closeHttpStatus' = IF SliceQueueFull THEN 503 ELSE 500
    /\ respConnClose' = ~SliceQueueFull
    /\ respDupConnKa' = FALSE
    /\ cliKeepAlive' = HS!KeepAliveAfterReply(FALSE, ~SliceQueueFull, Mut = "fix_resp_close_ka")
    /\ cliDisconnected' = ~HS!KeepAliveAfterReply(FALSE, ~SliceQueueFull, Mut = "fix_resp_close_ka")
    /\ UNCHANGED <<wlMode, httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

HttpBoomV10Ka ==
    /\ EnableHttpClose
    /\ closeHttpStatus = 0
    /\ httpState = "RUNNING"
    /\ closeHttpStatus' = IF SliceQueueFull THEN 503 ELSE 500
    /\ respConnClose' = ~SliceQueueFull
    /\ respDupConnKa' = ~SliceQueueFull /\ HS!KeepAliveAfterReply(FALSE, TRUE, Mut = "fix_resp_close_ka")
    /\ cliKeepAlive' = HS!KeepAliveAfterReply(FALSE, ~SliceQueueFull, Mut = "fix_resp_close_ka")
    /\ cliDisconnected' = ~HS!KeepAliveAfterReply(FALSE, ~SliceQueueFull, Mut = "fix_resp_close_ka")
    /\ UNCHANGED <<wlMode, httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

InitWlNone ==
    /\ EnableWhitelist
    /\ wlMode = "UNINIT"
    /\ wlMode' = "NONE"
    /\ httpRpcReg' = TRUE
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

InitWlAllow ==
    /\ EnableWhitelist
    /\ wlMode = "UNINIT"
    /\ wlMode' = "ALLOW_UPTIME"
    /\ httpRpcReg' = TRUE
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

InitWlRevokedFirst ==
    /\ EnableWhitelist
    /\ wlMode = "UNINIT"
    /\ wlMode' = "REVOKED_FIRST"
    /\ httpRpcReg' = TRUE
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

InitWlRevokedSecond ==
    /\ EnableWhitelist
    /\ wlMode = "UNINIT"
    /\ wlMode' = "REVOKED_SECOND"
    /\ httpRpcReg' = TRUE
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

InitWlDefaultDeny ==
    /\ EnableWhitelist
    /\ wlMode = "UNINIT"
    /\ wlMode' = "DEFAULT_DENY"
    /\ httpRpcReg' = TRUE
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

HttpCallSingleUptime ==
    /\ EnableWhitelist
    /\ wlMode # "UNINIT"
    /\ httpState = "RUNNING"
    /\ httpRpcReg
    /\ queuedReq = "NONE"
    /\ lastRpcCall = "NONE"
    /\ ipcLastCall = "NONE"
    /\ lastRpcCall' = "SINGLE_UPTIME"
    /\ IF ~UptimeAllowed(wlMode)
       THEN IF Mut = "mut_wl_v2_returns_403"
            THEN /\ httpStatus' = 403
                 /\ rpcReplyKind' = "NULL"
            ELSE /\ httpStatus' = 200
                 /\ rpcReplyKind' = "ERR_FORBIDDEN"
       ELSE /\ httpStatus' = 200
            /\ rpcReplyKind' = IF CanExecRpc = "WARMUP" THEN "ERR_WARMUP"
                               ELSE IF CanExecRpc = "SHUTDOWN" THEN "ERR_SHUTDOWN"
                               ELSE "OK"
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

HttpCallSingleNotif ==
    /\ EnableWhitelist
    /\ wlMode # "UNINIT"
    /\ httpState = "RUNNING"
    /\ httpRpcReg
    /\ queuedReq = "NONE"
    /\ lastRpcCall = "NONE"
    /\ ipcLastCall = "NONE"
    /\ lastRpcCall' = "SINGLE_NOTIF"
    /\ IF ~UptimeAllowed(wlMode) /\ Mut = "mut_wl_v2_returns_403"
       THEN /\ httpStatus' = 403
            /\ rpcReplyKind' = "NULL"
       ELSE /\ httpStatus' = 204
            /\ rpcReplyKind' = "NULL"
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

HttpCallBatchMissingMethod ==
    /\ EnableWhitelist
    /\ wlMode # "UNINIT"
    /\ httpState = "RUNNING"
    /\ httpRpcReg
    /\ queuedReq = "NONE"
    /\ lastRpcCall = "NONE"
    /\ ipcLastCall = "NONE"
    /\ lastRpcCall' = "BATCH_MISSING"
    /\ IF HasWhitelist(wlMode) /\ Mut = "mut_wl_batch_missing_500"
       THEN /\ httpStatus' = 500
            /\ rpcReplyKind' = "ERR_PARSE"
       ELSE IF ~UptimeAllowed(wlMode)
       THEN /\ httpStatus' = 200
            /\ rpcReplyKind' = "BATCH_DENIED"
       ELSE /\ httpStatus' = 200
            /\ rpcReplyKind' = IF CanExecRpc = "OK" THEN "BATCH_MIXED" ELSE "BATCH_ERRS"
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

HttpCallBatchNonObj ==
    /\ EnableWhitelist
    /\ wlMode # "UNINIT"
    /\ httpState = "RUNNING"
    /\ httpRpcReg
    /\ queuedReq = "NONE"
    /\ lastRpcCall = "NONE"
    /\ ipcLastCall = "NONE"
    /\ lastRpcCall' = "BATCH_NONOBJ"
    /\ IF HasWhitelist(wlMode) /\ Mut = "mut_wl_batch_non_obj_400"
       THEN /\ httpStatus' = 400
            /\ rpcReplyKind' = "ERR_INVALID"
       ELSE IF ~UptimeAllowed(wlMode)
       THEN /\ httpStatus' = 200
            /\ rpcReplyKind' = "BATCH_DENIED"
       ELSE /\ httpStatus' = 200
            /\ rpcReplyKind' = IF CanExecRpc = "OK" THEN "BATCH_MIXED" ELSE "BATCH_ERRS"
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

HttpCallBatchForbidden ==
    /\ EnableWhitelist
    /\ wlMode # "UNINIT"
    /\ httpState = "RUNNING"
    /\ httpRpcReg
    /\ queuedReq = "NONE"
    /\ lastRpcCall = "NONE"
    /\ ipcLastCall = "NONE"
    /\ lastRpcCall' = "BATCH_FORBID"
    /\ IF ~HelpAllowed(wlMode)
       THEN IF UptimeAllowed(wlMode)
            THEN IF Mut = "mut_wl_batch_partial_exec"
                 THEN /\ httpStatus' = 200
                      /\ rpcReplyKind' = IF CanExecRpc = "OK" THEN "BATCH_MIXED" ELSE "BATCH_ERRS"
                 ELSE /\ httpStatus' = 200
                      /\ rpcReplyKind' = "BATCH_REFUSED"
            ELSE /\ httpStatus' = 200
                 /\ rpcReplyKind' = "BATCH_DENIED"
       ELSE /\ httpStatus' = 200
            /\ rpcReplyKind' = IF CanExecRpc = "OK" THEN "BATCH_OK" ELSE "BATCH_ERRS"
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

IpcCallNotif ==
    /\ EnableWhitelist
    /\ wlMode # "UNINIT"
    /\ lastRpcCall = "NONE"
    /\ ipcLastCall = "NONE"
    /\ ipcLastCall' = "NOTIF"
    /\ ipcRetKind' = "NULL"
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, httpStatus, rpcReplyKind, lastRpcCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

IpcCallForbidden ==
    /\ EnableWhitelist
    /\ wlMode \in {"ALLOW_UPTIME", "REVOKED_FIRST", "DEFAULT_DENY"}
    /\ lastRpcCall = "NONE"
    /\ ipcLastCall = "NONE"
    /\ ipcLastCall' = "FORBIDDEN"
    /\ ipcRetKind' = IF Mut = "mut_ipc_drops_forbidden" THEN "NULL" ELSE "ERR_FORBIDDEN"
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, httpStatus, rpcReplyKind, lastRpcCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

FinishWarmup ==
    /\ EnableLifecycle
    /\ warmup = "IN_WARMUP"
    /\ httpState = "RUNNING"
    /\ (~EnableWhitelist \/ wlMode # "UNINIT")
    /\ lastRpcCall = "NONE"
    /\ ipcLastCall = "NONE"
    /\ warmup' = "READY"
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

CallV1Now ==
    /\ EnableLifecycle
    /\ httpState = "RUNNING"
    /\ httpRpcReg
    /\ queuedReq = "NONE"
    /\ lastRpcCall = "NONE"
    /\ ipcLastCall = "NONE"
    /\ lastRpcCall' = "V1_UPTIME"
    /\ IF ~UptimeAllowed(wlMode)
       THEN /\ httpStatus' = 403
            /\ rpcReplyKind' = IF Mut = "mut_wl_v1_drops_body" THEN "NULL" ELSE "ERR_FORBIDDEN"
       ELSE IF warmup = "IN_WARMUP"
       THEN IF Mut = "mut_warmup_allows_v1"
            THEN /\ httpStatus' = 200
                 /\ rpcReplyKind' = "OK"
            ELSE /\ httpStatus' = 500
                 /\ rpcReplyKind' = "ERR_WARMUP"
       ELSE /\ httpStatus' = 200
            /\ rpcReplyKind' = "OK"
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

CallV2Now ==
    /\ EnableLifecycle
    /\ httpState = "RUNNING"
    /\ httpRpcReg
    /\ queuedReq = "NONE"
    /\ lastRpcCall = "NONE"
    /\ ipcLastCall = "NONE"
    /\ lastRpcCall' = "V2_UPTIME"
    /\ IF ~UptimeAllowed(wlMode)
       THEN IF Mut = "mut_wl_v2_returns_403"
            THEN /\ httpStatus' = 403
                 /\ rpcReplyKind' = "NULL"
            ELSE /\ httpStatus' = 200
                 /\ rpcReplyKind' = "ERR_FORBIDDEN"
       ELSE IF warmup = "IN_WARMUP"
       THEN /\ httpStatus' = 200
            /\ rpcReplyKind' = "ERR_WARMUP"
       ELSE /\ httpStatus' = 200
            /\ rpcReplyKind' = "OK"
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

EnqueueHttpRpc ==
    /\ EnableLifecycle
    /\ HS!QueueAccepts(IF queuedReq = "QUEUED" THEN 1 ELSE 0, httpState = "RUNNING", httpState = "INTERRUPTED")
    /\ httpRpcReg
    /\ queuedReq = "NONE"
    /\ lastRpcCall = "NONE"
    /\ ipcLastCall = "NONE"
    /\ UptimeAllowed(wlMode)
    /\ queuedReq' = "QUEUED"
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

RunInterruptSeq ==
    /\ EnableLifecycle
    /\ rpcState = "RUNNING"
    /\ httpState = "RUNNING"
    /\ (~EnableWhitelist \/ wlMode # "UNINIT")
    /\ rpcState' = "INTERRUPTED"
    /\ httpState' = "INTERRUPTED"
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

SubmitAfterInterrupt ==
    /\ EnableLifecycle
    /\ httpState = "INTERRUPTED"
    /\ postIntSubmit = "NONE"
    /\ postIntSubmit' = IF Mut = "mut_post_int_accepts" \/ HS!PostInterruptAccepts(httpState = "RUNNING", httpState = "INTERRUPTED") THEN "ACCEPTED" ELSE "REJECTED_503"
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

RunShutdownStopRpc ==
    /\ EnableLifecycle
    /\ rpcState = "INTERRUPTED"
    /\ ~(Mut = "mut_stop_rpc_waits_for_queue" /\ queuedReq = "QUEUED")
    /\ rpcState' = "STOPPED"
    /\ httpRpcReg' = FALSE
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, httpState, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

RunShutdownStopHttp ==
    /\ EnableLifecycle
    /\ rpcState = "STOPPED"
    /\ httpState = "INTERRUPTED"
    /\ httpState' = "STOPPED"
    /\ IF queuedReq = "QUEUED" /\ Mut # "mut_http_stop_skips_drain"
       THEN IF warmup = "IN_WARMUP"
            THEN /\ queuedReq' = "REJECTED_WARMUP"
                 /\ execAfterStop' = execAfterStop
            ELSE IF Mut = "fix_check_rpc_running"
            THEN /\ queuedReq' = "REJECTED_SHUTDOWN"
                 /\ execAfterStop' = execAfterStop
            ELSE /\ queuedReq' = "EXECUTED_OK"
                 /\ execAfterStop' = TRUE
       ELSE /\ queuedReq' = queuedReq
            /\ execAfterStop' = execAfterStop
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpRpcReg, postIntSubmit,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

IpcCallNow ==
    /\ EnableLifecycle
    /\ (~EnableWhitelist \/ wlMode # "UNINIT")
    /\ lastRpcCall = "NONE"
    /\ ipcLastCall = "NONE"
    /\ queuedReq \in {"NONE", "EXECUTED_OK", "REJECTED_WARMUP", "REJECTED_SHUTDOWN"}
    /\ ipcLastCall' = "UPTIME"
    /\ IF ~UptimeAllowed(wlMode)
       THEN /\ ipcRetKind' = IF Mut = "mut_ipc_drops_forbidden" THEN "NULL" ELSE "ERR_FORBIDDEN"
            /\ execAfterStop' = execAfterStop
       ELSE IF warmup = "IN_WARMUP"
       THEN /\ ipcRetKind' = "ERR_WARMUP"
            /\ execAfterStop' = execAfterStop
       ELSE IF rpcState # "RUNNING" /\ Mut = "fix_check_rpc_running"
       THEN /\ ipcRetKind' = "ERR_SHUTDOWN"
            /\ execAfterStop' = execAfterStop
       ELSE /\ ipcRetKind' = "OK"
            /\ execAfterStop' = (execAfterStop \/ rpcState # "RUNNING")
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, httpStatus, rpcReplyKind, lastRpcCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit,
                   tipHeight, lpShutdownFired, lpOutcome, lpInterruptedCount, lpTipReturned>>

LpOneWaiterInterrupt ==
    /\ EnableLongpoll
    /\ ~MN!WaitNextNullOnIntr(lpShutdownFired)
    /\ lpOutcome \in {"IDLE", "ALL_TIP_CHANGED"}
    /\ lpOutcome' = "ONE_INT"
    /\ lpInterruptedCount' = 1
    /\ lpTipReturned' = tipHeight
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired>>

LpTwoWaitersInterrupt ==
    /\ EnableLongpoll
    /\ ~MN!WaitNextNullOnIntr(lpShutdownFired)
    /\ lpOutcome \in {"IDLE", "ALL_TIP_CHANGED"}
    /\ IF Mut = "fix_broadcast_interrupt"
       THEN /\ lpOutcome' = "BOTH_INT"
            /\ lpInterruptedCount' = 2
       ELSE /\ lpOutcome' = "ONE_INT_ONE_TIMEOUT"
            /\ lpInterruptedCount' = 1
    /\ lpTipReturned' = tipHeight
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight, lpShutdownFired>>

LpTwoWaitersBlockTip ==
    /\ EnableLongpoll
    /\ MN!WaitNextWakes(2, tipHeight + 1, 0, 0, lpShutdownFired)
    /\ lpOutcome = "IDLE"
    /\ tipHeight' = 1
    /\ lpOutcome' = "ALL_TIP_CHANGED"
    /\ lpInterruptedCount' = 0
    /\ lpTipReturned' = 1
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   lpShutdownFired>>

LpTwoWaitersShutdown ==
    /\ EnableLongpoll
    /\ ~MN!WaitNextNullOnIntr(lpShutdownFired)
    /\ lpOutcome \in {"IDLE", "ALL_TIP_CHANGED"}
    /\ lpShutdownFired' = TRUE
    /\ IF Mut = "mut_shutdown_misses_waiter"
       THEN /\ lpOutcome' = "ONE_INT_ONE_TIMEOUT"
            /\ lpInterruptedCount' = 1
       ELSE /\ lpOutcome' = "SHUTDOWN_ALL_INT"
            /\ lpInterruptedCount' = 2
    /\ lpTipReturned' = tipHeight
    /\ UNCHANGED <<closeHttpStatus, respConnClose, respDupConnKa, cliKeepAlive, cliDisconnected,
                   wlMode, httpStatus, rpcReplyKind, lastRpcCall, ipcRetKind, ipcLastCall,
                   warmup, rpcState, httpState, httpRpcReg, queuedReq, postIntSubmit, execAfterStop,
                   tipHeight>>

Next ==
    \/ HttpNormalV11
    \/ HttpReqCloseV11
    \/ HttpBoomV11
    \/ HttpBoomV10Ka
    \/ InitWlNone
    \/ InitWlAllow
    \/ InitWlRevokedFirst
    \/ InitWlRevokedSecond
    \/ InitWlDefaultDeny
    \/ HttpCallSingleUptime
    \/ HttpCallSingleNotif
    \/ HttpCallBatchMissingMethod
    \/ HttpCallBatchNonObj
    \/ HttpCallBatchForbidden
    \/ IpcCallNotif
    \/ IpcCallForbidden
    \/ FinishWarmup
    \/ CallV1Now
    \/ CallV2Now
    \/ EnqueueHttpRpc
    \/ RunInterruptSeq
    \/ SubmitAfterInterrupt
    \/ RunShutdownStopRpc
    \/ RunShutdownStopHttp
    \/ IpcCallNow
    \/ LpOneWaiterInterrupt
    \/ LpTwoWaitersInterrupt
    \/ LpTwoWaitersBlockTip
    \/ LpTwoWaitersShutdown

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(RunShutdownStopRpc)
    /\ WF_vars(RunShutdownStopHttp)

TypeOK ==
    /\ closeHttpStatus \in CloseStatuses
    /\ respConnClose \in BOOLEAN
    /\ respDupConnKa \in BOOLEAN
    /\ cliKeepAlive \in BOOLEAN
    /\ cliDisconnected \in BOOLEAN
    /\ wlMode \in WlModes
    /\ httpStatus \in HttpStatuses
    /\ rpcReplyKind \in RpcReplyKinds
    /\ lastRpcCall \in RpcCallKinds
    /\ ipcRetKind \in IpcRetKinds
    /\ ipcLastCall \in IpcCallKinds
    /\ warmup \in WarmupStates
    /\ rpcState \in SubsysStates
    /\ httpState \in SubsysStates
    /\ httpRpcReg \in BOOLEAN
    /\ queuedReq \in QueuedReqStates
    /\ postIntSubmit \in PostIntStates
    /\ execAfterStop \in BOOLEAN
    /\ tipHeight \in {0, 1}
    /\ lpShutdownFired \in BOOLEAN
    /\ lpOutcome \in LpOutcomes
    /\ lpInterruptedCount \in {0, 1, 2}
    /\ lpTipReturned \in {0, 1}

ComponentInvs ==
    /\ HS!AbsTypeOK
    /\ HS!AbsConnLimit
    /\ MN!AbsTypeOK
    /\ MPL!AbsTypeOK
    /\ MPL!AbsNoError
    /\ (rpcState = "STOPPED" => (~httpRpcReg /\ MPL!IsLoopDead(MpElState)))

ReqCloseDisconnects ==
    (closeHttpStatus = 200 /\ respConnClose) => (~cliKeepAlive /\ cliDisconnected)

BatchForbiddenRejectsAll ==
    /\ (lastRpcCall = "BATCH_FORBID" /\ ~HelpAllowed(wlMode) /\ UptimeAllowed(wlMode)) =>
        (httpStatus = 200 /\ rpcReplyKind = "BATCH_REFUSED")
    /\ (lastRpcCall = "BATCH_FORBID" /\ ~HelpAllowed(wlMode) /\ ~UptimeAllowed(wlMode)) =>
        (httpStatus = 200 /\ rpcReplyKind = "BATCH_DENIED")

NotifReturnsNoContent ==
    (lastRpcCall = "SINGLE_NOTIF") => (httpStatus = 204 /\ rpcReplyKind = "NULL")

SingleV2ForbiddenReturnsJsonError ==
    (lastRpcCall \in {"SINGLE_UPTIME", "V2_UPTIME"} /\ ~UptimeAllowed(wlMode)) =>
        (httpStatus = 200 /\ rpcReplyKind = "ERR_FORBIDDEN")

SingleV1ForbiddenReturns403Error ==
    (lastRpcCall = "V1_UPTIME" /\ ~UptimeAllowed(wlMode)) =>
        (httpStatus = 403 /\ rpcReplyKind = "ERR_FORBIDDEN")

WarmupBlocksV1With500 ==
    (lastRpcCall = "V1_UPTIME" /\ warmup = "IN_WARMUP" /\ UptimeAllowed(wlMode)) =>
        (httpStatus = 500 /\ rpcReplyKind = "ERR_WARMUP")

WarmupBlocksV2With200 ==
    (lastRpcCall = "V2_UPTIME" /\ warmup = "IN_WARMUP" /\ UptimeAllowed(wlMode)) =>
        (httpStatus = 200 /\ rpcReplyKind = "ERR_WARMUP")

PostInterruptRejectsNew ==
    postIntSubmit # "ACCEPTED"

ShutdownWakesAllWaiters ==
    lpShutdownFired => (lpInterruptedCount = 2 /\ lpOutcome = "SHUTDOWN_ALL_INT")

NoCloseHeaderKeptAlive ==
    respConnClose => (~cliKeepAlive /\ cliDisconnected /\ ~respDupConnKa)

WhitelistBatchMalformedNot500 ==
    (lastRpcCall = "BATCH_MISSING") => (httpStatus = 200 /\ rpcReplyKind \in {"BATCH_MIXED", "BATCH_ERRS", "BATCH_DENIED"})

WhitelistBatchNonObjKeepsBatch ==
    (lastRpcCall = "BATCH_NONOBJ") => (httpStatus = 200 /\ rpcReplyKind \in {"BATCH_MIXED", "BATCH_ERRS", "BATCH_DENIED"})

WhitelistRevokeOrderIndependent ==
    (wlMode = "REVOKED_SECOND" /\ lastRpcCall = "SINGLE_UPTIME") => (rpcReplyKind = "ERR_FORBIDDEN")

IpcForbiddenNotSilentNull ==
    (ipcLastCall = "FORBIDDEN" \/ (ipcLastCall = "UPTIME" /\ ~UptimeAllowed(wlMode))) =>
        (ipcRetKind = "ERR_FORBIDDEN")

NoRpcExecAfterInterrupt ==
    ~execAfterStop

InterruptWakesAllConcurrentWaiters ==
    lpOutcome # "ONE_INT_ONE_TIMEOUT"

WReachedCloseKeptAlive == ~(respConnClose /\ cliKeepAlive /\ ~cliDisconnected)
WReachedDupConnKa == ~respDupConnKa
WReachedBatchRefused == ~(lastRpcCall = "BATCH_FORBID" /\ httpStatus = 200 /\ rpcReplyKind = "BATCH_REFUSED")
WReachedBatchDenied == ~(lastRpcCall = "BATCH_MISSING" /\ httpStatus = 200 /\ rpcReplyKind = "BATCH_DENIED")
WReachedRevokeBypass == ~(wlMode = "REVOKED_SECOND" /\ lastRpcCall = "SINGLE_UPTIME" /\ rpcReplyKind = "OK")
WReachedIpcForbiddenErr == ~(ipcLastCall = "FORBIDDEN" /\ ipcRetKind = "ERR_FORBIDDEN")
WReachedV1Forbidden403 == ~(lastRpcCall = "V1_UPTIME" /\ httpStatus = 403 /\ rpcReplyKind = "ERR_FORBIDDEN")
WReachedDrainExecAfterStop == ~(queuedReq = "EXECUTED_OK" /\ rpcState = "STOPPED" /\ execAfterStop)
WReachedLostInterrupt == ~(lpOutcome = "ONE_INT_ONE_TIMEOUT" /\ lpInterruptedCount = 1)

InterruptEventuallyStopsSubsystems ==
    (rpcState = "INTERRUPTED" \/ httpState = "INTERRUPTED") ~>
        (rpcState = "STOPPED" /\ httpState = "STOPPED" /\ ~httpRpcReg)

QueuedReqEventuallyDrainsOnInterrupt ==
    (queuedReq = "QUEUED" /\ httpState = "INTERRUPTED") ~>
        (queuedReq \in {"EXECUTED_OK", "REJECTED_WARMUP", "REJECTED_SHUTDOWN"})
====
