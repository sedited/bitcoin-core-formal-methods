---- MODULE FlowThrottle ----
EXTENDS Integers, TLC

CONSTANTS Mut

VARIABLES
    now, hSend, hPauseSend, hStallStart, hLastSend, hLastRecv, hDisc,
    hRecvQ, hPauseRecv,
    uploadHit, histNormalDisc, histNormalServed, histDownloadServed,
    histNormalUnderTarget, histDownloadAfterTarget

vars == <<
    now, hSend, hPauseSend, hStallStart, hLastSend, hLastRecv, hDisc,
    hRecvQ, hPauseRecv,
    uploadHit, histNormalDisc, histNormalServed, histDownloadServed,
    histNormalUnderTarget, histDownloadAfterTarget
>>

Init ==
    /\ now = 0
    /\ hSend = 0
    /\ hPauseSend = FALSE
    /\ hStallStart = -1
    /\ hLastSend = 0
    /\ hLastRecv = 0
    /\ hDisc = FALSE
    /\ hRecvQ = 0
    /\ hPauseRecv = FALSE
    /\ uploadHit = FALSE
    /\ histNormalDisc = FALSE
    /\ histNormalServed = 0
    /\ histDownloadServed = 0
    /\ histNormalUnderTarget = FALSE
    /\ histDownloadAfterTarget = FALSE

MF == INSTANCE MsgFlow_If WITH
    Peers <- {"H"},
    RecvCap <- 1,
    SendCap <- 1,
    TimeoutCap <- 1,
    absRecvBytes <- [p \in {"H"} |-> hRecvQ],
    absSendBytes <- [p \in {"H"} |-> hSend],
    absPauseRecv <- [p \in {"H"} |-> hPauseRecv],
    absPauseSend <- [p \in {"H"} |-> hPauseSend],
    absPauseAge <- [p \in {"H"} |-> IF hPauseSend /\ hStallStart >= 0 THEN now - hStallStart ELSE 0],
    absDisc <- [p \in {"H"} |-> hDisc]

PushSmallSend ==
    /\ ~hDisc /\ hSend = 0
    /\ hSend' = 1
    /\ hPauseSend' = (IF Mut = "small_send_pauses" THEN TRUE ELSE MF!SendPaused(1, 1))
    /\ hStallStart' = IF Mut = "small_send_pauses" THEN now ELSE -1
    /\ UNCHANGED <<now, hLastSend, hLastRecv, hDisc, hRecvQ, hPauseRecv, uploadHit, histNormalDisc, histNormalServed, histDownloadServed, histNormalUnderTarget, histDownloadAfterTarget>>

PushLargeSend ==
    /\ ~hDisc /\ hSend < 2
    /\ hSend' = 2
    /\ hPauseSend' = MF!SendPaused(2, 1)
    /\ hStallStart' = IF hPauseSend THEN hStallStart ELSE now
    /\ UNCHANGED <<now, hLastSend, hLastRecv, hDisc, hRecvQ, hPauseRecv, uploadHit, histNormalDisc, histNormalServed, histDownloadServed, histNormalUnderTarget, histDownloadAfterTarget>>

PartialFlushSend ==
    /\ ~hDisc /\ hSend = 2 /\ hLastSend < now
    /\ hLastSend' = now
    /\ UNCHANGED <<now, hSend, hPauseSend, hStallStart, hLastRecv, hDisc, hRecvQ, hPauseRecv, uploadHit, histNormalDisc, histNormalServed, histDownloadServed, histNormalUnderTarget, histDownloadAfterTarget>>

FlushSend ==
    /\ ~hDisc /\ hSend > 0
    /\ hSend' = 0
    /\ hPauseSend' = MF!SendPaused(0, 1)
    /\ hStallStart' = -1
    /\ hLastSend' = now
    /\ UNCHANGED <<now, hLastRecv, hDisc, hRecvQ, hPauseRecv, uploadHit, histNormalDisc, histNormalServed, histDownloadServed, histNormalUnderTarget, histDownloadAfterTarget>>

TickAndCheckInactivity ==
    /\ ~hDisc /\ now < 2
    /\ LET nxt == now + 1
           sendIdle == MF!PauseTimedOut(nxt - hLastSend, 1)
           recvIdle == MF!PauseTimedOut(nxt - hLastRecv, 1)
           pauseIdle == hPauseSend /\ hStallStart >= 0 /\ MF!PauseTimedOut(nxt - hStallStart, 1)
       IN /\ now' = nxt
          /\ hDisc' = (sendIdle \/ recvIdle \/ (IF Mut = "stall_never_disc" THEN FALSE ELSE pauseIdle))
    /\ UNCHANGED <<hSend, hPauseSend, hStallStart, hLastSend, hLastRecv, hRecvQ, hPauseRecv, uploadHit, histNormalDisc, histNormalServed, histDownloadServed, histNormalUnderTarget, histDownloadAfterTarget>>

RecvSmall ==
    /\ ~hDisc /\ hRecvQ = 0
    /\ hRecvQ' = 1
    /\ hPauseRecv' = MF!RecvPaused(1, 1)
    /\ hLastRecv' = now
    /\ UNCHANGED <<now, hSend, hPauseSend, hStallStart, hLastSend, hDisc, uploadHit, histNormalDisc, histNormalServed, histDownloadServed, histNormalUnderTarget, histDownloadAfterTarget>>

RecvFlood ==
    /\ ~hDisc /\ hRecvQ < 2
    /\ hRecvQ' = 2
    /\ hPauseRecv' = MF!RecvPaused(2, 1)
    /\ hLastRecv' = now
    /\ UNCHANGED <<now, hSend, hPauseSend, hStallStart, hLastSend, hDisc, uploadHit, histNormalDisc, histNormalServed, histDownloadServed, histNormalUnderTarget, histDownloadAfterTarget>>

PollRecv ==
    /\ Mut # "stall_poll"
    /\ ~hDisc /\ ~hPauseSend /\ hRecvQ > 0
    /\ hRecvQ' = hRecvQ - 1
    /\ hPauseRecv' = IF Mut = "empty_queue_stays_paused" THEN hPauseRecv ELSE MF!RecvPaused(hRecvQ - 1, 1)
    /\ UNCHANGED <<now, hSend, hPauseSend, hStallStart, hLastSend, hLastRecv, hDisc, uploadHit, histNormalDisc, histNormalServed, histDownloadServed, histNormalUnderTarget, histDownloadAfterTarget>>

EnableUploadTarget ==
    /\ ~uploadHit
    /\ uploadHit' = TRUE
    /\ UNCHANGED <<now, hSend, hPauseSend, hStallStart, hLastSend, hLastRecv, hDisc, hRecvQ, hPauseRecv, histNormalDisc, histNormalServed, histDownloadServed, histNormalUnderTarget, histDownloadAfterTarget>>

ReqHistNormal ==
    /\ ~histNormalDisc /\ histNormalServed = 0
    /\ IF ~uploadHit \/ Mut = "upload_ignores_target"
       THEN /\ histNormalServed' = 1
            /\ histNormalDisc' = FALSE
            /\ histNormalUnderTarget' = (histNormalUnderTarget \/ uploadHit)
       ELSE /\ histNormalServed' = 0
            /\ histNormalDisc' = TRUE
            /\ histNormalUnderTarget' = histNormalUnderTarget
    /\ UNCHANGED <<now, hSend, hPauseSend, hStallStart, hLastSend, hLastRecv, hDisc, hRecvQ, hPauseRecv, uploadHit, histDownloadServed, histDownloadAfterTarget>>

ReqHistDownload ==
    /\ histDownloadServed = 0
    /\ histDownloadServed' = 1
    /\ histDownloadAfterTarget' = (histDownloadAfterTarget \/ uploadHit)
    /\ UNCHANGED <<now, hSend, hPauseSend, hStallStart, hLastSend, hLastRecv, hDisc, hRecvQ, hPauseRecv, uploadHit, histNormalDisc, histNormalServed, histNormalUnderTarget>>

Next ==
    \/ PushSmallSend
    \/ PushLargeSend
    \/ PartialFlushSend
    \/ FlushSend
    \/ TickAndCheckInactivity
    \/ RecvSmall
    \/ RecvFlood
    \/ PollRecv
    \/ EnableUploadTarget
    \/ ReqHistNormal
    \/ ReqHistDownload

Spec == Init /\ [][Next]_vars

LiveSpec ==
    Spec
    /\ WF_vars(TickAndCheckInactivity)
    /\ WF_vars(PollRecv)

TypeOK ==
    /\ now \in 0..2
    /\ hSend \in 0..2
    /\ hPauseSend \in BOOLEAN
    /\ hStallStart \in -1..2
    /\ hLastSend \in 0..2
    /\ hLastRecv \in 0..2
    /\ hDisc \in BOOLEAN
    /\ hRecvQ \in 0..2
    /\ hPauseRecv \in BOOLEAN
    /\ uploadHit \in BOOLEAN
    /\ histNormalDisc \in BOOLEAN
    /\ histNormalServed \in 0..1
    /\ histDownloadServed \in 0..1
    /\ histNormalUnderTarget \in BOOLEAN
    /\ histDownloadAfterTarget \in BOOLEAN

BelowSendCapNeverPaused == (hSend < 2) => (~hPauseSend /\ hStallStart = -1 /\ ((now - hLastSend <= 1 /\ now - hLastRecv <= 1) => ~hDisc))

SmallSendNoStallTimer == (hSend < 2) => (hStallStart = -1)

StalledPeerDisconnectedAt20m == (hSend = 2 /\ hStallStart = 0 /\ now = 2) => hDisc

EmptyQueueNeverPaused == hRecvQ = 0 => ~hPauseRecv

UploadTargetBlocksUnpermittedHist == ~histNormalUnderTarget

WStalledDisconnects == ~hDisc

WRecvFloodPauses == ~(hRecvQ = 2 /\ hPauseRecv)

WUploadTargetAllowsDownload == ~(uploadHit /\ histDownloadAfterTarget /\ histNormalDisc)

RecvQueueDrains == ([](~hPauseRecv)) => ((hRecvQ > 0 /\ (~hPauseSend \/ hStallStart = 0)) ~> (hRecvQ = 0 \/ hDisc \/ (hPauseSend /\ hStallStart > 0)))

RecvUnpauses == (hPauseRecv /\ (~hPauseSend \/ hStallStart = 0)) ~> (~hPauseRecv \/ hDisc \/ (hPauseSend /\ hStallStart > 0))

StalledPeerResolves == (hPauseSend /\ hStallStart = 0) ~> (~hPauseSend \/ hDisc)

====
