---------------------------- MODULE V1Transport ----------------------------
EXTENDS Integers

CONSTANTS EnableBadHdr,
          EnableBadMsg,
          EnableMulti,
          EnableSend,
          MaxMsgs,
          MaxErrs,
          MaxTx,
          Mut

VARIABLES in_data,
          hdr_pos,
          data_pos,
          cur_kind,
          next_kind,
          rx_ok,
          last_consumed,
          last_reject,
          delivered,
          rejected,
          hdr_errs,
          tx_kind,
          tx_sending_hdr,
          tx_sent,
          tx_more_f,
          tx_wire_kind,
          tx_busy_rej,
          tx_ops,
          last_res

vars == <<in_data, hdr_pos, data_pos, cur_kind, next_kind,
          rx_ok, last_consumed, last_reject, delivered, rejected, hdr_errs,
          tx_kind, tx_sending_hdr, tx_sent, tx_more_f,
          tx_wire_kind, tx_busy_rej, tx_ops, last_res>>

HeaderSize == 24
PartHdr == 10
PartData == 3
MaxProtoLen == 4000000

ValidKinds == {"valid_empty", "valid_small", "valid_full12"}
BadHdrKinds == {"bad_magic", "oversize_proto", "oversize_max"}
BadMsgKinds == {"bad_cksum", "bad_cmd_lo", "bad_cmd_hi", "bad_cmd_nul"}
FrameKinds == ValidKinds \cup BadHdrKinds \cup BadMsgKinds \cup {"max_len_probe"}
ResultTags == {
    "none",
    "err_bad_magic",
    "err_oversize_proto",
    "err_oversize_max",
    "recv_hdr_multi",
    "recv_when_complete",
    "get_valid",
    "get_bad_cksum",
    "get_bad_cmd",
    "send_overwrite"
}

PayloadLen(k) ==
    CASE k = "valid_empty" -> 0
      [] k \in {"valid_small", "valid_full12", "bad_cksum"} -> 8
      [] k \in {"bad_cmd_lo", "bad_cmd_hi", "bad_cmd_nul"} -> 4
      [] k = "max_len_probe" -> MaxProtoLen
      [] OTHER -> 0

HdrErrTag(k) ==
    CASE k = "bad_magic" -> "err_bad_magic"
      [] k = "oversize_proto" -> "err_oversize_proto"
      [] k = "oversize_max" -> "err_oversize_max"
      [] OTHER -> "none"

GetMsgTag(k) ==
    CASE k \in ValidKinds -> "get_valid"
      [] k = "bad_cksum" -> "get_bad_cksum"
      [] OTHER -> "get_bad_cmd"

MsgLen == IF in_data THEN PayloadLen(cur_kind) ELSE 0

HdrRejected(k) ==
    \/ (k = "bad_magic" /\ Mut # "no_magic")
    \/ (k \in {"oversize_proto", "oversize_max"} /\ Mut # "no_size")

MsgRejected(k) ==
    \/ (k = "bad_cksum" /\ Mut # "no_cksum")
    \/ (k \in {"bad_cmd_lo", "bad_cmd_hi", "bad_cmd_nul"} /\ Mut # "no_cmd")

Complete == in_data /\ data_pos = MsgLen
TotalMsgs == delivered + rejected
SendBusy == tx_sending_hdr \/ (tx_kind # "none" /\ tx_sent < PayloadLen(tx_kind))

ExpectedMore(sending_hdr, k) ==
    IF Mut = "bad_more" THEN FALSE
    ELSE IF sending_hdr THEN (PayloadLen(k) > 0)
    ELSE FALSE

AllowedKinds ==
    (IF TotalMsgs < MaxMsgs THEN ValidKinds ELSE {})
    \cup (IF EnableBadHdr /\ hdr_errs < MaxErrs /\ TotalMsgs < MaxMsgs THEN BadHdrKinds ELSE {})
    \cup (IF EnableBadMsg /\ TotalMsgs < MaxMsgs THEN BadMsgKinds ELSE {})
    \cup (IF EnableBadHdr /\ TotalMsgs = 0 /\ hdr_errs = 0 THEN {"max_len_probe"} ELSE {})

PartialHdrKinds ==
    (IF TotalMsgs < MaxMsgs THEN {"valid_empty", "valid_small"} ELSE {})
    \cup (IF EnableBadHdr /\ hdr_errs < MaxErrs /\ TotalMsgs < MaxMsgs THEN {"bad_magic", "oversize_proto"} ELSE {})
    \cup (IF EnableBadMsg /\ TotalMsgs < MaxMsgs THEN {"bad_cksum"} ELSE {})

Init ==
    /\ in_data = FALSE
    /\ hdr_pos = 0
    /\ data_pos = 0
    /\ cur_kind = "none"
    /\ next_kind = "none"
    /\ rx_ok = TRUE
    /\ last_consumed = 0
    /\ last_reject = FALSE
    /\ delivered = 0
    /\ rejected = 0
    /\ hdr_errs = 0
    /\ tx_kind = "none"
    /\ tx_sending_hdr = FALSE
    /\ tx_sent = 0
    /\ tx_more_f = FALSE
    /\ tx_wire_kind = "none"
    /\ tx_busy_rej = FALSE
    /\ tx_ops = 0
    /\ last_res = "none"

RecvHdrPartial ==
    /\ ~EnableSend
    /\ ~in_data
    /\ hdr_pos = 0
    /\ cur_kind = "none"
    /\ next_kind = "none"
    /\ \E k \in PartialHdrKinds :
        /\ hdr_pos' = PartHdr
        /\ cur_kind' = k
        /\ rx_ok' = TRUE
        /\ last_consumed' = PartHdr
        /\ last_reject' = FALSE
        /\ last_res' = "none"
        /\ UNCHANGED <<in_data, data_pos, next_kind,
                       delivered, rejected, hdr_errs,
                       tx_kind, tx_sending_hdr, tx_sent, tx_more_f,
                       tx_wire_kind, tx_busy_rej, tx_ops>>

RecvHdrComplete ==
    /\ ~in_data
    /\ hdr_pos = PartHdr
    /\ cur_kind # "none"
    /\ IF HdrRejected(cur_kind) THEN
          /\ in_data' = FALSE
          /\ hdr_pos' = IF Mut = "no_reset" THEN PartHdr ELSE 0
          /\ data_pos' = 0
          /\ cur_kind' = IF Mut = "no_reset" THEN "valid_empty" ELSE "none"
          /\ next_kind' = "none"
          /\ rx_ok' = FALSE
          /\ last_consumed' = 0
          /\ hdr_errs' = hdr_errs + 1
          /\ last_res' = HdrErrTag(cur_kind)
       ELSE
          /\ in_data' = TRUE
          /\ hdr_pos' = HeaderSize
          /\ data_pos' = 0
          /\ rx_ok' = TRUE
          /\ last_consumed' =
                IF Mut = "over_consume" /\ PayloadLen(cur_kind) > 0
                THEN (HeaderSize - PartHdr) + 1
                ELSE HeaderSize - PartHdr
          /\ last_res' = "none"
          /\ UNCHANGED <<cur_kind, next_kind, hdr_errs>>
    /\ last_reject' = FALSE
    /\ UNCHANGED <<delivered, rejected,
                   tx_kind, tx_sending_hdr, tx_sent, tx_more_f,
                   tx_wire_kind, tx_busy_rej, tx_ops>>

RecvHdrFull ==
    /\ ~EnableSend
    /\ ~in_data
    /\ hdr_pos = 0
    /\ cur_kind = "none"
    /\ next_kind = "none"
    /\ \E k \in AllowedKinds :
        /\ IF HdrRejected(k) THEN
              /\ in_data' = FALSE
              /\ hdr_pos' = IF Mut = "no_reset" THEN PartHdr ELSE 0
              /\ data_pos' = 0
              /\ cur_kind' = IF Mut = "no_reset" THEN "valid_empty" ELSE "none"
              /\ next_kind' = "none"
              /\ rx_ok' = FALSE
              /\ last_consumed' = 0
              /\ hdr_errs' = hdr_errs + 1
              /\ last_res' = HdrErrTag(k)
           ELSE
              /\ in_data' = TRUE
              /\ hdr_pos' = HeaderSize
              /\ data_pos' = 0
              /\ cur_kind' = k
              /\ next_kind' = "none"
              /\ rx_ok' = TRUE
              /\ last_consumed' =
                    IF Mut = "over_consume" /\ PayloadLen(k) > 0
                    THEN HeaderSize + 1
                    ELSE HeaderSize
              /\ last_res' = "none"
              /\ UNCHANGED hdr_errs
        /\ last_reject' = FALSE
        /\ UNCHANGED <<delivered, rejected,
                       tx_kind, tx_sending_hdr, tx_sent, tx_more_f,
                       tx_wire_kind, tx_busy_rej, tx_ops>>

RecvHdrMulti ==
    /\ ~EnableSend
    /\ EnableMulti
    /\ ~in_data
    /\ hdr_pos = 0
    /\ cur_kind = "none"
    /\ next_kind = "none"
    /\ TotalMsgs + 1 < MaxMsgs
    /\ \E nk \in {"valid_empty", "valid_small"} :
        /\ in_data' = TRUE
        /\ hdr_pos' = HeaderSize
        /\ data_pos' = 0
        /\ cur_kind' = "valid_small"
        /\ next_kind' = nk
        /\ rx_ok' = TRUE
        /\ last_consumed' = IF Mut = "over_consume" THEN HeaderSize + 1 ELSE HeaderSize
        /\ last_reject' = FALSE
        /\ last_res' = "recv_hdr_multi"
        /\ UNCHANGED <<delivered, rejected, hdr_errs,
                       tx_kind, tx_sending_hdr, tx_sent, tx_more_f,
                       tx_wire_kind, tx_busy_rej, tx_ops>>

RecvDataPartial ==
    /\ in_data
    /\ data_pos = 0
    /\ MsgLen > 0
    /\ IF cur_kind = "max_len_probe" THEN
          /\ data_pos' = 4
          /\ last_consumed' = 4
       ELSE
          /\ MsgLen = 8
          /\ data_pos' = PartData
          /\ last_consumed' = PartData
    /\ rx_ok' = TRUE
    /\ last_reject' = FALSE
    /\ last_res' = "none"
    /\ UNCHANGED <<in_data, hdr_pos, cur_kind, next_kind,
                   delivered, rejected, hdr_errs,
                   tx_kind, tx_sending_hdr, tx_sent, tx_more_f,
                   tx_wire_kind, tx_busy_rej, tx_ops>>

RecvDataComplete ==
    /\ in_data
    /\ cur_kind # "max_len_probe"
    /\ data_pos < MsgLen
    /\ data_pos' = MsgLen
    /\ rx_ok' = TRUE
    /\ last_consumed' =
          IF Mut = "over_consume" /\ next_kind # "none"
          THEN (MsgLen - data_pos) + 1
          ELSE MsgLen - data_pos
    /\ last_reject' = FALSE
    /\ last_res' = "none"
    /\ UNCHANGED <<in_data, hdr_pos, cur_kind, next_kind,
                   delivered, rejected, hdr_errs,
                   tx_kind, tx_sending_hdr, tx_sent, tx_more_f,
                   tx_wire_kind, tx_busy_rej, tx_ops>>

RecvZeroChunk ==
    /\ EnableMulti
    /\ cur_kind # "max_len_probe"
    /\ (hdr_pos = PartHdr \/ (in_data /\ data_pos = PartData) \/ (Complete /\ MsgLen > 0))
    /\ rx_ok' = TRUE
    /\ last_consumed' = 0
    /\ last_reject' = FALSE
    /\ last_res' = "none"
    /\ UNCHANGED <<in_data, hdr_pos, data_pos, cur_kind, next_kind,
                   delivered, rejected, hdr_errs,
                   tx_kind, tx_sending_hdr, tx_sent, tx_more_f,
                   tx_wire_kind, tx_busy_rej, tx_ops>>

RecvWhenComplete ==
    /\ EnableMulti
    /\ Complete
    /\ MsgLen > 0
    /\ rx_ok' = TRUE
    /\ last_consumed' = IF Mut = "over_consume" THEN 1 ELSE 0
    /\ last_reject' = FALSE
    /\ last_res' = "recv_when_complete"
    /\ UNCHANGED <<in_data, hdr_pos, data_pos, cur_kind, next_kind,
                   delivered, rejected, hdr_errs,
                   tx_kind, tx_sending_hdr, tx_sent, tx_more_f,
                   tx_wire_kind, tx_busy_rej, tx_ops>>

GetMsg ==
    /\ Complete
    /\ LET rej == MsgRejected(cur_kind)
       IN /\ in_data' = FALSE
          /\ hdr_pos' = 0
          /\ data_pos' = 0
          /\ cur_kind' = "none"
          /\ last_consumed' = 0
          /\ last_reject' = rej
          /\ delivered' = IF rej THEN delivered ELSE delivered + 1
          /\ rejected' = IF rej THEN rejected + 1 ELSE rejected
          /\ last_res' = GetMsgTag(cur_kind)
    /\ UNCHANGED <<next_kind, rx_ok, hdr_errs,
                   tx_kind, tx_sending_hdr, tx_sent, tx_more_f,
                   tx_wire_kind, tx_busy_rej, tx_ops>>

RecvFromNext ==
    /\ ~EnableSend
    /\ ~in_data
    /\ hdr_pos = 0
    /\ cur_kind = "none"
    /\ next_kind # "none"
    /\ in_data' = TRUE
    /\ hdr_pos' = HeaderSize
    /\ data_pos' = 0
    /\ cur_kind' = next_kind
    /\ next_kind' = "none"
    /\ rx_ok' = TRUE
    /\ last_consumed' = HeaderSize
    /\ last_reject' = FALSE
    /\ last_res' = "none"
    /\ UNCHANGED <<delivered, rejected, hdr_errs,
                   tx_kind, tx_sending_hdr, tx_sent, tx_more_f,
                   tx_wire_kind, tx_busy_rej, tx_ops>>

SetSendMsg ==
    /\ EnableSend
    /\ ~SendBusy
    /\ tx_wire_kind = "none"
    /\ tx_ops < MaxTx
    /\ \E k \in ValidKinds :
        /\ tx_kind' = k
        /\ tx_sending_hdr' = TRUE
        /\ tx_sent' = 0
        /\ tx_more_f' = ExpectedMore(TRUE, k)
        /\ tx_busy_rej' = FALSE
        /\ tx_ops' = tx_ops + 1
        /\ last_consumed' = 0
        /\ last_reject' = FALSE
        /\ last_res' = "none"
        /\ UNCHANGED <<in_data, hdr_pos, data_pos, cur_kind, next_kind,
                       rx_ok, delivered, rejected, hdr_errs,
                       tx_wire_kind>>

TrySendBusy ==
    /\ EnableSend
    /\ SendBusy
    /\ ~tx_busy_rej
    /\ IF Mut = "send_overwrite" THEN
          /\ tx_kind' = "valid_empty"
          /\ tx_sending_hdr' = TRUE
          /\ tx_sent' = 0
          /\ tx_more_f' = FALSE
          /\ tx_busy_rej' = FALSE
          /\ last_res' = "send_overwrite"
       ELSE
          /\ tx_busy_rej' = TRUE
          /\ last_res' = "none"
          /\ UNCHANGED <<tx_kind, tx_sending_hdr, tx_sent, tx_more_f>>
    /\ last_consumed' = 0
    /\ last_reject' = FALSE
    /\ UNCHANGED <<in_data, hdr_pos, data_pos, cur_kind, next_kind,
                   rx_ok, delivered, rejected, hdr_errs,
                   tx_wire_kind, tx_ops>>

SendHdrPartial ==
    /\ EnableSend
    /\ tx_sending_hdr
    /\ tx_sent = 0
    /\ tx_sent' = PartHdr
    /\ tx_busy_rej' = FALSE
    /\ last_consumed' = 0
    /\ last_reject' = FALSE
    /\ last_res' = "none"
    /\ UNCHANGED <<in_data, hdr_pos, data_pos, cur_kind, next_kind,
                   rx_ok, delivered, rejected, hdr_errs,
                   tx_kind, tx_sending_hdr, tx_more_f, tx_wire_kind, tx_ops>>

SendHdrComplete ==
    /\ EnableSend
    /\ tx_sending_hdr
    /\ tx_sending_hdr' = FALSE
    /\ tx_sent' = 0
    /\ tx_busy_rej' = FALSE
    /\ IF PayloadLen(tx_kind) = 0 THEN
          /\ tx_wire_kind' = tx_kind
          /\ tx_kind' = "none"
          /\ tx_more_f' = ExpectedMore(FALSE, "none")
       ELSE
          /\ tx_wire_kind' = tx_wire_kind
          /\ tx_kind' = tx_kind
          /\ tx_more_f' = ExpectedMore(FALSE, tx_kind)
    /\ last_consumed' = 0
    /\ last_reject' = FALSE
    /\ last_res' = "none"
    /\ UNCHANGED <<in_data, hdr_pos, data_pos, cur_kind, next_kind,
                   rx_ok, delivered, rejected, hdr_errs, tx_ops>>

SendDataPartial ==
    /\ EnableSend
    /\ ~tx_sending_hdr
    /\ tx_kind # "none"
    /\ tx_sent = 0
    /\ PayloadLen(tx_kind) = 8
    /\ tx_sent' = PartData
    /\ tx_busy_rej' = FALSE
    /\ last_consumed' = 0
    /\ last_reject' = FALSE
    /\ last_res' = "none"
    /\ UNCHANGED <<in_data, hdr_pos, data_pos, cur_kind, next_kind,
                   rx_ok, delivered, rejected, hdr_errs,
                   tx_kind, tx_sending_hdr, tx_more_f, tx_wire_kind, tx_ops>>

SendDataComplete ==
    /\ EnableSend
    /\ ~tx_sending_hdr
    /\ tx_kind # "none"
    /\ tx_wire_kind' = tx_kind
    /\ tx_kind' = "none"
    /\ tx_sent' = 0
    /\ tx_more_f' = ExpectedMore(FALSE, "none")
    /\ tx_busy_rej' = FALSE
    /\ last_consumed' = 0
    /\ last_reject' = FALSE
    /\ last_res' = "none"
    /\ UNCHANGED <<in_data, hdr_pos, data_pos, cur_kind, next_kind,
                   rx_ok, delivered, rejected, hdr_errs,
                   tx_sending_hdr, tx_ops>>

SendZero ==
    /\ EnableSend
    /\ SendBusy
    /\ last_consumed' = 0
    /\ last_reject' = FALSE
    /\ last_res' = "none"
    /\ UNCHANGED <<in_data, hdr_pos, data_pos, cur_kind, next_kind,
                   rx_ok, delivered, rejected, hdr_errs,
                   tx_kind, tx_sending_hdr, tx_sent, tx_more_f,
                   tx_wire_kind, tx_busy_rej, tx_ops>>

RecvTxHdr ==
    /\ EnableSend
    /\ tx_wire_kind # "none"
    /\ ~in_data
    /\ hdr_pos = 0
    /\ cur_kind = "none"
    /\ in_data' = TRUE
    /\ hdr_pos' = HeaderSize
    /\ data_pos' = 0
    /\ cur_kind' = tx_wire_kind
    /\ tx_wire_kind' = "none"
    /\ rx_ok' = TRUE
    /\ last_consumed' = HeaderSize
    /\ last_reject' = FALSE
    /\ last_res' = "none"
    /\ UNCHANGED <<next_kind, delivered, rejected, hdr_errs,
                   tx_kind, tx_sending_hdr, tx_sent, tx_more_f,
                   tx_busy_rej, tx_ops>>

Next ==
    \/ RecvHdrPartial
    \/ RecvHdrComplete
    \/ RecvHdrFull
    \/ RecvHdrMulti
    \/ RecvDataPartial
    \/ RecvDataComplete
    \/ RecvZeroChunk
    \/ RecvWhenComplete
    \/ GetMsg
    \/ RecvFromNext
    \/ SetSendMsg
    \/ TrySendBusy
    \/ SendHdrPartial
    \/ SendHdrComplete
    \/ SendDataPartial
    \/ SendDataComplete
    \/ SendZero
    \/ RecvTxHdr

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ in_data \in BOOLEAN
    /\ hdr_pos \in {0, PartHdr, HeaderSize}
    /\ data_pos \in {0, PartData, 4, 8}
    /\ cur_kind \in {"none"} \cup FrameKinds
    /\ next_kind \in {"none", "valid_empty", "valid_small"}
    /\ rx_ok \in BOOLEAN
    /\ last_consumed \in 0..(HeaderSize + 1)
    /\ last_reject \in BOOLEAN
    /\ delivered \in 0..MaxMsgs
    /\ rejected \in 0..MaxMsgs
    /\ hdr_errs \in 0..MaxErrs
    /\ tx_kind \in {"none"} \cup ValidKinds
    /\ tx_sending_hdr \in BOOLEAN
    /\ tx_sent \in {0, PartData, PartHdr}
    /\ tx_more_f \in BOOLEAN
    /\ tx_wire_kind \in {"none"} \cup ValidKinds
    /\ tx_busy_rej \in BOOLEAN
    /\ tx_ops \in 0..MaxTx
    /\ last_res \in ResultTags

HeaderPosBound ==
    /\ (~in_data => hdr_pos < HeaderSize /\ data_pos = 0 /\ MsgLen = 0)
    /\ (in_data => hdr_pos = HeaderSize /\ cur_kind # "none")

DataPosBound ==
    /\ (in_data => data_pos <= MsgLen)
    /\ (~in_data => data_pos = 0)

ValidHeaderOnlyInData ==
    in_data => cur_kind \notin BadHdrKinds

ResetAfterError ==
    ~rx_ok => (~in_data /\ hdr_pos = 0 /\ data_pos = 0 /\ MsgLen = 0 /\ cur_kind = "none" /\ last_consumed = 0)

ConsumptionBound ==
    /\ last_consumed <= HeaderSize
    /\ (last_res = "recv_hdr_multi" => last_consumed = HeaderSize)
    /\ (in_data /\ data_pos > 0 => last_consumed <= 8)
    /\ (last_res = "recv_when_complete" => last_consumed = 0)

RejectConsistent ==
    /\ (last_res \in {"get_bad_cksum", "get_bad_cmd"} => last_reject)
    /\ (last_res = "get_valid" => ~last_reject)
    /\ (last_res \in {"get_valid", "get_bad_cksum", "get_bad_cmd"} => ~in_data /\ hdr_pos = 0 /\ data_pos = 0)

CountsBound ==
    /\ delivered + rejected <= MaxMsgs
    /\ hdr_errs <= MaxErrs
    /\ tx_ops <= MaxTx
    /\ (next_kind # "none" => ~EnableSend)

SendStateConsistent ==
    /\ (tx_sending_hdr => tx_kind # "none" /\ tx_sent < HeaderSize)
    /\ (~tx_sending_hdr /\ tx_kind # "none" => tx_sent < PayloadLen(tx_kind))
    /\ (tx_kind = "none" => ~tx_sending_hdr /\ tx_sent = 0)
    /\ (tx_wire_kind # "none" => EnableSend)
    /\ (tx_busy_rej => SendBusy)
    /\ (last_res # "send_overwrite")

SendMoreExact ==
    /\ (tx_sending_hdr => tx_more_f = (PayloadLen(tx_kind) > 0))
    /\ (~tx_sending_hdr => ~tx_more_f)

W_PartialHeader == ~(~in_data /\ hdr_pos = PartHdr)
W_PartialData == ~(in_data /\ data_pos = PartData /\ data_pos < MsgLen)
W_ZeroLenComplete == ~(in_data /\ MsgLen = 0 /\ Complete)
W_BadMagic == ~(last_res = "err_bad_magic")
W_Oversize == ~(last_res \in {"err_oversize_proto", "err_oversize_max"})
W_MaxLenProbe == ~(in_data /\ cur_kind = "max_len_probe" /\ data_pos = 4)
W_BadChecksum == ~(last_res = "get_bad_cksum" /\ last_reject)
W_BadCommand == ~(last_res = "get_bad_cmd" /\ last_reject)
W_MultiMsgBoundary == ~(Complete /\ next_kind # "none")
W_ValidRoundtrip == ~(delivered >= 2)
W_SendRoundtrip == ~(EnableSend /\ delivered >= 2 /\ tx_ops >= 2)
=============================================================================
