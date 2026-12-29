---- MODULE TorConnection ----
EXTENDS Integers, Sequences, FiniteSets, Util

CONSTANTS
  Mode,
  MaxHandlers,
  MaxLines,
  FixDataBlock,
  FixWaitPollHup,
  Mut

VARIABLES
  sockOpen,
  peerClosed,
  handlers,
  nextTag,
  hasPartial,
  msgCode,
  msgLines,
  dispatched,
  seenAsync,
  lastRecvOk,
  waitRet,
  pendingWire,
  droppedOnReset,
  parseCase,
  parseRes

vars == <<sockOpen, peerClosed, handlers, nextTag, hasPartial, msgCode, msgLines,
          dispatched, seenAsync, lastRecvOk, waitRet,
          pendingWire, droppedOnReset,
          parseCase, parseRes>>

NoParse == [cmd |-> <<>>, rest |-> <<>>, entries |-> <<>>]

PopIdx(q) ==
  IF Mut = "lifo_handlers" THEN Len(q) ELSE 1

IsFramingMode == Mode \in {"conn_framing", "link_framing"}
IsDataMode == Mode \in {"conn_data", "link_data_bug"}
IsWaitHupMode == Mode \in {"conn_wait_hup", "link_wait_hup"}
IsParseMode == Mode \in {"parse", "link_parse"}

ParseInput(c) ==
  IF c = 1 THEN
    <<65, 85, 84, 72, 32, 77, 69, 84, 72, 79, 68, 83, 61, 67, 79, 79, 75, 73, 69, 44, 83, 65, 70, 69, 67, 79, 79, 75, 73, 69, 32, 67, 79, 79, 75, 73, 69, 70, 73, 76, 69, 61, 34, 47, 116, 109, 112, 47, 99, 34>>
  ELSE IF c = 2 THEN
    <<86, 69, 82, 83, 73, 79, 78, 32, 84, 111, 114, 61, 34, 48, 46, 52, 46, 56, 46, 49, 48, 34>>
  ELSE IF c = 3 THEN
    <<65, 85, 84, 72, 67, 72, 65, 76, 76, 69, 78, 71, 69, 32, 83, 69, 82, 86, 69, 82, 72, 65, 83, 72, 61, 97, 97, 97, 97, 32, 83, 69, 82, 86, 69, 82, 78, 79, 78, 67, 69, 61, 98, 98, 98, 98>>
  ELSE IF c = 4 THEN
    <<67, 79, 77, 77, 65, 78, 68>>
  ELSE IF c = 5 THEN
    <<75, 69, 89, 32, 70, 111, 111, 61, 66, 97, 114, 61, 66, 97, 122, 32, 83, 112, 97, 109, 61, 69, 103, 103, 115>>
  ELSE IF c = 6 THEN
    <<75, 69, 89, 32, 69, 115, 99, 61, 34, 65, 92, 92, 66, 92, 34, 67, 92, 110, 68, 92, 116, 69, 92, 114, 70, 34>>
  ELSE IF c = 7 THEN
    <<75, 69, 89, 32, 79, 99, 116, 61, 34, 92, 51, 55, 55, 92, 52, 48, 48, 92, 48, 34>>
  ELSE IF c = 8 THEN
    <<75, 69, 89, 32, 66, 97, 114, 101, 61, 34, 69, 115, 99, 97, 112, 101, 92, 34>>
  ELSE IF c = 9 THEN
    <<75, 69, 89, 32, 83, 79, 77, 69, 61, 97, 114, 103, 115, 44, 104, 101, 114, 101, 32, 77, 79, 82, 69, 32, 111, 112, 116, 105, 111, 110, 97, 108, 61, 97, 114, 103, 117, 109, 101, 110, 116, 115>>
  ELSE
    <<75, 69, 89, 32, 65, 61, 49, 32, 32, 66, 61, 50>>

RECURSIVE BytesLt(_, _)
BytesLt(a, b) ==
  IF a = <<>> THEN b # <<>>
  ELSE IF b = <<>> THEN FALSE
  ELSE IF Head(a) # Head(b) THEN Head(a) < Head(b)
  ELSE BytesLt(Tail(a), Tail(b))

RECURSIVE InsertSorted(_, _, _)
InsertSorted(entries, k, v) ==
  IF entries = <<>> THEN <<[k |-> k, v |-> v]>>
  ELSE LET h == Head(entries)
       IN IF h.k = k THEN <<[k |-> k, v |-> v]>> \o Tail(entries)
          ELSE IF BytesLt(k, h.k) THEN <<[k |-> k, v |-> v]>> \o entries
          ELSE <<h>> \o InsertSorted(Tail(entries), k, v)

RECURSIVE ScanUntilSpace(_, _)
ScanUntilSpace(s, ptr) ==
  IF ptr > Len(s) \/ s[ptr] = 32 THEN ptr
  ELSE ScanUntilSpace(s, ptr + 1)

SplitReplyLineOp(s) ==
  LET p == ScanUntilSpace(s, 1)
      cmd == SubSeq(s, 1, p - 1)
      rest == IF p <= Len(s) THEN SubSeq(s, p + 1, Len(s)) ELSE <<>>
  IN [cmd |-> cmd, rest |-> rest]

RECURSIVE ScanKeyEnd(_, _)
ScanKeyEnd(s, ptr) ==
  IF ptr > Len(s) \/ s[ptr] = 61 \/ s[ptr] = 32 THEN ptr
  ELSE ScanKeyEnd(s, ptr + 1)

RECURSIVE ScanQuotedEnd(_, _, _)
ScanQuotedEnd(s, ptr, esc) ==
  IF ptr > Len(s) THEN ptr
  ELSE IF ~esc /\ s[ptr] = 34 THEN ptr
  ELSE ScanQuotedEnd(s, ptr + 1, s[ptr] = 92 /\ ~esc)

IsOctal(b) == b >= 48 /\ b <= 55

RECURSIVE CountOctal(_, _, _)
CountOctal(raw, pos, cnt) ==
  IF cnt >= 3 \/ (pos + cnt) > Len(raw) \/ ~IsOctal(raw[pos + cnt]) THEN cnt
  ELSE CountOctal(raw, pos, cnt + 1)

RECURSIVE EvalOctal(_, _, _, _)
EvalOctal(raw, pos, rem, acc) ==
  IF rem = 0 THEN acc % 256
  ELSE EvalOctal(raw, pos + 1, rem - 1, acc * 8 + (raw[pos] - 48))

RECURSIVE UnescapeQuotedRec(_, _, _)
UnescapeQuotedRec(raw, i, acc) ==
  IF i > Len(raw) THEN acc
  ELSE IF raw[i] = 92 THEN
    LET c == raw[i + 1]
    IN IF c = 110 THEN UnescapeQuotedRec(raw, i + 2, Append(acc, 10))
       ELSE IF c = 116 THEN UnescapeQuotedRec(raw, i + 2, Append(acc, 9))
       ELSE IF c = 114 THEN UnescapeQuotedRec(raw, i + 2, Append(acc, 13))
       ELSE IF IsOctal(c) THEN
         LET j0 == CountOctal(raw, i + 1, 1)
             j == IF j0 = 3 /\ c > 51 /\ Mut # "parse_bad_octal" THEN 2 ELSE j0
             octVal == EvalOctal(raw, i + 1, j, 0)
         IN UnescapeQuotedRec(raw, i + 1 + j, Append(acc, octVal))
       ELSE UnescapeQuotedRec(raw, i + 2, Append(acc, c))
  ELSE UnescapeQuotedRec(raw, i + 1, Append(acc, raw[i]))

RECURSIVE ParseMappingRec(_, _, _)
ParseMappingRec(s, ptr, acc) ==
  IF ptr > Len(s) THEN acc
  ELSE LET ke == ScanKeyEnd(s, ptr)
       IN IF ke > Len(s) THEN <<>>
          ELSE IF s[ke] = 32 THEN
            IF Mut = "parse_no_optargs" THEN ParseMappingRec(s, ke + 1, acc)
            ELSE acc
          ELSE LET key == SubSeq(s, ptr, ke - 1)
                   vp == ke + 1
               IN IF vp <= Len(s) /\ s[vp] = 34 THEN
                    LET qe == ScanQuotedEnd(s, vp + 1, FALSE)
                    IN IF qe > Len(s) THEN <<>>
                       ELSE LET raw == SubSeq(s, vp + 1, qe - 1)
                                val == UnescapeQuotedRec(raw, 1, <<>>)
                                pAfter == qe + 1
                                pNext == IF pAfter <= Len(s) /\ s[pAfter] = 32 THEN pAfter + 1 ELSE pAfter
                            IN ParseMappingRec(s, pNext, InsertSorted(acc, key, val))
                  ELSE
                    LET ve == ScanUntilSpace(s, vp)
                        val == SubSeq(s, vp, ve - 1)
                        pNext == IF ve <= Len(s) /\ s[ve] = 32 THEN ve + 1 ELSE ve
                    IN ParseMappingRec(s, pNext, InsertSorted(acc, key, val))

RunParser(c) ==
  LET sp == SplitReplyLineOp(ParseInput(c))
  IN [cmd |-> sp.cmd, rest |-> sp.rest, entries |-> ParseMappingRec(sp.rest, 1, <<>>)]

Init ==
  /\ sockOpen = ~IsParseMode
  /\ peerClosed = FALSE
  /\ handlers = <<>>
  /\ nextTag = 1
  /\ hasPartial = FALSE
  /\ msgCode = 0
  /\ msgLines = <<>>
  /\ dispatched = <<>>
  /\ seenAsync = FALSE
  /\ lastRecvOk = TRUE
  /\ waitRet = FALSE
  /\ pendingWire = <<>>
  /\ droppedOnReset = FALSE
  /\ parseCase = 0
  /\ parseRes = NoParse

SendCmd ==
  /\ ~IsParseMode
  /\ sockOpen
  /\ nextTag <= MaxHandlers
  /\ handlers' = Append(handlers, [tag |-> nextTag])
  /\ nextTag' = nextTag + 1
  /\ UNCHANGED <<sockOpen, peerClosed, hasPartial, msgCode, msgLines, dispatched, seenAsync, lastRecvOk, waitRet,
                 pendingWire, droppedOnReset,
                 parseCase, parseRes>>

RecvSplitFirst ==
  /\ IsFramingMode
  /\ sockOpen
  /\ lastRecvOk
  /\ ~hasPartial
  /\ hasPartial' = TRUE
  /\ lastRecvOk' = TRUE
  /\ UNCHANGED <<sockOpen, peerClosed, handlers, nextTag, msgCode, msgLines, dispatched, seenAsync, waitRet, pendingWire,
                 droppedOnReset, parseCase, parseRes>>

RecvSplitSecond ==
  /\ IsFramingMode
  /\ sockOpen
  /\ lastRecvOk
  /\ hasPartial
  /\ Len(msgLines) <= MaxLines
  /\ IF Len(msgLines) >= MaxLines /\ Mut # "no_line_limit" THEN
       /\ hasPartial' = TRUE
       /\ lastRecvOk' = FALSE
       /\ UNCHANGED <<msgCode, msgLines>>
     ELSE
       /\ hasPartial' = FALSE
       /\ lastRecvOk' = TRUE
       /\ msgCode' = 250
       /\ msgLines' = Append(msgLines, "mid")
  /\ UNCHANGED <<sockOpen, peerClosed, handlers, nextTag, dispatched,
                 seenAsync, waitRet, pendingWire,
                 droppedOnReset, parseCase, parseRes>>

RecvMidLine ==
  /\ IsFramingMode
  /\ sockOpen
  /\ lastRecvOk
  /\ ~hasPartial
  /\ Len(msgLines) <= MaxLines
  /\ IF Len(msgLines) >= MaxLines /\ Mut # "no_line_limit" THEN
       /\ hasPartial' = TRUE
       /\ lastRecvOk' = FALSE
       /\ UNCHANGED <<msgCode, msgLines>>
     ELSE
       /\ hasPartial' = FALSE
       /\ lastRecvOk' = TRUE
       /\ msgCode' = 250
       /\ msgLines' = Append(msgLines, "mid")
  /\ UNCHANGED <<sockOpen, peerClosed, handlers, nextTag, dispatched, seenAsync, waitRet, pendingWire,
                 droppedOnReset, parseCase, parseRes>>

RecvShortLine ==
  /\ IsFramingMode
  /\ sockOpen
  /\ lastRecvOk
  /\ ~hasPartial
  /\ IF Len(msgLines) >= MaxLines /\ Mut # "no_line_limit" THEN
       /\ hasPartial' = TRUE
       /\ lastRecvOk' = FALSE
     ELSE
       /\ hasPartial' = FALSE
       /\ lastRecvOk' = TRUE
  /\ UNCHANGED <<sockOpen, peerClosed, handlers, nextTag, msgCode, msgLines,
                 dispatched, seenAsync, waitRet, pendingWire,
                 droppedOnReset, parseCase, parseRes>>

RecvEndReply ==
  /\ IsFramingMode
  /\ sockOpen
  /\ lastRecvOk
  /\ ~hasPartial
  /\ \E code \in {250, 515} :
       IF Len(msgLines) >= MaxLines /\ Mut # "no_line_limit" THEN
         /\ hasPartial' = TRUE
         /\ lastRecvOk' = FALSE
         /\ UNCHANGED <<sockOpen, peerClosed, handlers, nextTag, msgCode,
                        msgLines, dispatched, seenAsync, waitRet, pendingWire, droppedOnReset,
                        parseCase, parseRes>>
       ELSE
         LET nlines == Len(msgLines) + 1
         IN IF handlers # <<>> THEN
              LET idx == PopIdx(handlers)
                  h == handlers[idx]
              IN /\ handlers' = RemoveAt(handlers, idx)
                 /\ dispatched' = Append(dispatched, [tag |-> h.tag, code |-> code, nlines |-> nlines])
                 /\ msgCode' = IF Mut = "no_msg_clear" THEN code ELSE 0
                 /\ msgLines' = IF Mut = "no_msg_clear" THEN Append(msgLines, "end") ELSE <<>>
                 /\ lastRecvOk' = TRUE
                 /\ UNCHANGED <<sockOpen, peerClosed, nextTag, hasPartial, seenAsync, waitRet, pendingWire,
                                droppedOnReset,
                                parseCase, parseRes>>
            ELSE
              /\ msgCode' = IF Mut = "no_msg_clear" THEN code ELSE 0
              /\ msgLines' = IF Mut = "no_msg_clear" THEN Append(msgLines, "end") ELSE <<>>
              /\ lastRecvOk' = TRUE
              /\ UNCHANGED <<sockOpen, peerClosed, handlers, nextTag, hasPartial, dispatched, seenAsync, waitRet, pendingWire,
                             droppedOnReset, parseCase, parseRes>>

RecvAsync650 ==
  /\ IsFramingMode
  /\ sockOpen
  /\ lastRecvOk
  /\ ~hasPartial
  /\ msgLines = <<>>
  /\ IF Mut = "async_consumes_handler" /\ handlers # <<>> THEN
       LET idx == PopIdx(handlers)
           h == handlers[idx]
       IN /\ handlers' = RemoveAt(handlers, idx)
          /\ dispatched' = Append(dispatched, [tag |-> h.tag, code |-> 650, nlines |-> 1])
          /\ UNCHANGED <<seenAsync>>
     ELSE
       /\ seenAsync' = TRUE
       /\ UNCHANGED <<handlers, dispatched>>
  /\ msgCode' = IF Mut = "no_msg_clear" THEN 650 ELSE 0
  /\ msgLines' = IF Mut = "no_msg_clear" THEN <<"async">> ELSE <<>>
  /\ lastRecvOk' = TRUE
  /\ UNCHANGED <<sockOpen, peerClosed, nextTag, hasPartial, waitRet, pendingWire, droppedOnReset,
                 parseCase, parseRes>>

RecvOversizedLine ==
  /\ IsFramingMode
  /\ sockOpen
  /\ lastRecvOk
  /\ ~hasPartial
  /\ Len(msgLines) <= MaxLines
  /\ IF Mut = "no_line_limit" THEN
       /\ hasPartial' = FALSE
       /\ lastRecvOk' = TRUE
       /\ msgCode' = 250
       /\ msgLines' = Append(msgLines, "oversized")
     ELSE
       /\ hasPartial' = TRUE
       /\ lastRecvOk' = FALSE
       /\ UNCHANGED <<msgCode, msgLines>>
  /\ UNCHANGED <<sockOpen, peerClosed, handlers, nextTag, dispatched, seenAsync, waitRet, pendingWire,
                 droppedOnReset, parseCase, parseRes>>

RecvDataBlockWithSpaceAt3 ==
  /\ IsDataMode
  /\ sockOpen
  /\ lastRecvOk
  /\ ~hasPartial
  /\ msgLines = <<>>
  /\ Len(handlers) >= 1
  /\ IF FixDataBlock THEN
       LET idx == PopIdx(handlers)
           h == handlers[idx]
       IN /\ handlers' = RemoveAt(handlers, idx)
          /\ dispatched' = Append(dispatched, [tag |-> h.tag, code |-> 250, nlines |-> 3])
          /\ msgCode' = 0
          /\ msgLines' = <<>>
          /\ lastRecvOk' = TRUE
          /\ UNCHANGED <<sockOpen, peerClosed, nextTag, hasPartial, seenAsync,
                         waitRet, pendingWire,
                         droppedOnReset, parseCase, parseRes>>
     ELSE
       LET idx1 == PopIdx(handlers)
           h1 == handlers[idx1]
           rem1 == RemoveAt(handlers, idx1)
           d1 == Append(dispatched, [tag |-> h1.tag, code |-> 0, nlines |-> 2])
       IN IF rem1 # <<>> THEN
            LET idx2 == PopIdx(rem1)
                h2 == rem1[idx2]
            IN /\ handlers' = RemoveAt(rem1, idx2)
               /\ dispatched' = Append(d1, [tag |-> h2.tag, code |-> 250, nlines |-> 1])
               /\ msgCode' = 0
               /\ msgLines' = <<>>
               /\ lastRecvOk' = TRUE
               /\ UNCHANGED <<sockOpen, peerClosed, nextTag, hasPartial, seenAsync, waitRet, pendingWire,
                              droppedOnReset, parseCase, parseRes>>
          ELSE
            /\ handlers' = <<>>
            /\ dispatched' = d1
            /\ msgCode' = 0
            /\ msgLines' = <<>>
            /\ lastRecvOk' = TRUE
            /\ UNCHANGED <<sockOpen, peerClosed, nextTag, hasPartial, seenAsync, waitRet, pendingWire,
                           droppedOnReset, parseCase, parseRes>>

RecvEOF ==
  /\ IsFramingMode
  /\ sockOpen
  /\ lastRecvOk
  /\ peerClosed' = TRUE
  /\ lastRecvOk' = FALSE
  /\ UNCHANGED <<sockOpen, handlers, nextTag, hasPartial, msgCode, msgLines, dispatched, seenAsync, waitRet, pendingWire,
                 droppedOnReset, parseCase, parseRes>>

RecvWouldBlock ==
  /\ IsFramingMode
  /\ sockOpen
  /\ lastRecvOk
  /\ lastRecvOk' = TRUE
  /\ UNCHANGED <<sockOpen, peerClosed, handlers, nextTag, hasPartial, msgCode, msgLines,
                 dispatched, seenAsync, waitRet, pendingWire,
                 droppedOnReset, parseCase, parseRes>>

Disconnect ==
  /\ ~IsParseMode
  /\ sockOpen
  /\ sockOpen' = FALSE
  /\ IF Mut = "no_clear_on_disc" THEN
       UNCHANGED <<handlers, hasPartial, msgCode, msgLines>>
     ELSE
       /\ handlers' = <<>>
       /\ hasPartial' = FALSE
       /\ msgCode' = 0
       /\ msgLines' = <<>>
  /\ UNCHANGED <<peerClosed, nextTag, dispatched, seenAsync, lastRecvOk, waitRet, pendingWire,
                 droppedOnReset, parseCase, parseRes>>

PeerSendAndClose ==
  /\ IsWaitHupMode
  /\ sockOpen
  /\ ~peerClosed
  /\ pendingWire = <<>>
  /\ Len(handlers) >= 1
  /\ peerClosed' = TRUE
  /\ pendingWire' = <<"fin_with_reply">>
  /\ UNCHANGED <<sockOpen, handlers, nextTag, hasPartial, msgCode, msgLines, dispatched, seenAsync, lastRecvOk, waitRet,
                 droppedOnReset, parseCase, parseRes>>

PeerSendAndReset ==
  /\ IsWaitHupMode
  /\ sockOpen
  /\ ~peerClosed
  /\ pendingWire = <<>>
  /\ Len(handlers) >= 1
  /\ peerClosed' = TRUE
  /\ pendingWire' = <<"rst_with_reply">>
  /\ UNCHANGED <<sockOpen, handlers, nextTag, hasPartial, msgCode, msgLines, dispatched, seenAsync, lastRecvOk, waitRet,
                 droppedOnReset, parseCase, parseRes>>

WaitForDataAction ==
  /\ IsWaitHupMode
  /\ sockOpen
  /\ ~waitRet
  /\ pendingWire \in {<<"fin_with_reply">>, <<"rst_with_reply">>}
  /\ IF pendingWire = <<"fin_with_reply">> \/ FixWaitPollHup THEN
       /\ waitRet' = TRUE
       /\ UNCHANGED <<sockOpen, peerClosed, handlers, nextTag, hasPartial, msgCode,
                      msgLines, dispatched, seenAsync, lastRecvOk, pendingWire, droppedOnReset,
                      parseCase, parseRes>>
     ELSE
       /\ waitRet' = FALSE
       /\ sockOpen' = FALSE
       /\ handlers' = <<>>
       /\ hasPartial' = FALSE
       /\ msgCode' = 0
       /\ msgLines' = <<>>
       /\ droppedOnReset' = TRUE
       /\ UNCHANGED <<peerClosed, nextTag, dispatched, seenAsync, lastRecvOk, pendingWire,
                      parseCase, parseRes>>

DrainAfterWait ==
  /\ IsWaitHupMode
  /\ sockOpen
  /\ waitRet
  /\ pendingWire \in {<<"fin_with_reply">>, <<"rst_with_reply">>}
  /\ handlers # <<>>
  /\ LET idx == PopIdx(handlers)
         h == handlers[idx]
     IN /\ handlers' = RemoveAt(handlers, idx)
        /\ dispatched' = Append(dispatched, [tag |-> h.tag, code |-> 515, nlines |-> 1])
        /\ pendingWire' = <<>>
        /\ waitRet' = FALSE
        /\ lastRecvOk' = TRUE
        /\ UNCHANGED <<sockOpen, peerClosed, nextTag, hasPartial, msgCode, msgLines,
                       seenAsync,
                       droppedOnReset, parseCase, parseRes>>

RunParseCase ==
  /\ IsParseMode
  /\ parseCase < 10
  /\ LET nc == parseCase + 1
     IN /\ parseCase' = nc
        /\ parseRes' = RunParser(nc)
        /\ UNCHANGED <<sockOpen, peerClosed, handlers, nextTag, hasPartial, msgCode,
                       msgLines, dispatched, seenAsync, lastRecvOk, waitRet, pendingWire,
                       droppedOnReset>>

Next ==
  \/ SendCmd
  \/ RecvSplitFirst
  \/ RecvSplitSecond
  \/ RecvMidLine
  \/ RecvShortLine
  \/ RecvEndReply
  \/ RecvAsync650
  \/ RecvOversizedLine
  \/ RecvDataBlockWithSpaceAt3
  \/ RecvEOF
  \/ RecvWouldBlock
  \/ Disconnect
  \/ PeerSendAndClose
  \/ PeerSendAndReset
  \/ WaitForDataAction
  \/ DrainAfterWait
  \/ RunParseCase

Spec == Init /\ [][Next]_vars

LiveSpec ==
  /\ Spec
  /\ WF_vars(WaitForDataAction)
  /\ WF_vars(DrainAfterWait)

TypeOK ==
  /\ sockOpen \in BOOLEAN
  /\ peerClosed \in BOOLEAN
  /\ nextTag \in 1..(MaxHandlers + 1)
  /\ hasPartial \in BOOLEAN
  /\ msgCode \in {0, 250, 515, 650}
  /\ seenAsync \in BOOLEAN
  /\ lastRecvOk \in BOOLEAN
  /\ waitRet \in BOOLEAN
  /\ droppedOnReset \in BOOLEAN
  /\ parseCase \in 0..10

NoDataReplyDesyncInv ==
  \A i \in 1..Len(dispatched) : dispatched[i].code # 0

NoDroppedDataOnResetInv == ~droppedOnReset

HandlerFIFOInv ==
  \A i \in 1..Len(dispatched) :
    \A j \in 1..Len(dispatched) :
      i < j => dispatched[i].tag < dispatched[j].tag

AsyncNeverPopsHandlerInv ==
  \A i \in 1..Len(dispatched) : dispatched[i].code # 650

DisconnectClearsStateInv ==
  (~sockOpen /\ ~IsParseMode) =>
    (handlers = <<>> /\ ~hasPartial /\ msgCode = 0 /\ msgLines = <<>>)

ReplyBoundedInv ==
  /\ Len(msgLines) <= MaxLines
  /\ \A i \in 1..Len(msgLines) : msgLines[i] # "oversized"

MessageClearedAfterDispatchInv ==
  (Len(dispatched) > 0 /\ sockOpen /\ ~hasPartial /\ msgLines # <<>>) =>
    (msgLines[Len(msgLines)] # "end" /\ msgLines[Len(msgLines)] # "async")

ParseValidInv ==
  (IsParseMode /\ parseCase > 0) =>
    /\ Len(parseRes.cmd) > 0
    /\ \A i \in 1..Len(parseRes.cmd) : parseRes.cmd[i] # 32
    /\ \A i \in 1..Len(parseRes.entries) :
         /\ Len(parseRes.entries[i].k) > 0
         /\ \A j \in 1..Len(parseRes.entries[i].k) : parseRes.entries[i].k[j] \notin {32, 61}
         /\ \A j \in 1..Len(parseRes.entries[i].v) : parseRes.entries[i].v[j] \in 0..255
    /\ \A i \in 1..(Len(parseRes.entries) - 1) :
         BytesLt(parseRes.entries[i].k, parseRes.entries[i + 1].k)
    /\ (parseCase = 6 => Len(parseRes.entries) = 1 /\ parseRes.entries[1].v = <<65, 92, 66, 34, 67, 10, 68, 9, 69, 13, 70>>)
    /\ (parseCase = 7 => Len(parseRes.entries) = 1 /\ parseRes.entries[1].v = <<255, 32, 48, 0>>)
    /\ (parseCase = 8 => Len(parseRes.entries) = 0)
    /\ (parseCase = 9 => Len(parseRes.entries) = 1)
    /\ (parseCase = 10 => Len(parseRes.entries) = 1)

WNoMultilineDispatch ==
  ~(\E i \in 1..Len(dispatched) : dispatched[i].nlines >= 2)

WNoAsyncSkipped ==
  ~(seenAsync /\ Len(handlers) > 0)

WNoLimitHit == lastRecvOk \/ peerClosed

PendingWireEventuallyDispatched ==
  (pendingWire # <<>> /\ sockOpen) ~> (Len(dispatched) > 0 \/ (~sockOpen /\ ~droppedOnReset))

====
