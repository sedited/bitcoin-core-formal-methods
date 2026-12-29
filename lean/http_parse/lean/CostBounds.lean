import HttpSpec

namespace HttpSpec

def DEFAULT_HTTP_THREADS : Nat := 16
def DEFAULT_HTTP_WORKQUEUE : Nat := 64
def DEFAULT_HTTP_SERVER_TIMEOUT : Nat := 30
def DEFAULT_MAX_HTTP_CONNECTIONS : Nat := 16
def HTTP_RECV_BUF_SIZE : Nat := 65536
def MIN_HEADER_LINE_BYTES : Nat := 3
def MAX_HEADER_COUNT : Nat := maxHeadersSize / MIN_HEADER_LINE_BYTES
def HEADER_ENTRY_OVERHEAD_BYTES : Nat := 64

def CONTROL_LINE_SLOPE : Nat := 2
def CONTROL_LINE_CONST : Nat := 22
def HEADER_LINE_SLOPE : Nat := 4
def HEADER_LINE_CONST : Nat := 25
def CHUNK_SIZE_LINE_SLOPE : Nat := 4
def CHUNK_SIZE_LINE_CONST : Nat := 24
def FINISH_HEADERS_HDR_SLOPE : Nat := 5
def FINISH_HEADERS_CONST : Nat := 29
def REPLY_CONST_STEPS : Nat := 19
def FEED_BYTE_SLOPE : Nat := 32

def headersByteSum (hdrs : Array Header) : Nat :=
  hdrs.foldl (fun acc h => acc + h.key.size + h.val.size) 0

def bytesArraySum (xs : Array ByteArray) : Nat :=
  xs.foldl (fun acc b => acc + b.size) 0

def bytesArraySumFrom (xs : Array ByteArray) (i : Nat) : Nat :=
  if h : i < xs.size then
    xs[i].size + bytesArraySumFrom xs (i + 1)
  else
    0
termination_by xs.size - i

def requestWorkingBytes (st : ConnState) : Nat :=
  st.lineBuf.size +
  st.curReq.target.size +
  headersByteSum st.curReq.headers +
  st.curReq.headers.size * HEADER_ENTRY_OVERHEAD_BYTES +
  st.curReq.body.size

def maxRequestWorkingBytes : Nat :=
  maxHeadersSize +
  maxHeadersSize +
  maxHeadersSize +
  MAX_HEADER_COUNT * HEADER_ENTRY_OVERHEAD_BYTES +
  maxBodySize

def maxHeaderOnlyWorkingBytes : Nat :=
  maxHeadersSize +
  maxHeadersSize +
  maxHeadersSize +
  MAX_HEADER_COUNT * HEADER_ENTRY_OVERHEAD_BYTES

def serverDefaultWorkingBytes (conns workqueue : Nat) : Nat :=
  (conns + workqueue) * maxRequestWorkingBytes + conns * HTTP_RECV_BUF_SIZE

def connPotential (st : ConnState) : Nat :=
  if st.disconnect then 0
  else
    9 * st.lineBuf.size +
    (match st.curReq.phase with | .needsHeaders => 4 * st.curReq.hdrConsumed | _ => 0) +
    st.curReq.hdrConsumed

def HttpMemoryWf (st : ConnState) : Prop :=
  ConnWf st ∧
  st.lineBuf.size ≤ maxHeadersSize ∧
  st.curReq.target.size ≤ maxHeadersSize ∧
  st.curReq.hdrConsumed ≤ maxHeadersSize ∧
  headersByteSum st.curReq.headers + 2 * st.curReq.headers.size ≤ st.curReq.hdrConsumed ∧
  3 * st.curReq.headers.size ≤ st.curReq.hdrConsumed ∧
  (st.curReq.phase = .init →
    st.curReq.headers.size = 0 ∧ st.curReq.hdrConsumed = 0 ∧ st.curReq.target.size = 0)

private theorem headersByteSum_empty : headersByteSum #[] = 0 := rfl

private theorem headersByteSum_push (hdrs : Array Header) (h : Header) :
    headersByteSum (hdrs.push h) = headersByteSum hdrs + h.key.size + h.val.size := by
  unfold headersByteSum
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append]
  simp [List.foldl]

private theorem headersByteSum_eq_zero_of_size_zero (hdrs : Array Header) (h : hdrs.size = 0) :
    headersByteSum hdrs = 0 := by
  have he : hdrs = #[] := Array.eq_empty_of_size_eq_zero h
  rw [he]
  rfl

private theorem extract_size_le (bs : ByteArray) (lo hi : Nat) :
    (bs.extract lo hi).size ≤ bs.size := by
  rw [ByteArray.size_extract]
  omega

private theorem extract_size_eq_of_le (bs : ByteArray) (lo hi : Nat) (h : hi ≤ bs.size) :
    (bs.extract lo hi).size = hi - lo := by
  rw [ByteArray.size_extract]
  omega

private theorem stripTrailingCR_size_le (bs : ByteArray) :
    (stripTrailingCR bs).size ≤ bs.size := by
  unfold stripTrailingCR
  split
  · split
    · exact extract_size_le bs 0 (bs.size - 1)
    · exact Nat.le_refl _
  · exact Nat.le_refl _

private theorem list_foldl_add_shift {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl]
    rw [ih (init + f x), ih (0 + f x)]
    omega

private theorem bytesArraySumFrom_eq_drop (xs : Array ByteArray) (i : Nat) :
    bytesArraySumFrom xs i = (xs.toList.drop i).foldl (fun acc b => acc + b.size) 0 := by
  induction hn : xs.size - i using Nat.strongRecOn generalizing i with
  | ind n ih =>
    unfold bytesArraySumFrom
    by_cases hlt : i < xs.size
    · simp only [hlt, ↓reduceDIte]
      have hlen : i < xs.toList.length := by simpa using hlt
      have hdrop : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons hlen]
        rfl
      rw [hdrop, List.foldl_cons, list_foldl_add_shift]
      have hrec := ih (xs.size - (i + 1)) (by omega) (i + 1) rfl
      rw [hrec]
      omega
    · simp only [hlt, ↓reduceDIte]
      have hge : xs.toList.length ≤ i := by simpa using Nat.le_of_not_lt hlt
      rw [List.drop_eq_nil_of_le hge]
      rfl

private theorem bytesArraySum_eq_from_zero (xs : Array ByteArray) :
    bytesArraySum xs = bytesArraySumFrom xs 0 := by
  rw [bytesArraySumFrom_eq_drop, List.drop_zero]
  unfold bytesArraySum
  rw [← Array.foldl_toList]

private theorem bytesArraySumFrom_zero_split (xs : Array ByteArray) (h : 0 < xs.size) :
    xs[0].size + bytesArraySumFrom xs 1 = bytesArraySum xs := by
  rw [bytesArraySum_eq_from_zero]
  conv => rhs; rw [bytesArraySumFrom]
  simp only [h, ↓reduceDIte]

def asciiEqIgnoreCaseAuxWithSteps (a b : ByteArray) (i : Nat) : Nat → Bool × Nat
  | 0 => (true, 0)
  | k + 1 =>
    if h : i < a.size then
      if h2 : i < b.size then
        if asciiLower a[i] == asciiLower b[i] then
          let (res, st) := asciiEqIgnoreCaseAuxWithSteps a b (i + 1) k
          (res, st + 1)
        else
          (false, 1)
      else
        (false, 1)
    else
      (true, 1)

def asciiEqIgnoreCaseWithSteps (a b : ByteArray) : Bool × Nat :=
  if a.size == b.size then
    let (res, st) := asciiEqIgnoreCaseAuxWithSteps a b 0 a.size
    (res, st + 1)
  else
    (false, 1)

def findFirstNotSpaceWithSteps (bs : ByteArray) (i : Nat) : Nat × Nat :=
  if h : i < bs.size then
    if isSpaceByte bs[i] then
      let (res, st) := findFirstNotSpaceWithSteps bs (i + 1)
      (res, st + 1)
    else
      (i, 1)
  else
    (bs.size, 1)
termination_by bs.size - i

def findLastNotSpaceWithSteps (bs : ByteArray) (i : Nat) : Nat × Nat :=
  match i with
  | 0 => (0, 1)
  | k + 1 =>
    if h : k < bs.size then
      if isSpaceByte bs[k] then
        let (res, st) := findLastNotSpaceWithSteps bs k
        (res, st + 1)
      else
        (k + 1, 1)
    else
      let (res, st) := findLastNotSpaceWithSteps bs k
      (res, st + 1)

def trimBytesWithSteps (bs : ByteArray) : ByteArray × Nat :=
  let (lo, stLo) := findFirstNotSpaceWithSteps bs 0
  if lo ≥ bs.size then
    (ByteArray.empty, stLo)
  else
    let (hi, stHi) := findLastNotSpaceWithSteps bs bs.size
    (bs.extract lo hi, stLo + stHi)

def findByteAuxWithSteps (bs : ByteArray) (c : UInt8) (i : Nat) : Option Nat × Nat :=
  if h : i < bs.size then
    if bs[i] == c then
      (some i, 1)
    else
      let (res, st) := findByteAuxWithSteps bs c (i + 1)
      (res, st + 1)
  else
    (none, 1)
termination_by bs.size - i

def findByteWithSteps (bs : ByteArray) (c : UInt8) : Option Nat × Nat :=
  findByteAuxWithSteps bs c 0

def anyByteAuxWithSteps (bs : ByteArray) (p : UInt8 → Bool) (i : Nat) : Bool × Nat :=
  if h : i < bs.size then
    if p bs[i] then
      (true, 1)
    else
      let (res, st) := anyByteAuxWithSteps bs p (i + 1)
      (res, st + 1)
  else
    (false, 1)
termination_by bs.size - i

def anyByteWithSteps (bs : ByteArray) (p : UInt8 → Bool) : Bool × Nat :=
  anyByteAuxWithSteps bs p 0

def splitByteAuxWithSteps (bs : ByteArray) (sep : UInt8) (start i : Nat) (acc : Array ByteArray) :
    Array ByteArray × Nat :=
  if h : i < bs.size then
    if bs[i] == sep then
      let (res, st) := splitByteAuxWithSteps bs sep (i + 1) (i + 1) (acc.push (bs.extract start i))
      (res, st + 1)
    else
      let (res, st) := splitByteAuxWithSteps bs sep start (i + 1) acc
      (res, st + 1)
  else
    (acc.push (bs.extract start bs.size), 1)
termination_by bs.size - i

def splitByteWithSteps (bs : ByteArray) (sep : UInt8) : Array ByteArray × Nat :=
  splitByteAuxWithSteps bs sep 0 0 #[]

def parseDecAuxWithSteps (bs : ByteArray) (i acc : Nat) : Option Nat × Nat :=
  if h : i < bs.size then
    let b := bs[i]
    if 48 ≤ b && b ≤ 57 then
      let acc' := acc * 10 + (b.toNat - 48)
      if acc' > u64Max then
        (none, 1)
      else
        let (res, st) := parseDecAuxWithSteps bs (i + 1) acc'
        (res, st + 1)
    else
      (none, 1)
  else
    (some acc, 1)
termination_by bs.size - i

def parseUint64DecWithSteps (bs : ByteArray) : Option Nat × Nat :=
  if bs.size == 0 then (none, 1) else parseDecAuxWithSteps bs 0 0

def parseHexAuxWithSteps (bs : ByteArray) (i acc : Nat) : Option Nat × Nat :=
  if h : i < bs.size then
    match hexVal bs[i] with
    | none => (none, 1)
    | some d =>
      let acc' := acc * 16 + d
      if acc' > u64Max then
        (none, 1)
      else
        let (res, st) := parseHexAuxWithSteps bs (i + 1) acc'
        (res, st + 1)
  else
    (some acc, 1)
termination_by bs.size - i

def parseUint64HexWithSteps (bs : ByteArray) : Option Nat × Nat :=
  if bs.size == 0 then (none, 1) else parseHexAuxWithSteps bs 0 0

def findFirstHeaderAuxWithSteps (hdrs : Array Header) (key : ByteArray) (i : Nat) :
    Option ByteArray × Nat :=
  if h : i < hdrs.size then
    let (eq, stEq) := asciiEqIgnoreCaseWithSteps key hdrs[i].key
    if eq then
      (some hdrs[i].val, stEq)
    else
      let (res, stRest) := findFirstHeaderAuxWithSteps hdrs key (i + 1)
      (res, stEq + stRest)
  else
    (none, 1)
termination_by hdrs.size - i

def findFirstHeaderWithSteps (hdrs : Array Header) (key : ByteArray) : Option ByteArray × Nat :=
  findFirstHeaderAuxWithSteps hdrs key 0

def findAllHeadersWithSteps (hdrs : Array Header) (key : ByteArray) : Array ByteArray × Nat :=
  hdrs.foldl (fun p h =>
    (if (asciiEqIgnoreCaseWithSteps key h.key).1 then p.1.push h.val else p.1,
     p.2 + (asciiEqIgnoreCaseWithSteps key h.key).2)) (#[], 0)

def allEqualBytesAuxWithSteps (xs : Array ByteArray) (first : ByteArray) (i : Nat) : Bool × Nat :=
  if h : i < xs.size then
    let stCmp := if xs[i].size == first.size then xs[i].size + 1 else 1
    if xs[i] == first then
      let (res, stRest) := allEqualBytesAuxWithSteps xs first (i + 1)
      (res, stCmp + stRest)
    else
      (false, stCmp)
  else
    (true, 1)
termination_by xs.size - i

def classifyFramingWithSteps (mode : Mode) (hdrs : Array Header) : Framing × Nat :=
  let (te, stTe) := findAllHeadersWithSteps hdrs teKeyBytes
  match mode with
  | .coreCompat =>
    if h : 0 < te.size then
      let (isCh, stCh) := asciiEqIgnoreCaseWithSteps te[0] chunkedBytes
      (if isCh then .chunked else .contentLength, stTe + stCh)
    else
      (.contentLength, stTe)
  | .strictRfc =>
    let (cl, stCl) := findAllHeadersWithSteps hdrs clKeyBytes
    if h : 0 < te.size then
      if cl.size > 0 then
        (.framingError, stTe + stCl)
      else if te.size == 1 then
        let (isCh, stCh) := asciiEqIgnoreCaseWithSteps te[0] chunkedBytes
        (if isCh then .chunked else .framingError, stTe + stCl + stCh)
      else
        (.framingError, stTe + stCl)
    else
      (.contentLength, stTe + stCl)

def buildReplyWithSteps (req : Request) (preHdrs : Array Header) (status : Nat) (replyBody : ByteArray) :
    (Bool × ByteArray) × Nat :=
  let (connHdr, stConn) := findFirstHeaderWithSteps req.headers connKeyBytes
  let stKa :=
    if req.version.major == 1 && req.version.minor == 0 then
      match connHdr with
      | some v => (asciiEqIgnoreCaseWithSteps v keepAliveBytes).2
      | none => 0
    else
      0
  let stClose :=
    match connHdr with
    | some v => (asciiEqIgnoreCaseWithSteps v closeBytes).2
    | none => 0
  (buildReply req preHdrs status replyBody, stConn + stKa + stClose + 1)

def failConnWithSteps (st : ConnState) (req : Request) (status : Nat) : ConnState × Nat :=
  let ((ka, wire), stRep) := buildReplyWithSteps req #[⟨strBytes "Cache-Control", strBytes "no-store"⟩] status ByteArray.empty
  ({ lineBuf := ByteArray.empty
     curReq := { req with phase := .error }
     disconnect := true
     keepAlive := ka
     completed := st.completed
     error := some ⟨status, req.version, ka⟩
     sentWire := st.sentWire ++ wire }, stRep)

def completeRequestWithSteps (st : ConnState) (req : Request) : ConnState × Nat :=
  let (preHdrs, status, replyBody) := chooseReplySpec req
  let ((ka, wire), stRep) := buildReplyWithSteps req preHdrs status replyBody
  let comp : CompletedRequest :=
    { method := req.method
      target := req.target
      version := req.version
      headers := req.headers
      body := req.body
      replyStatus := status
      replyKeepAlive := ka }
  ({ lineBuf := ByteArray.empty
     curReq := {}
     disconnect := !ka
     keepAlive := ka
     completed := st.completed.push comp
     error := st.error
     sentWire := st.sentWire ++ wire }, stRep)

def finishHeadersWithSteps (mode : Mode) (st : ConnState) (req : Request) : ConnState × Nat :=
  let (fr, stFr) := classifyFramingWithSteps mode req.headers
  match fr with
  | .framingError =>
    let (res, stFail) := failConnWithSteps st req 400
    (res, stFr + stFail + 1)
  | .chunked =>
    ({ st with lineBuf := ByteArray.empty, curReq := { req with phase := .chunkSize } }, stFr + 1)
  | .contentLength =>
    let (clVals, stCl) := findAllHeadersWithSteps req.headers clKeyBytes
    if h : 0 < clVals.size then
      let first := clVals[0]
      let (allEq, stEq) := allEqualBytesAuxWithSteps clVals first 1
      if !allEq then
        let (res, stFail) := failConnWithSteps st req 400
        (res, stFr + stCl + stEq + stFail + 1)
      else
        let (clOpt, stDec) := parseUint64DecWithSteps first
        match clOpt with
        | none =>
          let (res, stFail) := failConnWithSteps st req 400
          (res, stFr + stCl + stEq + stDec + stFail + 1)
        | some cl =>
          if cl > maxBodySize then
            let (res, stFail) := failConnWithSteps st req 413
            (res, stFr + stCl + stEq + stDec + stFail + 1)
          else if cl == 0 then
            let (res, stComp) := completeRequestWithSteps st req
            (res, stFr + stCl + stEq + stDec + stComp + 1)
          else
            ({ st with lineBuf := ByteArray.empty, curReq := { req with phase := .clBody cl } },
              stFr + stCl + stEq + stDec + 1)
    else
      let (res, stComp) := completeRequestWithSteps st req
      (res, stFr + stCl + stComp + 1)

def processHeaderLineWithSteps (mode : Mode) (st : ConnState) (req : Request)
    (line : ByteArray) (rawLen : Nat) (write : Bool) : ConnState × Nat :=
  let consumed' := req.hdrConsumed + rawLen
  if consumed' > maxHeadersSize then
    let (res, stFail) := failConnWithSteps st req 400
    (res, stFail + 1)
  else if line.size == 0 then
    let req' := { req with hdrConsumed := consumed' }
    if write then
      let (res, stFin) := finishHeadersWithSteps mode st req'
      (res, stFin + 1)
    else
      let (res, stComp) := completeRequestWithSteps st req'
      (res, stComp + 1)
  else
    let (hasBad, stBad) := anyByteWithSteps line (fun c => c == 0x0d || c == 0x0a || c == 0x00)
    if hasBad then
      let (res, stFail) := failConnWithSteps st req 400
      (res, stBad + stFail + 1)
    else
      let (colonOpt, stCol) := findByteWithSteps line 0x3a
      match colonOpt with
      | none =>
        let (res, stFail) := failConnWithSteps st req 400
        (res, stBad + stCol + stFail + 1)
      | some colonPos =>
        let key := line.extract 0 colonPos
        let (keyHasSp, stKey) := anyByteWithSteps key isSpaceByte
        if keyHasSp || key.size == 0 then
          let (res, stFail) := failConnWithSteps st req 400
          (res, stBad + stCol + stKey + stFail + 1)
        else
          let (val, stVal) := trimBytesWithSteps (line.extract (colonPos + 1) line.size)
          let hdrs' := if write then req.headers.push ⟨key, val⟩ else req.headers
          ({ st with lineBuf := ByteArray.empty, curReq := { req with headers := hdrs', hdrConsumed := consumed' } },
            stBad + stCol + stKey + stVal + 1)

def processControlLineWithSteps (st : ConnState) (line : ByteArray) : ConnState × Nat :=
  let req := st.curReq
  if line.size < minRequestLineLen then
    let (res, stFail) := failConnWithSteps st req 400
    (res, stFail + 1)
  else
    let (hasNul, stNul) := anyByteWithSteps line (fun c => c == 0x00)
    if hasNul then
      let (res, stFail) := failConnWithSteps st req 400
      (res, stNul + stFail + 1)
    else
      let (parts, stSplit) := splitByteWithSteps line 0x20
      if h : parts.size = 3 then
        match parseVersion parts[2] with
        | none =>
          let (res, stFail) := failConnWithSteps st req 400
          (res, stNul + stSplit + stFail + 1)
        | some ver =>
          let req' :=
            { req with
              method := parseMethod parts[0]
              target := parts[1]
              version := ver
              phase := .needsHeaders }
          ({ st with lineBuf := ByteArray.empty, curReq := req' }, stNul + stSplit + 1)
      else
        let (res, stFail) := failConnWithSteps st req 400
        (res, stNul + stSplit + stFail + 1)

def processChunkSizeLineWithSteps (st : ConnState) (line : ByteArray) : ConnState × Nat :=
  let req := st.curReq
  let (semiOpt, stSemi) := findByteWithSteps line 0x3b
  let noExt :=
    match semiOpt with
    | some p => line.extract 0 p
    | none => line
  let (trimmed, stTrim) := trimBytesWithSteps noExt
  let (szOpt, stHex) := parseUint64HexWithSteps trimmed
  match szOpt with
  | none =>
    let (res, stFail) := failConnWithSteps st req 400
    (res, stSemi + stTrim + stHex + stFail + 1)
  | some sz =>
    if req.body.size > maxBodySize || sz > maxBodySize - req.body.size then
      let (res, stFail) := failConnWithSteps st req 413
      (res, stSemi + stTrim + stHex + stFail + 1)
    else if sz == 0 then
      ({ st with lineBuf := ByteArray.empty, curReq := { req with phase := .trailers } },
        stSemi + stTrim + stHex + 1)
    else
      ({ st with lineBuf := ByteArray.empty, curReq := { req with phase := .chunkData sz 0 } },
        stSemi + stTrim + stHex + 1)

def stepLineByteWithSteps (st : ConnState) (b : UInt8)
    (onLine : ConnState → ByteArray → Nat → ConnState × Nat) : ConnState × Nat :=
  if b == 0x0a then
    let rawLen := st.lineBuf.size + 1
    let line := stripTrailingCR st.lineBuf
    let (res, stLine) := onLine st line rawLen
    (res, stLine + 1)
  else
    let lb := st.lineBuf.push b
    if lb.size > maxHeadersSize then
      let (res, stFail) := failConnWithSteps st st.curReq 400
      (res, stFail + 1)
    else
      ({ st with lineBuf := lb }, 1)

def stepByteWithSteps (mode : Mode) (st : ConnState) (b : UInt8) : ConnState × Nat :=
  if st.disconnect then
    (st, 1)
  else
    match st.curReq.phase with
    | .init =>
      stepLineByteWithSteps st b (fun s line _ => processControlLineWithSteps s line)
    | .needsHeaders =>
      stepLineByteWithSteps st b (fun s line rawLen => processHeaderLineWithSteps mode s s.curReq line rawLen true)
    | .clBody expected =>
      let body' := st.curReq.body.push b
      let req' := { st.curReq with body := body' }
      if body'.size == expected then
        let (res, stComp) := completeRequestWithSteps st req'
        (res, stComp + 1)
      else
        ({ st with curReq := req' }, 1)
    | .chunkSize =>
      stepLineByteWithSteps st b (fun s line _ => processChunkSizeLineWithSteps s line)
    | .chunkData sz read =>
      let body' := st.curReq.body.push b
      let read' := read + 1
      let phase' := if read' == sz then Phase.chunkCrlf else Phase.chunkData sz read'
      ({ st with curReq := { st.curReq with body := body', phase := phase' } }, 1)
    | .chunkCrlf =>
      stepLineByteWithSteps st b (fun s line _ =>
        if line.size != 0 then
          let (res, stFail) := failConnWithSteps s s.curReq 400
          (res, stFail + 1)
        else
          ({ s with lineBuf := ByteArray.empty, curReq := { s.curReq with phase := .chunkSize } }, 1))
    | .trailers =>
      stepLineByteWithSteps st b (fun s line rawLen => processHeaderLineWithSteps mode s s.curReq line rawLen false)
    | .error =>
      (st, 1)

def feedBytesWithSteps (mode : Mode) (st : ConnState) (bs : ByteArray) : ConnState × Nat :=
  bs.data.foldl (fun p b =>
    ((stepByteWithSteps mode p.1 b).1, p.2 + (stepByteWithSteps mode p.1 b).2)) (st, 0)

def feedChunksWithSteps (mode : Mode) (st : ConnState) (chunks : List ByteArray) : ConnState × Nat :=
  chunks.foldl (fun p c =>
    ((feedBytesWithSteps mode p.1 c).1, p.2 + (feedBytesWithSteps mode p.1 c).2)) (st, 0)

theorem asciiEqIgnoreCaseAuxWithSteps_spec (a b : ByteArray) (i k : Nat) :
    (asciiEqIgnoreCaseAuxWithSteps a b i k).1 = asciiEqIgnoreCaseAux a b i k ∧
    (asciiEqIgnoreCaseAuxWithSteps a b i k).2 ≤ k := by
  induction k generalizing i with
  | zero => simp [asciiEqIgnoreCaseAuxWithSteps, asciiEqIgnoreCaseAux]
  | succ k ih =>
    simp only [asciiEqIgnoreCaseAuxWithSteps, asciiEqIgnoreCaseAux]
    split
    · split
      · split
        · have ⟨heq, hle⟩ := ih (i + 1)
          exact ⟨heq, by omega⟩
        · exact ⟨rfl, by omega⟩
      · exact ⟨rfl, by omega⟩
    · exact ⟨rfl, by omega⟩

theorem asciiEqIgnoreCaseWithSteps_spec (a b : ByteArray) :
    (asciiEqIgnoreCaseWithSteps a b).1 = asciiEqIgnoreCase a b ∧
    (asciiEqIgnoreCaseWithSteps a b).2 ≤ a.size + 1 ∧
    (asciiEqIgnoreCaseWithSteps a b).2 ≤ b.size + 1 := by
  unfold asciiEqIgnoreCaseWithSteps asciiEqIgnoreCase
  by_cases hsz : a.size = b.size
  · simp only [beq_iff_eq, hsz, ↓reduceIte]
    have ⟨heq, hle⟩ := asciiEqIgnoreCaseAuxWithSteps_spec a b 0 b.size
    exact ⟨heq, by omega, by omega⟩
  · simp only [beq_iff_eq, hsz, ↓reduceIte]
    exact ⟨trivial, by omega, by omega⟩

theorem findFirstNotSpaceWithSteps_spec (bs : ByteArray) (i : Nat) :
    (findFirstNotSpaceWithSteps bs i).1 = findFirstNotSpace bs i ∧
    (findFirstNotSpaceWithSteps bs i).2 ≤ bs.size - i + 1 := by
  induction hn : bs.size - i using Nat.strongRecOn generalizing i with
  | ind n ih =>
    unfold findFirstNotSpaceWithSteps findFirstNotSpace
    by_cases hlt : i < bs.size
    · simp only [hlt, ↓reduceDIte]
      split
      · have ⟨heq, hle⟩ := ih (bs.size - (i + 1)) (by omega) (i + 1) rfl
        exact ⟨heq, by omega⟩
      · exact ⟨rfl, by omega⟩
    · simp only [hlt, ↓reduceDIte]
      exact ⟨trivial, by omega⟩

theorem findLastNotSpaceWithSteps_spec (bs : ByteArray) (i : Nat) :
    (findLastNotSpaceWithSteps bs i).1 = findLastNotSpace bs i ∧
    (findLastNotSpaceWithSteps bs i).2 ≤ i + 1 := by
  induction i with
  | zero => simp [findLastNotSpaceWithSteps, findLastNotSpace]
  | succ k ih =>
    simp only [findLastNotSpaceWithSteps, findLastNotSpace]
    split
    · split
      · exact ⟨ih.1, by omega⟩
      · exact ⟨rfl, by omega⟩
    · exact ⟨ih.1, by omega⟩

theorem trimBytesWithSteps_spec (bs : ByteArray) :
    (trimBytesWithSteps bs).1 = trimBytes bs ∧
    (trimBytesWithSteps bs).1.size ≤ bs.size ∧
    (trimBytesWithSteps bs).2 ≤ 2 * bs.size + 2 := by
  unfold trimBytesWithSteps trimBytes
  have ⟨hloEq, hloSt⟩ := findFirstNotSpaceWithSteps_spec bs 0
  rcases hlo : findFirstNotSpaceWithSteps bs 0 with ⟨lo, stLo⟩
  rw [hlo] at hloEq hloSt
  dsimp only at hloEq hloSt ⊢
  rw [← hloEq]
  by_cases hge : lo ≥ bs.size
  · simp only [hge, ↓reduceIte, ByteArray.size_empty]
    exact ⟨trivial, by omega, by omega⟩
  · simp only [hge, ↓reduceIte]
    have ⟨hhiEq, hhiSt⟩ := findLastNotSpaceWithSteps_spec bs bs.size
    rcases hhi : findLastNotSpaceWithSteps bs bs.size with ⟨hi, stHi⟩
    rw [hhi] at hhiEq hhiSt
    dsimp only at hhiEq hhiSt ⊢
    rw [← hhiEq]
    exact ⟨rfl, extract_size_le bs lo hi, by omega⟩

theorem findByteAuxWithSteps_spec (bs : ByteArray) (c : UInt8) (i : Nat) :
    (findByteAuxWithSteps bs c i).1 = findByteAux bs c i ∧
    (findByteAuxWithSteps bs c i).2 ≤ bs.size - i + 1 ∧
    (∀ p, findByteAux bs c i = some p → p < bs.size) := by
  induction hn : bs.size - i using Nat.strongRecOn generalizing i with
  | ind n ih =>
    unfold findByteAuxWithSteps findByteAux
    by_cases hlt : i < bs.size
    · simp only [hlt, ↓reduceDIte]
      split
      · refine ⟨rfl, by omega, fun p hp => ?_⟩
        cases hp
        exact hlt
      · have ⟨heq, hle, hltP⟩ := ih (bs.size - (i + 1)) (by omega) (i + 1) rfl
        exact ⟨heq, by omega, hltP⟩
    · simp only [hlt, ↓reduceDIte]
      exact ⟨trivial, by omega, fun _ hp => by cases hp⟩

theorem findByteWithSteps_spec (bs : ByteArray) (c : UInt8) :
    (findByteWithSteps bs c).1 = findByte bs c ∧
    (findByteWithSteps bs c).2 ≤ bs.size + 1 ∧
    (∀ p, findByte bs c = some p → p < bs.size) := by
  unfold findByteWithSteps findByte
  have ⟨heq, hle, hlt⟩ := findByteAuxWithSteps_spec bs c 0
  exact ⟨heq, by omega, hlt⟩

theorem anyByteAuxWithSteps_spec (bs : ByteArray) (p : UInt8 → Bool) (i : Nat) :
    (anyByteAuxWithSteps bs p i).1 = anyByteAux bs p i ∧
    (anyByteAuxWithSteps bs p i).2 ≤ bs.size - i + 1 := by
  induction hn : bs.size - i using Nat.strongRecOn generalizing i with
  | ind n ih =>
    unfold anyByteAuxWithSteps anyByteAux
    by_cases hlt : i < bs.size
    · simp only [hlt, ↓reduceDIte]
      split
      · exact ⟨rfl, by omega⟩
      · have ⟨heq, hle⟩ := ih (bs.size - (i + 1)) (by omega) (i + 1) rfl
        exact ⟨heq, by omega⟩
    · simp only [hlt, ↓reduceDIte]
      exact ⟨trivial, by omega⟩

theorem anyByteWithSteps_spec (bs : ByteArray) (p : UInt8 → Bool) :
    (anyByteWithSteps bs p).1 = anyByte bs p ∧
    (anyByteWithSteps bs p).2 ≤ bs.size + 1 := by
  unfold anyByteWithSteps anyByte
  have ⟨heq, hle⟩ := anyByteAuxWithSteps_spec bs p 0
  exact ⟨heq, by omega⟩

theorem splitByteAuxWithSteps_spec (bs : ByteArray) (sep : UInt8) (start i : Nat) (acc : Array ByteArray)
    (hacc : ∀ elem ∈ acc, elem.size ≤ bs.size) :
    (splitByteAuxWithSteps bs sep start i acc).1 = splitByteAux bs sep start i acc ∧
    (splitByteAuxWithSteps bs sep start i acc).2 ≤ bs.size - i + 1 ∧
    (∀ elem ∈ splitByteAux bs sep start i acc, elem.size ≤ bs.size) := by
  induction hn : bs.size - i using Nat.strongRecOn generalizing start i acc with
  | ind n ih =>
    unfold splitByteAuxWithSteps splitByteAux
    by_cases hlt : i < bs.size
    · simp only [hlt, ↓reduceDIte]
      split
      · have hacc' : ∀ elem ∈ acc.push (bs.extract start i), elem.size ≤ bs.size := by
          intro elem helem
          rw [Array.mem_push] at helem
          rcases helem with h1 | rfl
          · exact hacc elem h1
          · exact extract_size_le bs start i
        have ⟨heq, hle, hmem⟩ := ih (bs.size - (i + 1)) (by omega) (i + 1) (i + 1) (acc.push (bs.extract start i)) hacc' rfl
        exact ⟨heq, by omega, hmem⟩
      · have ⟨heq, hle, hmem⟩ := ih (bs.size - (i + 1)) (by omega) start (i + 1) acc hacc rfl
        exact ⟨heq, by omega, hmem⟩
    · simp only [hlt, ↓reduceDIte]
      refine ⟨trivial, by omega, ?_⟩
      intro elem helem
      rw [Array.mem_push] at helem
      rcases helem with h1 | rfl
      · exact hacc elem h1
      · exact extract_size_le bs start bs.size

theorem splitByteWithSteps_spec (bs : ByteArray) (sep : UInt8) :
    (splitByteWithSteps bs sep).1 = splitByte bs sep ∧
    (splitByteWithSteps bs sep).2 ≤ bs.size + 1 ∧
    (∀ elem ∈ splitByte bs sep, elem.size ≤ bs.size) := by
  unfold splitByteWithSteps splitByte
  have ⟨heq, hle, hmem⟩ := splitByteAuxWithSteps_spec bs sep 0 0 #[] (by intro _ h; simp at h)
  exact ⟨heq, by omega, hmem⟩

theorem parseDecAuxWithSteps_spec (bs : ByteArray) (i acc : Nat) :
    (parseDecAuxWithSteps bs i acc).1 = parseDecAux bs i acc ∧
    (parseDecAuxWithSteps bs i acc).2 ≤ bs.size - i + 1 := by
  induction hn : bs.size - i using Nat.strongRecOn generalizing i acc with
  | ind n ih =>
    unfold parseDecAuxWithSteps parseDecAux
    by_cases hlt : i < bs.size
    · simp only [hlt, ↓reduceDIte]
      split
      · split
        · exact ⟨rfl, by omega⟩
        · have ⟨heq, hle⟩ := ih (bs.size - (i + 1)) (by omega) (i + 1) (acc * 10 + (bs[i].toNat - 48)) rfl
          exact ⟨heq, by omega⟩
      · exact ⟨rfl, by omega⟩
    · simp only [hlt, ↓reduceDIte]
      exact ⟨trivial, by omega⟩

theorem parseUint64DecWithSteps_spec (bs : ByteArray) :
    (parseUint64DecWithSteps bs).1 = parseUint64Dec bs ∧
    (parseUint64DecWithSteps bs).2 ≤ bs.size + 1 := by
  unfold parseUint64DecWithSteps parseUint64Dec
  split
  · exact ⟨rfl, by omega⟩
  · have ⟨heq, hle⟩ := parseDecAuxWithSteps_spec bs 0 0
    exact ⟨heq, by omega⟩

theorem parseHexAuxWithSteps_spec (bs : ByteArray) (i acc : Nat) :
    (parseHexAuxWithSteps bs i acc).1 = parseHexAux bs i acc ∧
    (parseHexAuxWithSteps bs i acc).2 ≤ bs.size - i + 1 := by
  induction hn : bs.size - i using Nat.strongRecOn generalizing i acc with
  | ind n ih =>
    unfold parseHexAuxWithSteps parseHexAux
    by_cases hlt : i < bs.size
    · simp only [hlt, ↓reduceDIte]
      cases hexVal bs[i] with
      | none =>
        dsimp only
        exact ⟨rfl, by omega⟩
      | some d =>
        dsimp only
        split
        · exact ⟨rfl, by omega⟩
        · have ⟨heq, hle⟩ := ih (bs.size - (i + 1)) (by omega) (i + 1) (acc * 16 + d) rfl
          exact ⟨heq, by omega⟩
    · simp only [hlt, ↓reduceDIte]
      exact ⟨trivial, by omega⟩

theorem parseUint64HexWithSteps_spec (bs : ByteArray) :
    (parseUint64HexWithSteps bs).1 = parseUint64Hex bs ∧
    (parseUint64HexWithSteps bs).2 ≤ bs.size + 1 := by
  unfold parseUint64HexWithSteps parseUint64Hex
  split
  · exact ⟨rfl, by omega⟩
  · have ⟨heq, hle⟩ := parseHexAuxWithSteps_spec bs 0 0
    exact ⟨heq, by omega⟩

private def headersByteSumFrom (hdrs : Array Header) (i : Nat) : Nat :=
  if h : i < hdrs.size then
    hdrs[i].key.size + hdrs[i].val.size + headersByteSumFrom hdrs (i + 1)
  else
    0
termination_by hdrs.size - i

private theorem headersByteSumFrom_eq_drop (hdrs : Array Header) (i : Nat) :
    headersByteSumFrom hdrs i =
      (hdrs.toList.drop i).foldl (fun acc h => acc + h.key.size + h.val.size) 0 := by
  induction hn : hdrs.size - i using Nat.strongRecOn generalizing i with
  | ind n ih =>
    unfold headersByteSumFrom
    by_cases hlt : i < hdrs.size
    · simp only [hlt, ↓reduceDIte]
      have hlen : i < hdrs.toList.length := by simpa using hlt
      have hdrop : hdrs.toList.drop i = hdrs[i] :: hdrs.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons hlen]
        rfl
      rw [hdrop, List.foldl_cons]
      have hshift : ∀ (ls : List Header) (init : Nat),
          ls.foldl (fun acc h => acc + h.key.size + h.val.size) init =
            init + ls.foldl (fun acc h => acc + h.key.size + h.val.size) 0 := by
        intro ls
        induction ls with
        | nil => intro init; simp
        | cons x xs ihs =>
          intro init
          simp only [List.foldl]
          rw [ihs (init + x.key.size + x.val.size), ihs (0 + x.key.size + x.val.size)]
          omega
      rw [hshift]
      have hrec := ih (hdrs.size - (i + 1)) (by omega) (i + 1) rfl
      rw [hrec]
      omega
    · simp only [hlt, ↓reduceDIte]
      have hge : hdrs.toList.length ≤ i := by simpa using Nat.le_of_not_lt hlt
      rw [List.drop_eq_nil_of_le hge]
      rfl

private theorem headersByteSum_eq_from_zero (hdrs : Array Header) :
    headersByteSum hdrs = headersByteSumFrom hdrs 0 := by
  rw [headersByteSumFrom_eq_drop, List.drop_zero]
  unfold headersByteSum
  rw [← Array.foldl_toList]

theorem findFirstHeaderAuxWithSteps_spec (hdrs : Array Header) (key : ByteArray) (i : Nat) :
    (findFirstHeaderAuxWithSteps hdrs key i).1 = findFirstHeaderAux hdrs key i ∧
    (findFirstHeaderAuxWithSteps hdrs key i).2 ≤ headersByteSumFrom hdrs i + (hdrs.size - i) + 1 := by
  induction hn : hdrs.size - i using Nat.strongRecOn generalizing i with
  | ind n ih =>
    unfold findFirstHeaderAuxWithSteps findFirstHeaderAux
    by_cases hlt : i < hdrs.size
    · simp only [hlt, ↓reduceDIte]
      have ⟨heq, _, hleB⟩ := asciiEqIgnoreCaseWithSteps_spec key hdrs[i].key
      rcases ha : asciiEqIgnoreCaseWithSteps key hdrs[i].key with ⟨eq, stEq⟩
      rw [ha] at heq hleB
      dsimp only at heq hleB ⊢
      rw [← heq]
      have hsum : headersByteSumFrom hdrs i =
          hdrs[i].key.size + hdrs[i].val.size + headersByteSumFrom hdrs (i + 1) := by
        rw [headersByteSumFrom]
        simp only [hlt, ↓reduceDIte]
      cases eq with
      | true =>
        simp only [↓reduceIte]
        exact ⟨trivial, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hreq, hrle⟩ := ih (hdrs.size - (i + 1)) (by omega) (i + 1) rfl
        exact ⟨hreq, by omega⟩
    · simp only [hlt, ↓reduceDIte]
      exact ⟨trivial, by omega⟩

theorem findFirstHeaderWithSteps_spec (hdrs : Array Header) (key : ByteArray) :
    (findFirstHeaderWithSteps hdrs key).1 = findFirstHeader hdrs key ∧
    (findFirstHeaderWithSteps hdrs key).2 ≤ headersByteSum hdrs + hdrs.size + 1 := by
  unfold findFirstHeaderWithSteps findFirstHeader
  have ⟨heq, hle⟩ := findFirstHeaderAuxWithSteps_spec hdrs key 0
  rw [← headersByteSum_eq_from_zero] at hle
  exact ⟨heq, by omega⟩

theorem findAllHeadersWithSteps_spec (hdrs : Array Header) (key : ByteArray) :
    (findAllHeadersWithSteps hdrs key).1 = findAllHeaders hdrs key ∧
    (findAllHeadersWithSteps hdrs key).2 ≤ headersByteSum hdrs + hdrs.size ∧
    (findAllHeaders hdrs key).size ≤ hdrs.size ∧
    bytesArraySum (findAllHeaders hdrs key) ≤ headersByteSum hdrs := by
  unfold findAllHeadersWithSteps findAllHeaders headersByteSum
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList]
  have aux : ∀ (ls : List Header) (acc : Array ByteArray) (st bsum : Nat),
      let rS := ls.foldl (fun p h =>
        (if (asciiEqIgnoreCaseWithSteps key h.key).1 then p.1.push h.val else p.1,
         p.2 + (asciiEqIgnoreCaseWithSteps key h.key).2)) (acc, st)
      let rE := ls.foldl (fun a h => if asciiEqIgnoreCase key h.key then a.push h.val else a) acc
      let bEnd := ls.foldl (fun s h => s + h.key.size + h.val.size) bsum
      rS.1 = rE ∧
      rS.2 + bsum ≤ st + bEnd + ls.length ∧
      rE.size ≤ acc.size + ls.length ∧
      bytesArraySum rE + bsum ≤ bytesArraySum acc + bEnd := by
    intro ls
    induction ls with
    | nil =>
      intro acc st bsum
      simp only [List.foldl, List.length_nil]
      exact ⟨trivial, by omega, by omega, by omega⟩
    | cons h rest ih =>
      intro acc st bsum
      simp only [List.foldl, List.length_cons]
      have ⟨heq, _, hleB⟩ := asciiEqIgnoreCaseWithSteps_spec key h.key
      rw [← heq]
      cases hEq : (asciiEqIgnoreCaseWithSteps key h.key).1 with
      | true =>
        simp only [↓reduceIte]
        have ⟨h1, h2, h3, h4⟩ := ih (acc.push h.val) (st + (asciiEqIgnoreCaseWithSteps key h.key).2) (bsum + h.key.size + h.val.size)
        have hpushSum : bytesArraySum (acc.push h.val) = bytesArraySum acc + h.val.size := by
          unfold bytesArraySum
          rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append]
          simp [List.foldl]
        have hpushSz : (acc.push h.val).size = acc.size + 1 := Array.size_push ..
        exact ⟨h1, by omega, by omega, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨h1, h2, h3, h4⟩ := ih acc (st + (asciiEqIgnoreCaseWithSteps key h.key).2) (bsum + h.key.size + h.val.size)
        exact ⟨h1, by omega, by omega, by omega⟩
  have ⟨h1, h2, h3, h4⟩ := aux hdrs.toList #[] 0 0
  have hlen : hdrs.toList.length = hdrs.size := by simp
  have hemptySum : bytesArraySum #[] = 0 := rfl
  refine ⟨h1, ?_, ?_, ?_⟩
  · omega
  · simp only [Array.size_empty] at h3; omega
  · omega

theorem allEqualBytesAuxWithSteps_spec (xs : Array ByteArray) (first : ByteArray) (i : Nat) :
    (allEqualBytesAuxWithSteps xs first i).1 = allEqualBytesAux xs first i ∧
    (allEqualBytesAuxWithSteps xs first i).2 ≤ bytesArraySumFrom xs i + (xs.size - i) + 1 := by
  induction hn : xs.size - i using Nat.strongRecOn generalizing i with
  | ind n ih =>
    unfold allEqualBytesAuxWithSteps allEqualBytesAux
    by_cases hlt : i < xs.size
    · simp only [hlt, ↓reduceDIte]
      have hsum : bytesArraySumFrom xs i = xs[i].size + bytesArraySumFrom xs (i + 1) := by
        rw [bytesArraySumFrom]
        simp only [hlt, ↓reduceDIte]
      have hcmp : (if xs[i].size == first.size then xs[i].size + 1 else 1) ≤ xs[i].size + 1 := by
        split <;> omega
      split
      · have ⟨heq, hle⟩ := ih (xs.size - (i + 1)) (by omega) (i + 1) rfl
        exact ⟨heq, by omega⟩
      · exact ⟨rfl, by omega⟩
    · simp only [hlt, ↓reduceDIte]
      exact ⟨trivial, by omega⟩

private theorem chunkedBytes_size : chunkedBytes.size = 7 := by decide
private theorem keepAliveBytes_size : keepAliveBytes.size = 10 := by decide
private theorem closeBytes_size : closeBytes.size = 5 := by decide

theorem classifyFramingWithSteps_spec (mode : Mode) (hdrs : Array Header) :
    (classifyFramingWithSteps mode hdrs).1 = classifyFraming mode hdrs ∧
    (classifyFramingWithSteps mode hdrs).2 ≤ 2 * headersByteSum hdrs + 2 * hdrs.size + 8 := by
  unfold classifyFramingWithSteps classifyFraming
  have ⟨hteEq, hteSt, _, _⟩ := findAllHeadersWithSteps_spec hdrs teKeyBytes
  rcases hte : findAllHeadersWithSteps hdrs teKeyBytes with ⟨te, stTe⟩
  rw [hte] at hteEq hteSt
  dsimp only at hteEq hteSt ⊢
  rw [← hteEq]
  cases mode with
  | coreCompat =>
    dsimp only
    by_cases hpos : 0 < te.size
    · simp only [hpos, ↓reduceDIte]
      have ⟨hchEq, _, hchStB⟩ := asciiEqIgnoreCaseWithSteps_spec te[0] chunkedBytes
      rcases hch : asciiEqIgnoreCaseWithSteps te[0] chunkedBytes with ⟨isCh, stCh⟩
      rw [hch] at hchEq hchStB
      dsimp only at hchEq hchStB ⊢
      rw [← hchEq, chunkedBytes_size] at *
      exact ⟨rfl, by omega⟩
    · simp only [hpos, ↓reduceDIte]
      exact ⟨trivial, by omega⟩
  | strictRfc =>
    dsimp only
    have ⟨hclEq, hclSt, _, _⟩ := findAllHeadersWithSteps_spec hdrs clKeyBytes
    rcases hcl : findAllHeadersWithSteps hdrs clKeyBytes with ⟨cl, stCl⟩
    rw [hcl] at hclEq hclSt
    dsimp only at hclEq hclSt ⊢
    rw [← hclEq]
    by_cases hpos : 0 < te.size
    · simp only [hpos, ↓reduceDIte]
      by_cases hclPos : cl.size > 0
      · simp only [hclPos, ↓reduceIte]
        exact ⟨trivial, by omega⟩
      · simp only [hclPos, ↓reduceIte]
        by_cases hte1 : te.size = 1
        · simp only [Bool.and_eq_true, beq_iff_eq, hte1, true_and, ↓reduceIte]
          have ⟨hchEq, _, hchStB⟩ := asciiEqIgnoreCaseWithSteps_spec te[0] chunkedBytes
          rcases hch : asciiEqIgnoreCaseWithSteps te[0] chunkedBytes with ⟨isCh, stCh⟩
          rw [hch] at hchEq hchStB
          dsimp only at hchEq hchStB ⊢
          rw [← hchEq, chunkedBytes_size] at *
          exact ⟨rfl, by omega⟩
        · simp only [Bool.and_eq_true, beq_iff_eq, hte1, false_and, ↓reduceIte]
          exact ⟨trivial, by omega⟩
    · simp only [hpos, ↓reduceDIte]
      exact ⟨trivial, by omega⟩

theorem buildReplyWithSteps_spec (req : Request) (preHdrs : Array Header) (status : Nat) (replyBody : ByteArray) :
    (buildReplyWithSteps req preHdrs status replyBody).1 = buildReply req preHdrs status replyBody ∧
    (buildReplyWithSteps req preHdrs status replyBody).2 ≤
      headersByteSum req.headers + req.headers.size + REPLY_CONST_STEPS := by
  unfold buildReplyWithSteps REPLY_CONST_STEPS
  have ⟨_, hcSt⟩ := findFirstHeaderWithSteps_spec req.headers connKeyBytes
  rcases hc : findFirstHeaderWithSteps req.headers connKeyBytes with ⟨connHdr, stConn⟩
  rw [hc] at hcSt
  dsimp only at hcSt ⊢
  refine ⟨rfl, ?_⟩
  cases connHdr with
  | none =>
    cases (req.version.major == 1 && req.version.minor == 0) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  | some v =>
    have ⟨_, _, hleK⟩ := asciiEqIgnoreCaseWithSteps_spec v keepAliveBytes
    have ⟨_, _, hleC⟩ := asciiEqIgnoreCaseWithSteps_spec v closeBytes
    rw [keepAliveBytes_size] at hleK
    rw [closeBytes_size] at hleC
    cases (req.version.major == 1 && req.version.minor == 0) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem failConnWithSteps_spec (st : ConnState) (req : Request) (status : Nat) :
    (failConnWithSteps st req status).1 = failConn st req status ∧
    (failConnWithSteps st req status).2 ≤ headersByteSum req.headers + req.headers.size + REPLY_CONST_STEPS := by
  unfold failConnWithSteps failConn
  have ⟨heq, hle⟩ := buildReplyWithSteps_spec req #[⟨strBytes "Cache-Control", strBytes "no-store"⟩] status ByteArray.empty
  rcases hr : buildReplyWithSteps req #[⟨strBytes "Cache-Control", strBytes "no-store"⟩] status ByteArray.empty with ⟨⟨ka, wire⟩, stRep⟩
  rw [hr] at heq hle
  dsimp only at heq hle ⊢
  rw [← heq]
  exact ⟨rfl, hle⟩

theorem completeRequestWithSteps_spec (st : ConnState) (req : Request) :
    (completeRequestWithSteps st req).1 = completeRequest st req ∧
    (completeRequestWithSteps st req).2 ≤ headersByteSum req.headers + req.headers.size + REPLY_CONST_STEPS := by
  unfold completeRequestWithSteps completeRequest
  rcases hch : chooseReplySpec req with ⟨preHdrs, status, replyBody⟩
  dsimp only
  have ⟨heq, hle⟩ := buildReplyWithSteps_spec req preHdrs status replyBody
  rcases hr : buildReplyWithSteps req preHdrs status replyBody with ⟨⟨ka, wire⟩, stRep⟩
  rw [hr] at heq hle
  dsimp only at heq hle ⊢
  rw [← heq]
  exact ⟨rfl, hle⟩

theorem finishHeadersWithSteps_spec (mode : Mode) (st : ConnState) (req : Request) :
    (finishHeadersWithSteps mode st req).1 = finishHeaders mode st req ∧
    (finishHeadersWithSteps mode st req).2 ≤
      FINISH_HEADERS_HDR_SLOPE * (headersByteSum req.headers + req.headers.size) + FINISH_HEADERS_CONST ∧
    ((finishHeaders mode st req).curReq.phase = .chunkSize ∨
     (∃ cl, (finishHeaders mode st req).curReq.phase = .clBody cl) →
     (finishHeadersWithSteps mode st req).2 ≤
       4 * (headersByteSum req.headers + req.headers.size) + 10) := by
  unfold finishHeadersWithSteps finishHeaders FINISH_HEADERS_HDR_SLOPE FINISH_HEADERS_CONST
  have ⟨hfrEq, hfrSt⟩ := classifyFramingWithSteps_spec mode req.headers
  rcases hfr : classifyFramingWithSteps mode req.headers with ⟨fr, stFr⟩
  rw [hfr] at hfrEq hfrSt
  dsimp only at hfrEq hfrSt ⊢
  rw [← hfrEq]
  cases fr with
  | framingError =>
    dsimp only
    have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st req 400
    rcases hf : failConnWithSteps st req 400 with ⟨res, stFail⟩
    rw [hf] at hfEq hfSt
    dsimp only at hfEq hfSt ⊢
    rw [← hfEq]
    unfold REPLY_CONST_STEPS at hfSt
    refine ⟨rfl, by omega, ?_⟩
    intro hph
    rw [hfEq] at hph
    unfold failConn at hph
    cases hph with | inl h1 => cases h1 | inr h2 => rcases h2 with ⟨_, h2⟩; cases h2
  | chunked =>
    dsimp only
    exact ⟨rfl, by omega, fun _ => by omega⟩
  | contentLength =>
    dsimp only
    have ⟨hclEq, hclSt, hclSz, hclSum⟩ := findAllHeadersWithSteps_spec req.headers clKeyBytes
    rcases hcl : findAllHeadersWithSteps req.headers clKeyBytes with ⟨clVals, stCl⟩
    rw [hcl] at hclEq hclSt
    dsimp only at hclEq hclSt ⊢
    rw [← hclEq] at hclSz hclSum ⊢
    by_cases hpos : 0 < clVals.size
    · simp only [hpos, ↓reduceDIte]
      have ⟨heqEq, heqSt⟩ := allEqualBytesAuxWithSteps_spec clVals clVals[0] 1
      rcases heq : allEqualBytesAuxWithSteps clVals clVals[0] 1 with ⟨allEq, stEq⟩
      rw [heq] at heqEq heqSt
      dsimp only at heqEq heqSt ⊢
      rw [← heqEq]
      have hsplit := bytesArraySumFrom_zero_split clVals hpos
      cases allEq with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st req 400
        rcases hf : failConnWithSteps st req 400 with ⟨res, stFail⟩
        rw [hf] at hfEq hfSt
        dsimp only at hfEq hfSt ⊢
        rw [← hfEq]
        unfold REPLY_CONST_STEPS at hfSt
        refine ⟨rfl, by omega, ?_⟩
        intro hph
        rw [hfEq] at hph
        unfold failConn at hph
        cases hph with | inl h1 => cases h1 | inr h2 => rcases h2 with ⟨_, h2⟩; cases h2
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ⟨hdEq, hdSt⟩ := parseUint64DecWithSteps_spec clVals[0]
        rcases hd : parseUint64DecWithSteps clVals[0] with ⟨clOpt, stDec⟩
        rw [hd] at hdEq hdSt
        dsimp only at hdEq hdSt ⊢
        rw [← hdEq]
        cases clOpt with
        | none =>
          dsimp only
          have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st req 400
          rcases hf : failConnWithSteps st req 400 with ⟨res, stFail⟩
          rw [hf] at hfEq hfSt
          dsimp only at hfEq hfSt ⊢
          rw [← hfEq]
          unfold REPLY_CONST_STEPS at hfSt
          refine ⟨rfl, by omega, ?_⟩
          intro hph
          rw [hfEq] at hph
          unfold failConn at hph
          cases hph with | inl h1 => cases h1 | inr h2 => rcases h2 with ⟨_, h2⟩; cases h2
        | some cl =>
          dsimp only
          by_cases hbig : cl > maxBodySize
          · simp only [hbig, ↓reduceIte]
            have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st req 413
            rcases hf : failConnWithSteps st req 413 with ⟨res, stFail⟩
            rw [hf] at hfEq hfSt
            dsimp only at hfEq hfSt ⊢
            rw [← hfEq]
            unfold REPLY_CONST_STEPS at hfSt
            refine ⟨rfl, by omega, ?_⟩
            intro hph
            rw [hfEq] at hph
            unfold failConn at hph
            cases hph with | inl h1 => cases h1 | inr h2 => rcases h2 with ⟨_, h2⟩; cases h2
          · simp only [hbig, ↓reduceIte]
            by_cases hz : cl = 0
            · simp only [beq_iff_eq, hz, ↓reduceIte]
              have ⟨hcEq, hcSt⟩ := completeRequestWithSteps_spec st req
              rcases hc : completeRequestWithSteps st req with ⟨res, stComp⟩
              rw [hc] at hcEq hcSt
              dsimp only at hcEq hcSt ⊢
              rw [← hcEq]
              unfold REPLY_CONST_STEPS at hcSt
              refine ⟨rfl, by omega, ?_⟩
              intro hph
              rw [hcEq] at hph
              unfold completeRequest at hph
              cases hph with | inl h1 => cases h1 | inr h2 => rcases h2 with ⟨_, h2⟩; cases h2
            · simp only [beq_iff_eq, hz, ↓reduceIte]
              exact ⟨trivial, by omega, fun _ => by omega⟩
    · simp only [hpos, ↓reduceDIte]
      have ⟨hcEq, hcSt⟩ := completeRequestWithSteps_spec st req
      rcases hc : completeRequestWithSteps st req with ⟨res, stComp⟩
      rw [hc] at hcEq hcSt
      dsimp only at hcEq hcSt ⊢
      rw [← hcEq]
      unfold REPLY_CONST_STEPS at hcSt
      refine ⟨rfl, by omega, ?_⟩
      intro hph
      rw [hcEq] at hph
      unfold completeRequest at hph
      cases hph with | inl h1 => cases h1 | inr h2 => rcases h2 with ⟨_, h2⟩; cases h2

theorem processControlLineWithSteps_spec (st : ConnState) (line : ByteArray) :
    (processControlLineWithSteps st line).1 = loadControlData st line ∧
    (processControlLineWithSteps st line).2 ≤
      CONTROL_LINE_SLOPE * line.size + headersByteSum st.curReq.headers + st.curReq.headers.size + CONTROL_LINE_CONST := by
  unfold processControlLineWithSteps loadControlData CONTROL_LINE_SLOPE CONTROL_LINE_CONST
  dsimp only
  by_cases hshort : line.size < minRequestLineLen
  · simp only [hshort, ↓reduceIte]
    have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st st.curReq 400
    rcases hf : failConnWithSteps st st.curReq 400 with ⟨res, stFail⟩
    rw [hf] at hfEq hfSt
    dsimp only at hfEq hfSt ⊢
    rw [← hfEq]
    unfold REPLY_CONST_STEPS at hfSt
    exact ⟨rfl, by omega⟩
  · simp only [hshort, ↓reduceIte]
    have ⟨hnEq, hnSt⟩ := anyByteWithSteps_spec line (fun c => c == 0x00)
    rcases hn : anyByteWithSteps line (fun c => c == 0x00) with ⟨hasNul, stNul⟩
    rw [hn] at hnEq hnSt
    dsimp only at hnEq hnSt ⊢
    rw [← hnEq]
    cases hasNul with
    | true =>
      simp only [↓reduceIte]
      have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st st.curReq 400
      rcases hf : failConnWithSteps st st.curReq 400 with ⟨res, stFail⟩
      rw [hf] at hfEq hfSt
      dsimp only at hfEq hfSt ⊢
      rw [← hfEq]
      unfold REPLY_CONST_STEPS at hfSt
      exact ⟨rfl, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨hsEq, hsSt, _⟩ := splitByteWithSteps_spec line 0x20
      rcases hs : splitByteWithSteps line 0x20 with ⟨parts, stSplit⟩
      rw [hs] at hsEq hsSt
      dsimp only at hsEq hsSt ⊢
      subst hsEq
      by_cases h3 : (splitByte line 0x20).size = 3
      · simp only [h3, ↓reduceDIte]
        cases parseVersion (splitByte line 0x20)[2] with
        | none =>
          dsimp only
          have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st st.curReq 400
          rcases hf : failConnWithSteps st st.curReq 400 with ⟨res, stFail⟩
          rw [hf] at hfEq hfSt
          dsimp only at hfEq hfSt ⊢
          rw [← hfEq]
          unfold REPLY_CONST_STEPS at hfSt
          exact ⟨rfl, by omega⟩
        | some ver =>
          dsimp only
          exact ⟨rfl, by omega⟩
      · simp only [h3, ↓reduceDIte]
        have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st st.curReq 400
        rcases hf : failConnWithSteps st st.curReq 400 with ⟨res, stFail⟩
        rw [hf] at hfEq hfSt
        dsimp only at hfEq hfSt ⊢
        rw [← hfEq]
        unfold REPLY_CONST_STEPS at hfSt
        exact ⟨rfl, by omega⟩

theorem processChunkSizeLineWithSteps_spec (st : ConnState) (line : ByteArray) :
    (processChunkSizeLineWithSteps st line).1 = processChunkSizeLine st line ∧
    (processChunkSizeLineWithSteps st line).2 ≤
      CHUNK_SIZE_LINE_SLOPE * line.size + headersByteSum st.curReq.headers + st.curReq.headers.size + CHUNK_SIZE_LINE_CONST := by
  unfold processChunkSizeLineWithSteps processChunkSizeLine CHUNK_SIZE_LINE_SLOPE CHUNK_SIZE_LINE_CONST
  dsimp only
  have ⟨hsEq, hsSt, _⟩ := findByteWithSteps_spec line 0x3b
  rcases hs : findByteWithSteps line 0x3b with ⟨semiOpt, stSemi⟩
  rw [hs] at hsEq hsSt
  dsimp only at hsEq hsSt ⊢
  rw [← hsEq]
  have hbody : ∀ (noExt : ByteArray), noExt.size ≤ line.size →
      let (trimmed, stTrim) := trimBytesWithSteps noExt
      let (szOpt, stHex) := parseUint64HexWithSteps trimmed
      let rS := match szOpt with
        | none =>
          let (res, stFail) := failConnWithSteps st st.curReq 400
          (res, stSemi + stTrim + stHex + stFail + 1)
        | some sz =>
          if st.curReq.body.size > maxBodySize || sz > maxBodySize - st.curReq.body.size then
            let (res, stFail) := failConnWithSteps st st.curReq 413
            (res, stSemi + stTrim + stHex + stFail + 1)
          else if sz == 0 then
            ({ st with lineBuf := ByteArray.empty, curReq := { st.curReq with phase := .trailers } },
              stSemi + stTrim + stHex + 1)
          else
            ({ st with lineBuf := ByteArray.empty, curReq := { st.curReq with phase := .chunkData sz 0 } },
              stSemi + stTrim + stHex + 1)
      let rE := match parseUint64Hex (trimBytes noExt) with
        | none => failConn st st.curReq 400
        | some sz =>
          if st.curReq.body.size > maxBodySize || sz > maxBodySize - st.curReq.body.size then
            failConn st st.curReq 413
          else if sz == 0 then
            { st with lineBuf := ByteArray.empty, curReq := { st.curReq with phase := .trailers } }
          else
            { st with lineBuf := ByteArray.empty, curReq := { st.curReq with phase := .chunkData sz 0 } }
      rS.1 = rE ∧
      rS.2 ≤ 4 * line.size + headersByteSum st.curReq.headers + st.curReq.headers.size + 24 := by
    intro noExt hnoExtLe
    have ⟨htEq, htSz, htSt⟩ := trimBytesWithSteps_spec noExt
    rcases ht : trimBytesWithSteps noExt with ⟨trimmed, stTrim⟩
    rw [ht] at htEq htSz htSt
    dsimp only at htEq htSz htSt ⊢
    rw [← htEq]
    have ⟨hxEq, hxSt⟩ := parseUint64HexWithSteps_spec trimmed
    rcases hx : parseUint64HexWithSteps trimmed with ⟨szOpt, stHex⟩
    rw [hx] at hxEq hxSt
    dsimp only at hxEq hxSt ⊢
    rw [← hxEq]
    cases szOpt with
    | none =>
      dsimp only
      have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st st.curReq 400
      rcases hf : failConnWithSteps st st.curReq 400 with ⟨res, stFail⟩
      rw [hf] at hfEq hfSt
      dsimp only at hfEq hfSt ⊢
      rw [← hfEq]
      unfold REPLY_CONST_STEPS at hfSt
      exact ⟨rfl, by omega⟩
    | some sz =>
      dsimp only
      split
      · have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st st.curReq 413
        rcases hf : failConnWithSteps st st.curReq 413 with ⟨res, stFail⟩
        rw [hf] at hfEq hfSt
        dsimp only at hfEq hfSt ⊢
        rw [← hfEq]
        unfold REPLY_CONST_STEPS at hfSt
        exact ⟨rfl, by omega⟩
      · split
        · exact ⟨rfl, by omega⟩
        · exact ⟨rfl, by omega⟩
  cases semiOpt with
  | none =>
    dsimp only
    exact hbody line (Nat.le_refl _)
  | some p =>
    dsimp only
    have hle := extract_size_le line 0 p
    generalize line.extract 0 p = noExt at hle ⊢
    exact hbody noExt hle

theorem processHeaderLineWithSteps_spec (mode : Mode) (st : ConnState) (req : Request)
    (line : ByteArray) (rawLen : Nat) (write : Bool) :
    (processHeaderLineWithSteps mode st req line rawLen write).1 =
      loadHeaders mode st req line rawLen write ∧
    (line.size > 0 →
      (processHeaderLineWithSteps mode st req line rawLen write).2 ≤
        HEADER_LINE_SLOPE * line.size + headersByteSum req.headers + req.headers.size + HEADER_LINE_CONST) := by
  unfold processHeaderLineWithSteps loadHeaders HEADER_LINE_SLOPE HEADER_LINE_CONST
  dsimp only
  by_cases hsz : req.hdrConsumed + rawLen > maxHeadersSize
  · simp only [hsz, ↓reduceIte]
    have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st req 400
    rcases hf : failConnWithSteps st req 400 with ⟨res, stFail⟩
    rw [hf] at hfEq hfSt
    dsimp only at hfEq hfSt ⊢
    rw [← hfEq]
    unfold REPLY_CONST_STEPS at hfSt
    exact ⟨rfl, fun _ => by omega⟩
  · simp only [hsz, ↓reduceIte]
    by_cases hempty : line.size = 0
    · simp only [beq_iff_eq, hempty, ↓reduceIte]
      cases write with
      | true =>
        simp only [↓reduceIte]
        have ⟨hfinEq, _, _⟩ := finishHeadersWithSteps_spec mode st { req with hdrConsumed := req.hdrConsumed + rawLen }
        rcases hfin : finishHeadersWithSteps mode st { req with hdrConsumed := req.hdrConsumed + rawLen } with ⟨res, stFin⟩
        rw [hfin] at hfinEq
        dsimp only at hfinEq ⊢
        rw [← hfinEq]
        exact ⟨rfl, fun hpos => by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hcEq, _⟩ := completeRequestWithSteps_spec st { req with hdrConsumed := req.hdrConsumed + rawLen }
        rcases hc : completeRequestWithSteps st { req with hdrConsumed := req.hdrConsumed + rawLen } with ⟨res, stComp⟩
        rw [hc] at hcEq
        dsimp only at hcEq ⊢
        rw [← hcEq]
        exact ⟨rfl, fun hpos => by omega⟩
    · simp only [beq_iff_eq, hempty, ↓reduceIte]
      have ⟨hbEq, hbSt⟩ := anyByteWithSteps_spec line (fun c => c == 0x0d || c == 0x0a || c == 0x00)
      rcases hb : anyByteWithSteps line (fun c => c == 0x0d || c == 0x0a || c == 0x00) with ⟨hasBad, stBad⟩
      rw [hb] at hbEq hbSt
      dsimp only at hbEq hbSt ⊢
      rw [← hbEq]
      cases hasBad with
      | true =>
        simp only [↓reduceIte]
        have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st req 400
        rcases hf : failConnWithSteps st req 400 with ⟨res, stFail⟩
        rw [hf] at hfEq hfSt
        dsimp only at hfEq hfSt ⊢
        rw [← hfEq]
        unfold REPLY_CONST_STEPS at hfSt
        exact ⟨rfl, fun _ => by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hcEq, hcSt, hcLt⟩ := findByteWithSteps_spec line 0x3a
        rcases hc : findByteWithSteps line 0x3a with ⟨colonOpt, stCol⟩
        rw [hc] at hcEq hcSt
        dsimp only at hcEq hcSt ⊢
        rw [← hcEq] at hcLt ⊢
        cases colonOpt with
        | none =>
          dsimp only
          have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st req 400
          rcases hf : failConnWithSteps st req 400 with ⟨res, stFail⟩
          rw [hf] at hfEq hfSt
          dsimp only at hfEq hfSt ⊢
          rw [← hfEq]
          unfold REPLY_CONST_STEPS at hfSt
          exact ⟨rfl, fun _ => by omega⟩
        | some colonPos =>
          dsimp only
          have hcolLt : colonPos < line.size := hcLt colonPos rfl
          have hkeySz : (line.extract 0 colonPos).size = colonPos :=
            extract_size_eq_of_le line 0 colonPos (by omega)
          have ⟨hkEq, hkSt⟩ := anyByteWithSteps_spec (line.extract 0 colonPos) isSpaceByte
          rcases hk : anyByteWithSteps (line.extract 0 colonPos) isSpaceByte with ⟨keyHasSp, stKey⟩
          rw [hk] at hkEq hkSt
          dsimp only at hkEq hkSt ⊢
          rw [← hkEq]
          by_cases hbadKey : keyHasSp || (line.extract 0 colonPos).size == 0
          · simp only [hbadKey, ↓reduceIte]
            have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st req 400
            rcases hf : failConnWithSteps st req 400 with ⟨res, stFail⟩
            rw [hf] at hfEq hfSt
            dsimp only at hfEq hfSt ⊢
            rw [← hfEq]
            unfold REPLY_CONST_STEPS at hfSt
            exact ⟨rfl, fun _ => by omega⟩
          · simp only [hbadKey, Bool.false_eq_true, ↓reduceIte]
            have hvalRawSz : (line.extract (colonPos + 1) line.size).size = line.size - (colonPos + 1) :=
              extract_size_eq_of_le line (colonPos + 1) line.size (Nat.le_refl _)
            have ⟨hvEq, _, hvSt⟩ := trimBytesWithSteps_spec (line.extract (colonPos + 1) line.size)
            rcases hv : trimBytesWithSteps (line.extract (colonPos + 1) line.size) with ⟨val, stVal⟩
            rw [hv] at hvEq hvSt
            dsimp only at hvEq hvSt ⊢
            rw [← hvEq]
            exact ⟨rfl, fun _ => by omega⟩

private theorem httpMemoryWf_init : HttpMemoryWf {} := by
  refine ⟨connWf_init, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ByteArray.size_empty, maxHeadersSize]
  · simp [ByteArray.size_empty, maxHeadersSize]
  · simp [maxHeadersSize]
  · simp [headersByteSum_empty]
  · simp
  · intro _
    simp [ByteArray.size_empty]

private theorem failConn_httpMemoryWf (st : ConnState) (req : Request) (status : Nat)
    (hb : req.body.size ≤ maxBodySize)
    (ht : req.target.size ≤ maxHeadersSize)
    (hc : req.hdrConsumed ≤ maxHeadersSize)
    (hbs : headersByteSum req.headers + 2 * req.headers.size ≤ req.hdrConsumed)
    (h3 : 3 * req.headers.size ≤ req.hdrConsumed) :
    HttpMemoryWf (failConn st req status) := by
  refine ⟨failConn_connWf st req status hb, ?_, ht, hc, hbs, h3, ?_⟩
  · simp [failConn, ByteArray.size_empty, maxHeadersSize]
  · simp [failConn]

private theorem completeRequest_httpMemoryWf (st : ConnState) (req : Request) :
    HttpMemoryWf (completeRequest st req) := by
  refine ⟨completeRequest_connWf st req, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [completeRequest, ByteArray.size_empty, maxHeadersSize]
  · simp [completeRequest, ByteArray.size_empty, maxHeadersSize]
  · simp [completeRequest, maxHeadersSize]
  · simp [completeRequest, headersByteSum_empty]
  · simp [completeRequest]
  · intro _
    simp [completeRequest, ByteArray.size_empty]

private theorem finishHeaders_httpMemoryWf (mode : Mode) (st : ConnState) (req : Request)
    (hb : req.body.size = 0)
    (ht : req.target.size ≤ maxHeadersSize)
    (hc : req.hdrConsumed ≤ maxHeadersSize)
    (hbs : headersByteSum req.headers + 2 * req.headers.size ≤ req.hdrConsumed)
    (h3 : 3 * req.headers.size ≤ req.hdrConsumed) :
    HttpMemoryWf (finishHeaders mode st req) := by
  unfold finishHeaders
  cases classifyFraming mode req.headers
  · refine ⟨⟨by simp [PhaseWf, hb, maxBodySize], by simp⟩, ?_, ht, hc, hbs, h3, by simp⟩
    simp [ByteArray.size_empty, maxHeadersSize]
  · dsimp only
    by_cases hcl : 0 < (findAllHeaders req.headers clKeyBytes).size
    · simp only [hcl, ↓reduceDIte]
      by_cases heq : allEqualBytesAux (findAllHeaders req.headers clKeyBytes) (findAllHeaders req.headers clKeyBytes)[0] 1
      · simp only [heq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases parseUint64Dec (findAllHeaders req.headers clKeyBytes)[0] with
        | none => exact failConn_httpMemoryWf st req 400 (by omega) ht hc hbs h3
        | some cl =>
          by_cases hbig : cl > maxBodySize
          · simp only [hbig, ↓reduceIte]
            exact failConn_httpMemoryWf st req 413 (by omega) ht hc hbs h3
          · simp only [hbig, ↓reduceIte]
            by_cases hz : cl = 0
            · simp only [beq_iff_eq, hz, ↓reduceIte]
              exact completeRequest_httpMemoryWf st req
            · simp only [beq_iff_eq, hz, ↓reduceIte]
              refine ⟨⟨by simp [PhaseWf, hb]; omega, by simp⟩, ?_, ht, hc, hbs, h3, by simp⟩
              simp [ByteArray.size_empty, maxHeadersSize]
      · simp only [heq, Bool.not_false, ↓reduceIte]
        exact failConn_httpMemoryWf st req 400 (by omega) ht hc hbs h3
    · simp only [hcl, ↓reduceDIte]
      exact completeRequest_httpMemoryWf st req
  · exact failConn_httpMemoryWf st req 400 (by omega) ht hc hbs h3

private theorem processHeaderLine_httpMemoryWf_and_amortized (mode : Mode) (st : ConnState)
    (line : ByteArray) (rawLen : Nat) (write : Bool)
    (hdisc : st.disconnect = false)
    (hw : HttpMemoryWf st)
    (hphase : (write = true ∧ st.curReq.phase = .needsHeaders) ∨ (write = false ∧ st.curReq.phase = .trailers))
    (hlineLe : line.size ≤ st.lineBuf.size)
    (hraw : rawLen = st.lineBuf.size + 1) :
    let r := processHeaderLineWithSteps mode st st.curReq line rawLen write
    r.1 = loadHeaders mode st st.curReq line rawLen write ∧
    HttpMemoryWf r.1 ∧
    r.2 + 1 + connPotential r.1 ≤ connPotential st + FEED_BYTE_SLOPE := by
  rcases hw with ⟨hconn, hlb, ht, hc, hbs, h3, hinit⟩
  have hb : st.curReq.body.size ≤ maxBodySize := phaseWf_implies_bounded _ _ hconn.1
  have hpotSt : connPotential st =
      9 * st.lineBuf.size +
      (match st.curReq.phase with | .needsHeaders => 4 * st.curReq.hdrConsumed | _ => 0) +
      st.curReq.hdrConsumed := by
    unfold connPotential
    simp [hdisc]
  have hsumLe : headersByteSum st.curReq.headers + st.curReq.headers.size ≤ st.curReq.hdrConsumed := by omega
  unfold processHeaderLineWithSteps loadHeaders
  dsimp only
  by_cases hsz : st.curReq.hdrConsumed + rawLen > maxHeadersSize
  · simp only [hsz, ↓reduceIte]
    have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st st.curReq 400
    rcases hf : failConnWithSteps st st.curReq 400 with ⟨res, stFail⟩
    rw [hf] at hfEq hfSt
    dsimp only at hfEq hfSt ⊢
    rw [← hfEq]
    have hpot0 : connPotential res = 0 := by rw [hfEq]; simp [connPotential, failConn]
    unfold REPLY_CONST_STEPS FEED_BYTE_SLOPE at *
    refine ⟨rfl, ?_, by omega⟩
    rw [hfEq]
    exact failConn_httpMemoryWf st st.curReq 400 hb ht hc hbs h3
  · simp only [hsz, ↓reduceIte]
    by_cases hempty : line.size = 0
    · simp only [beq_iff_eq, hempty, ↓reduceIte]
      let req' := { st.curReq with hdrConsumed := st.curReq.hdrConsumed + rawLen }
      have hc' : req'.hdrConsumed ≤ maxHeadersSize := by dsimp [req']; omega
      have hbs' : headersByteSum req'.headers + 2 * req'.headers.size ≤ req'.hdrConsumed := by dsimp [req']; omega
      have h3' : 3 * req'.headers.size ≤ req'.hdrConsumed := by dsimp [req']; omega
      cases write with
      | true =>
        simp only [↓reduceIte]
        have hphNeed : st.curReq.phase = .needsHeaders := by
          rcases hphase with ⟨_, hp⟩ | ⟨hf, _⟩
          · exact hp
          · cases hf
        have hbz : st.curReq.body.size = 0 := hconn.2 (Or.inr hphNeed)
        have ⟨hfinEq, hfinSt, hfinBody⟩ := finishHeadersWithSteps_spec mode st req'
        rcases hfin : finishHeadersWithSteps mode st req' with ⟨res, stFin⟩
        rw [hfin] at hfinEq hfinSt hfinBody
        dsimp only at hfinEq hfinSt hfinBody ⊢
        rw [← hfinEq]
        have hwfRes : HttpMemoryWf res := by
          rw [hfinEq]
          exact finishHeaders_httpMemoryWf mode st req' hbz ht hc' hbs' h3'
        have hpotStN : connPotential st = 9 * st.lineBuf.size + 5 * st.curReq.hdrConsumed := by
          rw [hpotSt, hphNeed]; dsimp only; omega
        have hsumReq' : headersByteSum req'.headers + req'.headers.size ≤ st.curReq.hdrConsumed := by
          dsimp [req']; omega
        have hpotBound : stFin + 1 + 1 + connPotential res ≤ connPotential st + FEED_BYTE_SLOPE := by
          unfold FINISH_HEADERS_HDR_SLOPE FINISH_HEADERS_CONST FEED_BYTE_SLOPE at *
          have hfinCases : (res.disconnect = true) ∨
              (res.lineBuf.size = 0 ∧ res.curReq.phase = .init ∧ res.curReq.hdrConsumed = 0) ∨
              (res.disconnect = false ∧ res.lineBuf.size = 0 ∧
               res.curReq.hdrConsumed = req'.hdrConsumed ∧
               (res.curReq.phase = .chunkSize ∨ ∃ cl, res.curReq.phase = .clBody cl)) := by
            rw [hfinEq]
            unfold finishHeaders
            cases classifyFraming mode req'.headers
            · exact Or.inr (Or.inr ⟨hdisc, by simp [ByteArray.size_empty], rfl, Or.inl rfl⟩)
            · dsimp only
              by_cases hcl : 0 < (findAllHeaders req'.headers clKeyBytes).size
              · simp only [hcl, ↓reduceDIte]
                by_cases heq : allEqualBytesAux (findAllHeaders req'.headers clKeyBytes) (findAllHeaders req'.headers clKeyBytes)[0] 1
                · simp only [heq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases parseUint64Dec (findAllHeaders req'.headers clKeyBytes)[0] with
                  | none => exact Or.inl rfl
                  | some cl =>
                    by_cases hbig : cl > maxBodySize
                    · simp only [hbig, ↓reduceIte]; exact Or.inl rfl
                    · simp only [hbig, ↓reduceIte]
                      by_cases hz : cl = 0
                      · simp only [beq_iff_eq, hz, ↓reduceIte]
                        exact Or.inr (Or.inl ⟨by simp [completeRequest, ByteArray.size_empty], rfl, rfl⟩)
                      · simp only [beq_iff_eq, hz, ↓reduceIte]
                        exact Or.inr (Or.inr ⟨hdisc, by simp [ByteArray.size_empty], trivial, Or.inr ⟨cl, rfl⟩⟩)
                · simp only [heq, Bool.not_false, ↓reduceIte]; exact Or.inl rfl
              · simp only [hcl, ↓reduceDIte]
                exact Or.inr (Or.inl ⟨by simp [completeRequest, ByteArray.size_empty], rfl, rfl⟩)
            · exact Or.inl rfl
          rcases hfinCases with hdiscR | ⟨hlb0, hph0, hhc0⟩ | ⟨hdiscF, hlb0, hhcR, hphB⟩
          · have hpot0 : connPotential res = 0 := by simp [connPotential, hdiscR]
            omega
          · have hpot0 : connPotential res = 0 := by
              unfold connPotential
              cases res.disconnect <;> simp [hlb0, hph0, hhc0]
            omega
          · have hst4 : stFin ≤ 4 * (headersByteSum req'.headers + req'.headers.size) + 10 := by
              apply hfinBody
              rw [← hfinEq]
              exact hphB
            have hpotR : connPotential res = req'.hdrConsumed := by
              unfold connPotential
              rcases hphB with h1 | ⟨cl, h2⟩
              · simp [hdiscF, hlb0, h1, hhcR]
              · simp [hdiscF, hlb0, h2, hhcR]
            dsimp [req'] at hpotR
            omega
        exact ⟨rfl, hwfRes, hpotBound⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hcEq, hcSt⟩ := completeRequestWithSteps_spec st req'
        rcases hcR : completeRequestWithSteps st req' with ⟨res, stComp⟩
        rw [hcR] at hcEq hcSt
        dsimp only at hcEq hcSt ⊢
        rw [← hcEq]
        have hpot0 : connPotential res = 0 := by
          rw [hcEq]
          unfold connPotential completeRequest
          cases _ : !(buildReply req' (chooseReplySpec req').1 (chooseReplySpec req').2.1 (chooseReplySpec req').2.2).1 <;>
            simp [ByteArray.size_empty]
        unfold REPLY_CONST_STEPS FEED_BYTE_SLOPE at *
        refine ⟨rfl, ?_, by dsimp [req'] at hcSt; omega⟩
        rw [hcEq]
        exact completeRequest_httpMemoryWf st req'
    · simp only [beq_iff_eq, hempty, ↓reduceIte]
      have ⟨hbEq, hbSt⟩ := anyByteWithSteps_spec line (fun c => c == 0x0d || c == 0x0a || c == 0x00)
      rcases hbR : anyByteWithSteps line (fun c => c == 0x0d || c == 0x0a || c == 0x00) with ⟨hasBad, stBad⟩
      rw [hbR] at hbEq hbSt
      dsimp only at hbEq hbSt ⊢
      rw [← hbEq]
      cases hasBad with
      | true =>
        simp only [↓reduceIte]
        have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st st.curReq 400
        rcases hf : failConnWithSteps st st.curReq 400 with ⟨res, stFail⟩
        rw [hf] at hfEq hfSt
        dsimp only at hfEq hfSt ⊢
        rw [← hfEq]
        have hpot0 : connPotential res = 0 := by rw [hfEq]; simp [connPotential, failConn]
        unfold REPLY_CONST_STEPS FEED_BYTE_SLOPE at *
        refine ⟨rfl, ?_, by omega⟩
        rw [hfEq]
        exact failConn_httpMemoryWf st st.curReq 400 hb ht hc hbs h3
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hcEq, hcSt, hcLt⟩ := findByteWithSteps_spec line 0x3a
        rcases hcR : findByteWithSteps line 0x3a with ⟨colonOpt, stCol⟩
        rw [hcR] at hcEq hcSt
        dsimp only at hcEq hcSt ⊢
        rw [← hcEq] at hcLt ⊢
        cases colonOpt with
        | none =>
          dsimp only
          have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st st.curReq 400
          rcases hf : failConnWithSteps st st.curReq 400 with ⟨res, stFail⟩
          rw [hf] at hfEq hfSt
          dsimp only at hfEq hfSt ⊢
          rw [← hfEq]
          have hpot0 : connPotential res = 0 := by rw [hfEq]; simp [connPotential, failConn]
          unfold REPLY_CONST_STEPS FEED_BYTE_SLOPE at *
          refine ⟨rfl, ?_, by omega⟩
          rw [hfEq]
          exact failConn_httpMemoryWf st st.curReq 400 hb ht hc hbs h3
        | some colonPos =>
          dsimp only
          have hcolLt : colonPos < line.size := hcLt colonPos rfl
          have hkeySz : (line.extract 0 colonPos).size = colonPos :=
            extract_size_eq_of_le line 0 colonPos (by omega)
          have ⟨hkEq, hkSt⟩ := anyByteWithSteps_spec (line.extract 0 colonPos) isSpaceByte
          rcases hk : anyByteWithSteps (line.extract 0 colonPos) isSpaceByte with ⟨keyHasSp, stKey⟩
          rw [hk] at hkEq hkSt
          dsimp only at hkEq hkSt ⊢
          rw [← hkEq]
          by_cases hbadKey : keyHasSp || (line.extract 0 colonPos).size == 0
          · simp only [hbadKey, ↓reduceIte]
            have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st st.curReq 400
            rcases hf : failConnWithSteps st st.curReq 400 with ⟨res, stFail⟩
            rw [hf] at hfEq hfSt
            dsimp only at hfEq hfSt ⊢
            rw [← hfEq]
            have hpot0 : connPotential res = 0 := by rw [hfEq]; simp [connPotential, failConn]
            unfold REPLY_CONST_STEPS FEED_BYTE_SLOPE at *
            refine ⟨rfl, ?_, by omega⟩
            rw [hfEq]
            exact failConn_httpMemoryWf st st.curReq 400 hb ht hc hbs h3
          · simp only [hbadKey, Bool.false_eq_true, ↓reduceIte]
            have hkeyPos : colonPos ≥ 1 := by
              simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbadKey
              omega
            have hvalRawSz : (line.extract (colonPos + 1) line.size).size = line.size - (colonPos + 1) :=
              extract_size_eq_of_le line (colonPos + 1) line.size (Nat.le_refl _)
            have ⟨hvEq, hvSz, hvSt⟩ := trimBytesWithSteps_spec (line.extract (colonPos + 1) line.size)
            rcases hv : trimBytesWithSteps (line.extract (colonPos + 1) line.size) with ⟨val, stVal⟩
            rw [hv] at hvEq hvSz hvSt
            dsimp only at hvEq hvSz hvSt ⊢
            rw [hkeySz] at hkSt
            rw [hvalRawSz] at hvSz hvSt
            rw [← hvEq]
            have hnotInit : st.curReq.phase ≠ .init := by
              rcases hphase with ⟨_, hp⟩ | ⟨_, hp⟩ <;> simp [hp]
            have hwfNew : HttpMemoryWf { st with
                lineBuf := ByteArray.empty,
                curReq := { st.curReq with
                  headers := if write then st.curReq.headers.push ⟨line.extract 0 colonPos, val⟩ else st.curReq.headers,
                  hdrConsumed := st.curReq.hdrConsumed + rawLen } } := by
              refine ⟨hconn, by simp [ByteArray.size_empty, maxHeadersSize], ht, by dsimp only; omega, ?_, ?_, fun h => absurd h hnotInit⟩
              · cases write with
                | true =>
                  simp only [↓reduceIte, headersByteSum_push, Array.size_push]
                  omega
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  omega
              · cases write with
                | true =>
                  simp only [↓reduceIte, Array.size_push]
                  omega
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  omega
            refine ⟨rfl, hwfNew, ?_⟩
            unfold FEED_BYTE_SLOPE
            rcases hphase with ⟨_, hp⟩ | ⟨_, hp⟩
            · unfold connPotential
              simp only [hdisc, Bool.false_eq_true, ↓reduceIte, ByteArray.size_empty, hp]
              omega
            · unfold connPotential
              simp only [hdisc, Bool.false_eq_true, ↓reduceIte, ByteArray.size_empty, hp]
              omega

private theorem stepLineByte_httpMemoryWf_and_amortized (st : ConnState) (b : UInt8)
    (onLine : ConnState → ByteArray → Nat → ConnState)
    (onLineS : ConnState → ByteArray → Nat → ConnState × Nat)
    (hdisc : st.disconnect = false)
    (hw : HttpMemoryWf st)
    (hon : ∀ line rawLen,
      line.size ≤ st.lineBuf.size →
      rawLen = st.lineBuf.size + 1 →
      (onLineS st line rawLen).1 = onLine st line rawLen ∧
      HttpMemoryWf (onLineS st line rawLen).1 ∧
      (onLineS st line rawLen).2 + 1 + connPotential (onLineS st line rawLen).1 ≤
        connPotential st + FEED_BYTE_SLOPE) :
    (stepLineByteWithSteps st b onLineS).1 = stepLineByte st b onLine ∧
    HttpMemoryWf (stepLineByteWithSteps st b onLineS).1 ∧
    (stepLineByteWithSteps st b onLineS).2 + connPotential (stepLineByteWithSteps st b onLineS).1 ≤
      connPotential st + FEED_BYTE_SLOPE := by
  unfold stepLineByteWithSteps stepLineByte
  cases hnl : (b == 0x0a)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hbig : (st.lineBuf.push b).size > maxHeadersSize
    · simp only [hbig, ↓reduceIte]
      have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st st.curReq 400
      rcases hf : failConnWithSteps st st.curReq 400 with ⟨res, stFail⟩
      rw [hf] at hfEq hfSt
      dsimp only at hfEq hfSt ⊢
      rw [← hfEq]
      rcases hw with ⟨hconn, _, ht, hc, hbs, h3, _⟩
      have hpot0 : connPotential res = 0 := by rw [hfEq]; simp [connPotential, failConn]
      have hpotSt : connPotential st ≥ st.curReq.hdrConsumed := by
        unfold connPotential; simp [hdisc]
      unfold REPLY_CONST_STEPS FEED_BYTE_SLOPE at *
      refine ⟨rfl, ?_, by omega⟩
      rw [hfEq]
      exact failConn_httpMemoryWf st st.curReq 400 (phaseWf_implies_bounded _ _ hconn.1) ht hc hbs h3
    · simp only [hbig, ↓reduceIte]
      rcases hw with ⟨hconn, _, ht, hc, hbs, h3, hinit⟩
      have hwf' : HttpMemoryWf { st with lineBuf := st.lineBuf.push b } :=
        ⟨hconn, by dsimp only; omega, ht, hc, hbs, h3, hinit⟩
      have hpot' : connPotential { st with lineBuf := st.lineBuf.push b } = connPotential st + 9 := by
        unfold connPotential
        simp only [hdisc, Bool.false_eq_true, ↓reduceIte, ByteArray.size_push]
        omega
      unfold FEED_BYTE_SLOPE
      exact ⟨trivial, hwf', by omega⟩
  · simp only [↓reduceIte]
    have h := hon (stripTrailingCR st.lineBuf) (st.lineBuf.size + 1) (stripTrailingCR_size_le st.lineBuf) rfl
    rcases hs : onLineS st (stripTrailingCR st.lineBuf) (st.lineBuf.size + 1) with ⟨res, stLine⟩
    rw [hs] at h
    dsimp only at h ⊢
    exact h

theorem stepByteWithSteps_spec (mode : Mode) (st : ConnState) (b : UInt8) (hw : HttpMemoryWf st) :
    (stepByteWithSteps mode st b).1 = stepByte mode st b ∧
    HttpMemoryWf (stepByteWithSteps mode st b).1 ∧
    (stepByteWithSteps mode st b).2 + connPotential (stepByteWithSteps mode st b).1 ≤
      connPotential st + FEED_BYTE_SLOPE := by
  unfold stepByteWithSteps stepByte
  cases hdisc : st.disconnect
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hph : st.curReq.phase with
    | init =>
      dsimp only
      apply stepLineByte_httpMemoryWf_and_amortized st b _ _ hdisc hw
      intro line rawLen hlineLe _
      rcases hw with ⟨hconn, hlb, ht, hc, hbs, h3, hinit⟩
      have ⟨hh0, hhc0, _⟩ := hinit hph
      have hb0 : st.curReq.body.size = 0 := hconn.2 (Or.inl hph)
      have hbs0 : headersByteSum st.curReq.headers = 0 := headersByteSum_eq_zero_of_size_zero _ hh0
      have ⟨hpEq, hpSt⟩ := processControlLineWithSteps_spec st line
      rcases hp : processControlLineWithSteps st line with ⟨res, stCtrl⟩
      rw [hp] at hpEq hpSt
      dsimp only at hpEq hpSt ⊢
      have hwfRes : HttpMemoryWf res := by
        rw [hpEq]
        unfold loadControlData
        dsimp only
        by_cases hlen : line.size < minRequestLineLen
        · simp only [hlen, ↓reduceIte]
          exact failConn_httpMemoryWf st st.curReq 400 (by omega) ht hc hbs h3
        · simp only [hlen, ↓reduceIte]
          by_cases hnul : anyByte line (fun c => c == 0x00)
          · simp only [hnul, ↓reduceIte]
            exact failConn_httpMemoryWf st st.curReq 400 (by omega) ht hc hbs h3
          · simp only [hnul, Bool.false_eq_true, ↓reduceIte]
            by_cases h3p : (splitByte line 0x20).size = 3
            · simp only [h3p, ↓reduceDIte]
              cases parseVersion (splitByte line 0x20)[2] with
              | none => exact failConn_httpMemoryWf st st.curReq 400 (by omega) ht hc hbs h3
              | some ver =>
                have hmem : (splitByte line 0x20)[1] ∈ splitByte line 0x20 :=
                  Array.getElem_mem (by omega)
                have ht' : (splitByte line 0x20)[1].size ≤ line.size :=
                  (splitByteWithSteps_spec line 0x20).2.2 _ hmem
                refine ⟨⟨by simp [PhaseWf, hb0, maxBodySize], fun _ => hb0⟩,
                  by simp [ByteArray.size_empty, maxHeadersSize],
                  Nat.le_trans ht' (Nat.le_trans hlineLe hlb), hc, hbs, h3, by simp⟩
            · simp only [h3p, ↓reduceDIte]
              exact failConn_httpMemoryWf st st.curReq 400 (by omega) ht hc hbs h3
      have hpotRes : connPotential res = 0 := by
        rw [hpEq]
        unfold loadControlData
        dsimp only
        by_cases hlen : line.size < minRequestLineLen
        · simp [hlen, connPotential, failConn]
        · simp only [hlen, ↓reduceIte]
          by_cases hnul : anyByte line (fun c => c == 0x00)
          · simp [hnul, connPotential, failConn]
          · simp only [hnul, Bool.false_eq_true, ↓reduceIte]
            by_cases h3p : (splitByte line 0x20).size = 3
            · simp only [h3p, ↓reduceDIte]
              cases parseVersion (splitByte line 0x20)[2] with
              | none => simp [connPotential, failConn]
              | some ver =>
                unfold connPotential
                simp [hdisc, ByteArray.size_empty, hhc0]
            · simp [h3p, connPotential, failConn]
      have hpotSt : connPotential st = 9 * st.lineBuf.size := by
        unfold connPotential
        simp [hdisc, hph, hhc0]
      unfold CONTROL_LINE_SLOPE CONTROL_LINE_CONST FEED_BYTE_SLOPE at *
      exact ⟨hpEq, hwfRes, by omega⟩
    | needsHeaders =>
      dsimp only
      apply stepLineByte_httpMemoryWf_and_amortized st b _ _ hdisc hw
      intro line rawLen hlineLe hraw
      exact processHeaderLine_httpMemoryWf_and_amortized mode st line rawLen true hdisc hw (Or.inl ⟨rfl, hph⟩) hlineLe hraw
    | clBody expected =>
      dsimp only
      rcases hw with ⟨hconn, hlb, ht, hc, hbs, h3, _⟩
      have hp := hconn.1
      rw [hph] at hp
      simp only [PhaseWf] at hp
      cases hdone : ((st.curReq.body.push b).size == expected)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [beq_eq_false_iff_ne, ByteArray.size_push] at hdone
        refine ⟨trivial, ?_, ?_⟩
        · refine ⟨⟨by simp [PhaseWf, ByteArray.size_push]; omega, by simp⟩,
            hlb, ht, hc, hbs, h3, by simp⟩
        · unfold connPotential FEED_BYTE_SLOPE
          simp only [hdisc, Bool.false_eq_true, ↓reduceIte, hph]
          omega
      · simp only [↓reduceIte]
        let reqB : Request := { st.curReq with body := st.curReq.body.push b, phase := .clBody expected }
        have ⟨hcEq, hcSt⟩ := completeRequestWithSteps_spec st reqB
        rcases hcR : completeRequestWithSteps st reqB with ⟨res, stComp⟩
        rw [hcR] at hcEq hcSt
        dsimp only at hcEq hcSt
        change (res, stComp + 1).1 = completeRequest st reqB ∧ _
        dsimp only
        rw [← hcEq]
        have hpot0 : connPotential res = 0 := by
          rw [hcEq]
          unfold connPotential completeRequest
          cases _ : !(buildReply reqB (chooseReplySpec reqB).1 (chooseReplySpec reqB).2.1 (chooseReplySpec reqB).2.2).1 <;>
            simp [ByteArray.size_empty]
        have hpotSt : connPotential st ≥ st.curReq.hdrConsumed := by
          unfold connPotential; simp [hdisc, hph]
        unfold REPLY_CONST_STEPS FEED_BYTE_SLOPE at *
        refine ⟨rfl, ?_, by dsimp [reqB] at hcSt; omega⟩
        rw [hcEq]
        exact completeRequest_httpMemoryWf st reqB
    | chunkSize =>
      dsimp only
      apply stepLineByte_httpMemoryWf_and_amortized st b _ _ hdisc hw
      intro line _ hlineLe _
      rcases hw with ⟨hconn, hlb, ht, hc, hbs, h3, _⟩
      have hb := phaseWf_implies_bounded _ _ hconn.1
      have ⟨hpEq, hpSt⟩ := processChunkSizeLineWithSteps_spec st line
      rcases hp : processChunkSizeLineWithSteps st line with ⟨res, stCh⟩
      rw [hp] at hpEq hpSt
      dsimp only at hpEq hpSt ⊢
      have hwfRes : HttpMemoryWf res := by
        rw [hpEq]
        unfold processChunkSizeLine
        dsimp only
        cases parseUint64Hex (trimBytes (match findByte line 0x3b with | some p => line.extract 0 p | none => line)) with
        | none => exact failConn_httpMemoryWf st st.curReq 400 hb ht hc hbs h3
        | some sz =>
          cases hover : (decide (st.curReq.body.size > maxBodySize) || decide (sz > maxBodySize - st.curReq.body.size))
          · simp only [hover, Bool.false_eq_true, ↓reduceIte]
            by_cases hz : sz = 0
            · simp only [beq_iff_eq, hz, ↓reduceIte]
              refine ⟨⟨by simp [PhaseWf]; exact hb, by simp⟩,
                by simp [ByteArray.size_empty, maxHeadersSize], ht, hc, hbs, h3, by simp⟩
            · simp only [beq_iff_eq, hz, ↓reduceIte]
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hover
              refine ⟨⟨by simp [PhaseWf]; omega, by simp⟩,
                by simp [ByteArray.size_empty, maxHeadersSize], ht, hc, hbs, h3, by simp⟩
          · simp only [hover, ↓reduceIte]
            exact failConn_httpMemoryWf st st.curReq 413 hb ht hc hbs h3
      have hpotSt : connPotential st = 9 * st.lineBuf.size + st.curReq.hdrConsumed := by
        unfold connPotential; simp [hdisc, hph]
      have hpotRes : connPotential res ≤ st.curReq.hdrConsumed := by
        rw [hpEq]
        unfold processChunkSizeLine
        dsimp only
        cases parseUint64Hex (trimBytes (match findByte line 0x3b with | some p => line.extract 0 p | none => line)) with
        | none => simp [connPotential, failConn]
        | some sz =>
          cases hover : (decide (st.curReq.body.size > maxBodySize) || decide (sz > maxBodySize - st.curReq.body.size))
          · simp only [hover, Bool.false_eq_true, ↓reduceIte]
            by_cases hz : sz = 0
            · simp only [beq_iff_eq, hz, ↓reduceIte]
              unfold connPotential; simp [hdisc, ByteArray.size_empty]
            · simp only [beq_iff_eq, hz, ↓reduceIte]
              unfold connPotential; simp [hdisc, ByteArray.size_empty]
          · simp only [hover, ↓reduceIte]; simp [connPotential, failConn]
      have hnotFail : res.disconnect = false → stCh ≤ 4 * line.size + 5 := by
        intro hnd
        unfold processChunkSizeLineWithSteps at hp
        dsimp only at hp
        have ⟨hsEq, hsSt, _⟩ := findByteWithSteps_spec line 0x3b
        rcases hs : findByteWithSteps line 0x3b with ⟨semiOpt, stSemi⟩
        rw [hs] at hp hsEq hsSt
        dsimp only at hp hsEq hsSt
        let noExt := match semiOpt with | some p => line.extract 0 p | none => line
        have hnoExtLe : noExt.size ≤ line.size := by
          cases semiOpt with
          | none => exact Nat.le_refl _
          | some p => exact extract_size_le line 0 p
        have ⟨htEq, htSz, htSt⟩ := trimBytesWithSteps_spec noExt
        rcases htr : trimBytesWithSteps noExt with ⟨trimmed, stTrim⟩
        rw [htr] at hp htEq htSz htSt
        dsimp only at hp htEq htSz htSt
        have ⟨hxEq, hxSt⟩ := parseUint64HexWithSteps_spec trimmed
        rcases hx : parseUint64HexWithSteps trimmed with ⟨szOpt, stHex⟩
        rw [hx] at hp hxEq hxSt
        dsimp only at hp hxEq hxSt
        cases szOpt with
        | none =>
          dsimp only at hp
          have ⟨hfEq, _⟩ := failConnWithSteps_spec st st.curReq 400
          rcases hf : failConnWithSteps st st.curReq 400 with ⟨rF, stF⟩
          rw [hf] at hp hfEq
          dsimp only at hfEq
          simp only [Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, _⟩
          rw [hfEq] at hnd
          simp [failConn] at hnd
        | some sz =>
          dsimp only at hp
          split at hp
          · have ⟨hfEq, _⟩ := failConnWithSteps_spec st st.curReq 413
            rcases hf : failConnWithSteps st st.curReq 413 with ⟨rF, stF⟩
            rw [hf] at hp hfEq
            dsimp only at hfEq
            simp only [Prod.mk.injEq] at hp
            rcases hp with ⟨rfl, _⟩
            rw [hfEq] at hnd
            simp [failConn] at hnd
          · split at hp <;> (simp only [Prod.mk.injEq] at hp; omega)
      unfold CHUNK_SIZE_LINE_SLOPE CHUNK_SIZE_LINE_CONST FEED_BYTE_SLOPE at *
      refine ⟨hpEq, hwfRes, ?_⟩
      cases hnd : res.disconnect with
      | true =>
        have hpot0 : connPotential res = 0 := by simp [connPotential, hnd]
        omega
      | false =>
        have hch4 := hnotFail hnd
        omega
    | chunkData sz read =>
      dsimp only
      rcases hw with ⟨hconn, hlb, ht, hc, hbs, h3, _⟩
      have hp := hconn.1
      rw [hph] at hp
      simp only [PhaseWf] at hp
      refine ⟨rfl, ?_, ?_⟩
      · cases hdone : (read + 1 == sz)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [beq_eq_false_iff_ne] at hdone
          exact ⟨⟨by simp [PhaseWf, ByteArray.size_push]; omega, by simp⟩,
            hlb, ht, hc, hbs, h3, by simp⟩
        · simp only [↓reduceIte]
          exact ⟨⟨by simp [PhaseWf, ByteArray.size_push]; omega, by simp⟩,
            hlb, ht, hc, hbs, h3, by simp⟩
      · unfold connPotential FEED_BYTE_SLOPE
        cases (read + 1 == sz) <;> simp only [hdisc, Bool.false_eq_true, ↓reduceIte, hph] <;> omega
    | chunkCrlf =>
      dsimp only
      apply stepLineByte_httpMemoryWf_and_amortized st b _ _ hdisc hw
      intro line _ _ _
      rcases hw with ⟨hconn, hlb, ht, hc, hbs, h3, _⟩
      have hb := phaseWf_implies_bounded _ _ hconn.1
      have hpotSt : connPotential st = 9 * st.lineBuf.size + st.curReq.hdrConsumed := by
        unfold connPotential; simp [hdisc, hph]
      cases hne : (line.size != 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, ?_, ?_⟩
        · exact ⟨⟨by simp [PhaseWf]; exact hb, by simp⟩,
            by simp [ByteArray.size_empty, maxHeadersSize], ht, hc, hbs, h3, by simp⟩
        · unfold connPotential FEED_BYTE_SLOPE
          simp only [hdisc, Bool.false_eq_true, ↓reduceIte, ByteArray.size_empty, hph]
          omega
      · simp only [↓reduceIte]
        have ⟨hfEq, hfSt⟩ := failConnWithSteps_spec st st.curReq 400
        rcases hf : failConnWithSteps st st.curReq 400 with ⟨res, stFail⟩
        rw [hf] at hfEq hfSt
        dsimp only at hfEq hfSt ⊢
        rw [← hfEq]
        have hpot0 : connPotential res = 0 := by rw [hfEq]; simp [connPotential, failConn]
        unfold REPLY_CONST_STEPS FEED_BYTE_SLOPE at *
        refine ⟨rfl, ?_, by omega⟩
        rw [hfEq]
        exact failConn_httpMemoryWf st st.curReq 400 hb ht hc hbs h3
    | trailers =>
      dsimp only
      apply stepLineByte_httpMemoryWf_and_amortized st b _ _ hdisc hw
      intro line rawLen hlineLe hraw
      exact processHeaderLine_httpMemoryWf_and_amortized mode st line rawLen false hdisc hw (Or.inr ⟨rfl, hph⟩) hlineLe hraw
    | error =>
      dsimp only
      unfold FEED_BYTE_SLOPE
      exact ⟨rfl, hw, by omega⟩
  · simp only [↓reduceIte]
    unfold FEED_BYTE_SLOPE
    exact ⟨trivial, hw, by omega⟩

private theorem feedListWithSteps_spec (mode : Mode) (bs : List UInt8) (st : ConnState) (tot : Nat)
    (hw : HttpMemoryWf st) :
    let r := bs.foldl (fun p b =>
      ((stepByteWithSteps mode p.1 b).1, p.2 + (stepByteWithSteps mode p.1 b).2)) (st, tot)
    r.1 = bs.foldl (stepByte mode) st ∧
    HttpMemoryWf r.1 ∧
    r.2 + connPotential r.1 ≤ tot + connPotential st + FEED_BYTE_SLOPE * bs.length := by
  induction bs generalizing st tot with
  | nil =>
    simp only [List.foldl, List.length_nil]
    exact ⟨trivial, hw, by omega⟩
  | cons b rest ih =>
    simp only [List.foldl, List.length_cons]
    have ⟨hEq, hwfN, hAm⟩ := stepByteWithSteps_spec mode st b hw
    rw [← hEq]
    have ⟨h1, h2, h3⟩ := ih (stepByteWithSteps mode st b).1 (tot + (stepByteWithSteps mode st b).2) hwfN
    unfold FEED_BYTE_SLOPE at hAm h3 ⊢
    exact ⟨h1, h2, by omega⟩

theorem feedBytesWithSteps_spec (mode : Mode) (st : ConnState) (bs : ByteArray) (hw : HttpMemoryWf st) :
    (feedBytesWithSteps mode st bs).1 = feedBytes mode st bs ∧
    HttpMemoryWf (feedBytesWithSteps mode st bs).1 ∧
    (feedBytesWithSteps mode st bs).2 + connPotential (feedBytesWithSteps mode st bs).1 ≤
      connPotential st + FEED_BYTE_SLOPE * bs.size := by
  unfold feedBytesWithSteps feedBytes
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have h := feedListWithSteps_spec mode bs.data.toList st 0 hw
  have hlen : bs.data.toList.length = bs.size := by
    rw [Array.length_toList]
    rfl
  rw [hlen] at h
  exact ⟨h.1, h.2.1, by omega⟩

theorem feedBytesWithSteps_from_init_spec (mode : Mode) (bs : ByteArray) :
    (feedBytesWithSteps mode {} bs).1 = feedBytes mode {} bs ∧
    (feedBytesWithSteps mode {} bs).2 ≤ FEED_BYTE_SLOPE * bs.size := by
  have ⟨h1, _, h3⟩ := feedBytesWithSteps_spec mode {} bs httpMemoryWf_init
  have hpot0 : connPotential {} = 0 := by
    unfold connPotential
    simp [ByteArray.size_empty]
  exact ⟨h1, by omega⟩

theorem feedChunksWithSteps_from_init_spec (mode : Mode) (chunks : List ByteArray) :
    (feedChunksWithSteps mode {} chunks).1 = feedChunks mode {} chunks ∧
    (feedChunksWithSteps mode {} chunks).2 ≤ FEED_BYTE_SLOPE * (concatChunks chunks).size := by
  have aux : ∀ (cs : List ByteArray) (st : ConnState) (tot : Nat),
      HttpMemoryWf st →
      let r := cs.foldl (fun p c =>
        ((feedBytesWithSteps mode p.1 c).1, p.2 + (feedBytesWithSteps mode p.1 c).2)) (st, tot)
      r.1 = cs.foldl (feedBytes mode) st ∧
      HttpMemoryWf r.1 ∧
      r.2 + connPotential r.1 ≤ tot + connPotential st + FEED_BYTE_SLOPE * (concatChunks cs).size := by
    intro cs
    induction cs with
    | nil =>
      intro st tot hw
      simp only [List.foldl, concatChunks, ByteArray.size_empty]
      exact ⟨trivial, hw, by omega⟩
    | cons c rest ih =>
      intro st tot hw
      simp only [List.foldl]
      have ⟨hEq, hwfN, hAm⟩ := feedBytesWithSteps_spec mode st c hw
      rw [← hEq]
      have ⟨h1, h2, h3⟩ := ih (feedBytesWithSteps mode st c).1 (tot + (feedBytesWithSteps mode st c).2) hwfN
      rw [concatChunks_cons, ByteArray.size_append]
      unfold FEED_BYTE_SLOPE at hAm h3 ⊢
      exact ⟨h1, h2, by omega⟩
  unfold feedChunksWithSteps feedChunks
  have ⟨h1, _, h3⟩ := aux chunks {} 0 httpMemoryWf_init
  have hpot0 : connPotential {} = 0 := by
    unfold connPotential
    simp [ByteArray.size_empty]
  exact ⟨h1, by omega⟩

theorem httpMemoryWf_from_init (mode : Mode) (bs : ByteArray) :
    HttpMemoryWf (feedBytes mode {} bs) := by
  have ⟨h1, h2, _⟩ := feedBytesWithSteps_spec mode {} bs httpMemoryWf_init
  rw [← h1]
  exact h2

theorem http_state_memory_bounds (mode : Mode) (bs : ByteArray) :
    let st := feedBytes mode {} bs
    st.lineBuf.size ≤ maxHeadersSize ∧
    st.curReq.target.size ≤ maxHeadersSize ∧
    st.curReq.hdrConsumed ≤ maxHeadersSize ∧
    st.curReq.headers.size ≤ MAX_HEADER_COUNT ∧
    headersByteSum st.curReq.headers ≤ maxHeadersSize ∧
    st.curReq.body.size ≤ maxBodySize ∧
    requestWorkingBytes st ≤ maxRequestWorkingBytes := by
  have hw := httpMemoryWf_from_init mode bs
  rcases hw with ⟨hconn, hlb, ht, hc, hbs, h3, _⟩
  have hb : (feedBytes mode {} bs).curReq.body.size ≤ maxBodySize :=
    phaseWf_implies_bounded _ _ hconn.1
  have hcnt : (feedBytes mode {} bs).curReq.headers.size ≤ MAX_HEADER_COUNT := by
    unfold MAX_HEADER_COUNT MIN_HEADER_LINE_BYTES maxHeadersSize at *
    omega
  refine ⟨hlb, ht, hc, hcnt, by omega, hb, ?_⟩
  unfold requestWorkingBytes maxRequestWorkingBytes HEADER_ENTRY_OVERHEAD_BYTES
    MAX_HEADER_COUNT MIN_HEADER_LINE_BYTES maxHeadersSize maxBodySize at *
  omega

theorem http_core_limit_bounds (mode : Mode) (bs : ByteArray) (st : ConnState) (line : ByteArray) :
    (bs.size ≤ maxHeadersSize →
      (feedBytesWithSteps mode {} bs).2 ≤ FEED_BYTE_SLOPE * maxHeadersSize) ∧
    (line.size ≤ maxHeadersSize → st.curReq.headers.size = 0 →
      (processControlLineWithSteps st line).2 ≤ CONTROL_LINE_SLOPE * maxHeadersSize + CONTROL_LINE_CONST) ∧
    (line.size ≤ maxHeadersSize → st.curReq.headers.size = 0 →
      (processChunkSizeLineWithSteps st line).2 ≤ CHUNK_SIZE_LINE_SLOPE * maxHeadersSize + CHUNK_SIZE_LINE_CONST) ∧
    FEED_BYTE_SLOPE * maxHeadersSize = 262144 ∧
    CONTROL_LINE_SLOPE * maxHeadersSize + CONTROL_LINE_CONST = 16406 ∧
    CHUNK_SIZE_LINE_SLOPE * maxHeadersSize + CHUNK_SIZE_LINE_CONST = 32792 ∧
    MAX_HEADER_COUNT = 2730 ∧
    DEFAULT_HTTP_THREADS = 16 ∧
    DEFAULT_HTTP_SERVER_TIMEOUT = 30 ∧
    maxHeaderOnlyWorkingBytes = 199296 ∧
    maxRequestWorkingBytes = 33753728 ∧
    serverDefaultWorkingBytes DEFAULT_MAX_HTTP_CONNECTIONS DEFAULT_HTTP_WORKQUEUE = 2701346816 := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro hbs
    have ⟨_, hst⟩ := feedBytesWithSteps_from_init_spec mode bs
    unfold FEED_BYTE_SLOPE maxHeadersSize at *
    omega
  · intro hline hh0
    have ⟨_, hst⟩ := processControlLineWithSteps_spec st line
    have hbs0 := headersByteSum_eq_zero_of_size_zero st.curReq.headers hh0
    unfold CONTROL_LINE_SLOPE CONTROL_LINE_CONST maxHeadersSize at *
    omega
  · intro hline hh0
    have ⟨_, hst⟩ := processChunkSizeLineWithSteps_spec st line
    have hbs0 := headersByteSum_eq_zero_of_size_zero st.curReq.headers hh0
    unfold CHUNK_SIZE_LINE_SLOPE CHUNK_SIZE_LINE_CONST maxHeadersSize at *
    omega

theorem http_header_only_working_bytes_bound (mode : Mode) (bs : ByteArray) :
    let st := feedBytes mode {} bs
    st.lineBuf.size + st.curReq.target.size + headersByteSum st.curReq.headers +
      st.curReq.headers.size * HEADER_ENTRY_OVERHEAD_BYTES ≤ maxHeaderOnlyWorkingBytes := by
  have h := http_state_memory_bounds mode bs
  rcases h with ⟨hlb, ht, _, hcnt, hbs, _, _⟩
  unfold maxHeaderOnlyWorkingBytes HEADER_ENTRY_OVERHEAD_BYTES MAX_HEADER_COUNT
    MIN_HEADER_LINE_BYTES maxHeadersSize at *
  omega

private theorem foldl_requestWorkingBytes_le (mode : Mode) :
    ∀ (reqs : List ByteArray) (init : Nat),
      reqs.foldl (fun acc bs => acc + requestWorkingBytes (feedBytes mode {} bs)) init ≤
        init + reqs.length * maxRequestWorkingBytes
  | [], init => by simp
  | bs :: rest, init => by
    simp only [List.foldl_cons, List.length_cons]
    have h1 : requestWorkingBytes (feedBytes mode {} bs) ≤ maxRequestWorkingBytes :=
      (http_state_memory_bounds mode bs).2.2.2.2.2.2
    have ih := foldl_requestWorkingBytes_le mode rest (init + requestWorkingBytes (feedBytes mode {} bs))
    have hmul : (rest.length + 1) * maxRequestWorkingBytes =
        rest.length * maxRequestWorkingBytes + maxRequestWorkingBytes := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem http_server_default_working_bytes_bound (mode : Mode) (reqs : List ByteArray)
    (hlen : reqs.length ≤ DEFAULT_MAX_HTTP_CONNECTIONS + DEFAULT_HTTP_WORKQUEUE) :
    reqs.foldl (fun acc bs => acc + requestWorkingBytes (feedBytes mode {} bs)) 0 +
      DEFAULT_MAX_HTTP_CONNECTIONS * HTTP_RECV_BUF_SIZE ≤
        serverDefaultWorkingBytes DEFAULT_MAX_HTTP_CONNECTIONS DEFAULT_HTTP_WORKQUEUE := by
  have hfold := foldl_requestWorkingBytes_le mode reqs 0
  have hmul : reqs.length * maxRequestWorkingBytes ≤
      (DEFAULT_MAX_HTTP_CONNECTIONS + DEFAULT_HTTP_WORKQUEUE) * maxRequestWorkingBytes :=
    Nat.mul_le_mul_right maxRequestWorkingBytes hlen
  unfold serverDefaultWorkingBytes
  omega

private def minCtrlLineBytes : ByteArray := strBytes "GET / HTTP/1.1\n"
private def minHdrLineBytes : ByteArray := strBytes "a:\n"

private def repeatByteArray (unit : ByteArray) : Nat → ByteArray
  | 0 => ByteArray.empty
  | k + 1 => repeatByteArray unit k ++ unit

private def anyByteFuel (bs : ByteArray) (p : UInt8 → Bool) (i : Nat) : Nat → Bool
  | 0 => false
  | k + 1 =>
    if h : i < bs.size then
      if p bs[i] then true else anyByteFuel bs p (i + 1) k
    else
      false

private theorem anyByteAux_eq_fuel (bs : ByteArray) (p : UInt8 → Bool) :
    ∀ k i, bs.size - i ≤ k → anyByteAux bs p i = anyByteFuel bs p i k
  | 0, i, hk => by
    rw [anyByteAux]; simp [anyByteFuel, show ¬(i < bs.size) by omega]
  | k + 1, i, hk => by
    rw [anyByteAux]; unfold anyByteFuel
    by_cases hlt : i < bs.size
    · simp only [hlt, ↓reduceDIte]
      split
      · rfl
      · exact anyByteAux_eq_fuel bs p k (i + 1) (by omega)
    · simp [hlt]

private def findByteFuel (bs : ByteArray) (c : UInt8) (i : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    if h : i < bs.size then
      if bs[i] == c then some i else findByteFuel bs c (i + 1) k
    else
      none

private theorem findByteAux_eq_fuel (bs : ByteArray) (c : UInt8) :
    ∀ k i, bs.size - i ≤ k → findByteAux bs c i = findByteFuel bs c i k
  | 0, i, hk => by
    rw [findByteAux]; simp [findByteFuel, show ¬(i < bs.size) by omega]
  | k + 1, i, hk => by
    rw [findByteAux]; unfold findByteFuel
    by_cases hlt : i < bs.size
    · simp only [hlt, ↓reduceDIte]
      split
      · rfl
      · exact findByteAux_eq_fuel bs c k (i + 1) (by omega)
    · simp [hlt]

private theorem anyByte_minHdr :
    anyByte ((ByteArray.empty.push 0x61).push 0x3a)
      (fun c => c == 0x0d || c == 0x0a || c == 0x00) = false := by
  unfold anyByte
  rw [anyByteAux_eq_fuel _ _ 2 0 (by decide)]
  decide

private theorem findByte_minHdr :
    findByte ((ByteArray.empty.push 0x61).push 0x3a) 0x3a = some 1 := by
  unfold findByte
  rw [findByteAux_eq_fuel _ _ 2 0 (by decide)]
  decide

private theorem anyByte_minHdrKey :
    anyByte (((ByteArray.empty.push 0x61).push 0x3a).extract 0 1) isSpaceByte = false := by
  unfold anyByte
  rw [anyByteAux_eq_fuel _ _ 1 0 (by decide)]
  decide

private theorem feedBytes_minHdrLine (mode : Mode) (st : ConnState)
    (hdisc : st.disconnect = false) (hlb : st.lineBuf = ByteArray.empty)
    (hph : st.curReq.phase = .needsHeaders)
    (hcons : st.curReq.hdrConsumed + 3 ≤ maxHeadersSize) :
    let st' := feedBytes mode st minHdrLineBytes
    st'.disconnect = false ∧
    st'.lineBuf = ByteArray.empty ∧
    st'.curReq.phase = .needsHeaders ∧
    st'.curReq.headers.size = st.curReq.headers.size + 1 ∧
    st'.curReq.hdrConsumed = st.curReq.hdrConsumed + 3 := by
  have hdata : minHdrLineBytes.data.toList = [0x61, 0x3a, 0x0a] := by decide
  have hst1 : stepByte mode st 0x61 = { st with lineBuf := ByteArray.empty.push 0x61 } := by
    simp [stepByte, stepLineByte, hdisc, hph, hlb, maxHeadersSize]
  have hst2 : stepByte mode { st with lineBuf := ByteArray.empty.push 0x61 } 0x3a =
      { st with lineBuf := (ByteArray.empty.push 0x61).push 0x3a } := by
    simp [stepByte, stepLineByte, hdisc, hph, maxHeadersSize]
  have hstrip : stripTrailingCR ((ByteArray.empty.push 0x61).push 0x3a) =
      (ByteArray.empty.push 0x61).push 0x3a := by decide
  have hlineSz : ((ByteArray.empty.push 0x61).push 0x3a).size = 2 := by decide
  have hkeySz : (((ByteArray.empty.push 0x61).push 0x3a).extract 0 1).size = 1 := by decide
  have hcons' : ¬(st.curReq.hdrConsumed + 3 > maxHeadersSize) := by omega
  unfold feedBytes
  rw [← Array.foldl_toList, hdata]
  simp only [List.foldl_cons, List.foldl_nil, hst1, hst2]
  simp [stepByte, stepLineByte, hdisc, hph, hstrip, loadHeaders,
    hcons', hlineSz, anyByte_minHdr, findByte_minHdr, anyByte_minHdrKey, hkeySz]

private theorem feedBytes_repeat_minHdrLine (mode : Mode) (st : ConnState)
    (hdisc : st.disconnect = false) (hlb : st.lineBuf = ByteArray.empty)
    (hph : st.curReq.phase = .needsHeaders) :
    ∀ k : Nat, st.curReq.hdrConsumed + 3 * k ≤ maxHeadersSize →
      let st' := feedBytes mode st (repeatByteArray minHdrLineBytes k)
      st'.disconnect = false ∧
      st'.lineBuf = ByteArray.empty ∧
      st'.curReq.phase = .needsHeaders ∧
      st'.curReq.headers.size = st.curReq.headers.size + k ∧
      st'.curReq.hdrConsumed = st.curReq.hdrConsumed + 3 * k
  | 0, _ => by
    simp only [repeatByteArray, feedBytes, ByteArray.empty, ByteArray.emptyWithCapacity,
      Nat.add_zero, Nat.mul_zero]
    exact ⟨hdisc, hlb, hph, rfl, rfl⟩
  | k + 1, hk => by
    have ih := feedBytes_repeat_minHdrLine mode st hdisc hlb hph k (by omega)
    rcases ih with ⟨hd1, hlb1, hph1, hsz1, hcons1⟩
    simp only [repeatByteArray]
    rw [← feedBytes_append]
    have hstep := feedBytes_minHdrLine mode (feedBytes mode st (repeatByteArray minHdrLineBytes k))
      hd1 hlb1 hph1 (by omega)
    rcases hstep with ⟨hd2, hlb2, hph2, hsz2, hcons2⟩
    exact ⟨hd2, hlb2, hph2, by omega, by omega⟩

private def splitByteFuel (bs : ByteArray) (sep : UInt8) (start i : Nat) (acc : Array ByteArray) :
    Nat → Array ByteArray
  | 0 => acc.push (bs.extract start bs.size)
  | k + 1 =>
    if h : i < bs.size then
      if bs[i] == sep then
        splitByteFuel bs sep (i + 1) (i + 1) (acc.push (bs.extract start i)) k
      else
        splitByteFuel bs sep start (i + 1) acc k
    else
      acc.push (bs.extract start bs.size)

private theorem splitByteAux_eq_fuel (bs : ByteArray) (sep : UInt8) :
    ∀ k start i acc, bs.size - i ≤ k →
      splitByteAux bs sep start i acc = splitByteFuel bs sep start i acc k
  | 0, start, i, acc, hk => by
    rw [splitByteAux]
    simp [splitByteFuel, show ¬(i < bs.size) by omega]
  | k + 1, start, i, acc, hk => by
    rw [splitByteAux]
    unfold splitByteFuel
    by_cases hlt : i < bs.size
    · simp only [hlt, ↓reduceDIte]
      split
      · exact splitByteAux_eq_fuel bs sep k (i + 1) (i + 1) (acc.push (bs.extract start i)) (by omega)
      · exact splitByteAux_eq_fuel bs sep k start (i + 1) acc (by omega)
    · simp [hlt]

private theorem feedBytes_minCtrlLine :
    let st0 := feedBytes .strictRfc {} minCtrlLineBytes
    st0.disconnect = false ∧
    st0.lineBuf = ByteArray.empty ∧
    st0.curReq.phase = .needsHeaders ∧
    st0.curReq.headers.size = 0 ∧
    st0.curReq.hdrConsumed = 0 := by
  let line : ByteArray := strBytes "GET / HTTP/1.1"
  have hsplit : minCtrlLineBytes = line ++ (ByteArray.empty.push 0x0a) := by decide
  have hprefix : feedBytes .strictRfc {} line = { lineBuf := line } := by
    have hdata : line.data.toList =
        [0x47, 0x45, 0x54, 0x20, 0x2f, 0x20, 0x48, 0x54, 0x54, 0x50, 0x2f, 0x31, 0x2e, 0x31] := by
      decide
    unfold feedBytes
    rw [← Array.foldl_toList, hdata]
    simp only [List.foldl_cons, List.foldl_nil]
    have stepPush : ∀ (lb : ByteArray) (b : UInt8),
        b ≠ 0x0a → lb.size + 1 ≤ maxHeadersSize →
        stepByte .strictRfc { lineBuf := lb } b = { lineBuf := lb.push b } := by
      intro lb b hne hle
      have hb : (b == 0x0a) = false := by simp [hne]
      have hsz : ¬(maxHeadersSize < lb.size + 1) := by omega
      simp [stepByte, stepLineByte, hb, ByteArray.size_push, hsz]
    repeat (rw [stepPush _ _ (by decide) (by decide)])
    rfl
  have hnlData : (ByteArray.empty.push 0x0a).data.toList = [0x0a] := by decide
  have hfeed : feedBytes .strictRfc {} minCtrlLineBytes =
      loadControlData { lineBuf := line } line := by
    rw [hsplit, ← feedBytes_append, hprefix]
    unfold feedBytes
    rw [← Array.foldl_toList, hnlData]
    simp only [List.foldl_cons, List.foldl_nil, stepByte, stepLineByte]
    have hstrip : stripTrailingCR line = line := by decide
    simp [hstrip]
  have hlineSz : ¬(line.size < minRequestLineLen) := by decide
  have hnul : anyByte line (fun c => c == 0x00) = false := by
    unfold anyByte
    rw [anyByteAux_eq_fuel line _ 14 0 (by decide)]
    decide
  have hparts : splitByte line 0x20 = #[strBytes "GET", strBytes "/", strBytes "HTTP/1.1"] := by
    unfold splitByte
    rw [splitByteAux_eq_fuel line 0x20 14 0 0 #[] (by decide)]
    decide
  dsimp only
  rw [hfeed]
  unfold loadControlData
  simp only [hlineSz, hnul, Bool.false_eq_true, ↓reduceIte, hparts]
  have h3 : (#[strBytes "GET", strBytes "/", strBytes "HTTP/1.1"]).size = 3 := rfl
  have hver : parseVersion (strBytes "HTTP/1.1") = some ⟨1, 1⟩ := by decide
  simp [h3, hver]

theorem http_max_header_count_tight :
    ∃ x : Mode × ByteArray, (feedBytes x.1 {} x.2).curReq.headers.size = MAX_HEADER_COUNT := by
  rcases feedBytes_minCtrlLine with ⟨hd0, hlb0, hph0, hsz0, hcons0⟩
  have hle : (feedBytes .strictRfc {} minCtrlLineBytes).curReq.hdrConsumed + 3 * MAX_HEADER_COUNT ≤ maxHeadersSize := by
    rw [hcons0]
    decide
  have hrep := feedBytes_repeat_minHdrLine .strictRfc (feedBytes .strictRfc {} minCtrlLineBytes)
    hd0 hlb0 hph0 MAX_HEADER_COUNT hle
  refine ⟨(.strictRfc, minCtrlLineBytes ++ repeatByteArray minHdrLineBytes MAX_HEADER_COUNT), ?_⟩
  dsimp only
  rw [← feedBytes_append]
  have hsz := hrep.2.2.2.1
  omega

theorem http_max_headers_parse_steps_bound (mode : Mode) (bs : ByteArray)
    (h : bs.size ≤ maxHeadersSize) :
    (feedBytesWithSteps mode {} bs).2 ≤ 262144 :=
  (http_core_limit_bounds mode bs {} ByteArray.empty).2.2.2.1 ▸
    (http_core_limit_bounds mode bs {} ByteArray.empty).1 h

theorem http_max_control_line_steps_bound (st : ConnState) (line : ByteArray)
    (h : line.size ≤ maxHeadersSize ∧ st.curReq.headers.size = 0) :
    (processControlLineWithSteps st line).2 ≤ 16406 :=
  (http_core_limit_bounds .strictRfc ByteArray.empty st line).2.2.2.2.1 ▸
    (http_core_limit_bounds .strictRfc ByteArray.empty st line).2.1 h.1 h.2

theorem http_max_chunk_size_line_steps_bound (st : ConnState) (line : ByteArray)
    (h : line.size ≤ maxHeadersSize ∧ st.curReq.headers.size = 0) :
    (processChunkSizeLineWithSteps st line).2 ≤ 32792 :=
  (http_core_limit_bounds .strictRfc ByteArray.empty st line).2.2.2.2.2.1 ▸
    (http_core_limit_bounds .strictRfc ByteArray.empty st line).2.2.1 h.1 h.2

theorem http_max_header_count_bound (x : Mode × ByteArray) :
    (feedBytes x.1 {} x.2).curReq.headers.size ≤ MAX_HEADER_COUNT :=
  (http_state_memory_bounds x.1 x.2).2.2.2.1

theorem http_max_request_working_bytes_bound (mode : Mode) (bs : ByteArray) :
    requestWorkingBytes (feedBytes mode {} bs) ≤ maxRequestWorkingBytes :=
  (http_state_memory_bounds mode bs).2.2.2.2.2.2

end HttpSpec
