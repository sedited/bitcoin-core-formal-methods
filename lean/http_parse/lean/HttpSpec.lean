namespace HttpSpec

def maxHeadersSize : Nat := 8192
def maxBodySize : Nat := 33554432
def minRequestLineLen : Nat := 14
def u64Max : Nat := 18446744073709551615

inductive Mode where
  | strictRfc
  | coreCompat
  deriving DecidableEq, BEq

inductive Method where
  | unknown
  | get
  | post
  | head
  | put
  deriving DecidableEq, BEq

def Method.toUInt8 : Method → UInt8
  | .unknown => 0
  | .get => 1
  | .post => 2
  | .head => 3
  | .put => 4

structure Version where
  major : Nat := 1
  minor : Nat := 1
  deriving DecidableEq, BEq

structure Header where
  key : ByteArray
  val : ByteArray
  deriving DecidableEq, BEq

inductive Framing where
  | chunked
  | contentLength
  | framingError
  deriving DecidableEq, BEq

inductive Phase where
  | init
  | needsHeaders
  | clBody (expected : Nat)
  | chunkSize
  | chunkData (size : Nat) (read : Nat)
  | chunkCrlf
  | trailers
  | error
  deriving DecidableEq, BEq

def Phase.toReqStateUInt8 : Phase → UInt8
  | .init => 0
  | .needsHeaders => 1
  | .clBody _ => 2
  | .chunkSize => 2
  | .chunkData _ _ => 2
  | .chunkCrlf => 2
  | .trailers => 2
  | .error => 4

structure Request where
  method : Method := .unknown
  target : ByteArray := ByteArray.empty
  version : Version := {}
  headers : Array Header := #[]
  hdrConsumed : Nat := 0
  body : ByteArray := ByteArray.empty
  phase : Phase := .init
  deriving DecidableEq, BEq

structure CompletedRequest where
  method : Method
  target : ByteArray
  version : Version
  headers : Array Header
  body : ByteArray
  replyStatus : Nat
  replyKeepAlive : Bool
  deriving DecidableEq, BEq

structure ErrorEvent where
  status : Nat
  version : Version
  replyKeepAlive : Bool
  deriving DecidableEq, BEq

structure ConnState where
  lineBuf : ByteArray := ByteArray.empty
  curReq : Request := {}
  disconnect : Bool := false
  keepAlive : Bool := false
  completed : Array CompletedRequest := #[]
  error : Option ErrorEvent := none
  sentWire : ByteArray := ByteArray.empty
  deriving DecidableEq, BEq

def strBytes (s : String) : ByteArray :=
  ByteArray.mk (s.toList.map (fun c => UInt8.ofNat c.toNat)).toArray

def teKeyBytes : ByteArray := strBytes "Transfer-Encoding"
def clKeyBytes : ByteArray := strBytes "Content-Length"
def connKeyBytes : ByteArray := strBytes "Connection"
def chunkedBytes : ByteArray := strBytes "chunked"
def keepAliveBytes : ByteArray := strBytes "keep-alive"
def closeBytes : ByteArray := strBytes "close"
def ctKeyBytes : ByteArray := strBytes "Content-Type"
def fixedDateBytes : ByteArray := strBytes "Thu, 01 Jan 1970 00:00:01 GMT"

def asciiLower (b : UInt8) : UInt8 :=
  if 65 ≤ b && b ≤ 90 then b + 32 else b

def asciiEqIgnoreCaseAux (a b : ByteArray) (i : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if h : i < a.size then
      if h2 : i < b.size then
        if asciiLower a[i] == asciiLower b[i] then
          asciiEqIgnoreCaseAux a b (i + 1) k
        else
          false
      else
        false
    else
      true

def asciiEqIgnoreCase (a b : ByteArray) : Bool :=
  if a.size == b.size then asciiEqIgnoreCaseAux a b 0 a.size else false

def isSpaceByte (b : UInt8) : Bool :=
  b == 0x20 || b == 0x0c || b == 0x0a || b == 0x0d || b == 0x09 || b == 0x0b

def findFirstNotSpace (bs : ByteArray) (i : Nat) : Nat :=
  if h : i < bs.size then
    if isSpaceByte bs[i] then findFirstNotSpace bs (i + 1) else i
  else
    bs.size
termination_by bs.size - i

def findLastNotSpace (bs : ByteArray) (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | k + 1 =>
    if h : k < bs.size then
      if isSpaceByte bs[k] then findLastNotSpace bs k else k + 1
    else
      findLastNotSpace bs k

def trimBytes (bs : ByteArray) : ByteArray :=
  let lo := findFirstNotSpace bs 0
  if lo ≥ bs.size then
    ByteArray.empty
  else
    let hi := findLastNotSpace bs bs.size
    bs.extract lo hi

def findByteAux (bs : ByteArray) (c : UInt8) (i : Nat) : Option Nat :=
  if h : i < bs.size then
    if bs[i] == c then some i else findByteAux bs c (i + 1)
  else
    none
termination_by bs.size - i

def findByte (bs : ByteArray) (c : UInt8) : Option Nat :=
  findByteAux bs c 0

def anyByteAux (bs : ByteArray) (p : UInt8 → Bool) (i : Nat) : Bool :=
  if h : i < bs.size then
    if p bs[i] then true else anyByteAux bs p (i + 1)
  else
    false
termination_by bs.size - i

def anyByte (bs : ByteArray) (p : UInt8 → Bool) : Bool :=
  anyByteAux bs p 0

def splitByteAux (bs : ByteArray) (sep : UInt8) (start i : Nat) (acc : Array ByteArray) : Array ByteArray :=
  if h : i < bs.size then
    if bs[i] == sep then
      splitByteAux bs sep (i + 1) (i + 1) (acc.push (bs.extract start i))
    else
      splitByteAux bs sep start (i + 1) acc
  else
    acc.push (bs.extract start bs.size)
termination_by bs.size - i

def splitByte (bs : ByteArray) (sep : UInt8) : Array ByteArray :=
  splitByteAux bs sep 0 0 #[]

def bytesStartsWith (bs pref : ByteArray) : Bool :=
  if bs.size < pref.size then false
  else bs.extract 0 pref.size == pref

def parseDecAux (bs : ByteArray) (i acc : Nat) : Option Nat :=
  if h : i < bs.size then
    let b := bs[i]
    if 48 ≤ b && b ≤ 57 then
      let acc' := acc * 10 + (b.toNat - 48)
      if acc' > u64Max then none else parseDecAux bs (i + 1) acc'
    else
      none
  else
    some acc
termination_by bs.size - i

def parseUint64Dec (bs : ByteArray) : Option Nat :=
  if bs.size == 0 then none else parseDecAux bs 0 0

def hexVal (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b.toNat - 48)
  else if 97 ≤ b && b ≤ 102 then some (b.toNat - 87)
  else if 65 ≤ b && b ≤ 70 then some (b.toNat - 55)
  else none

def parseHexAux (bs : ByteArray) (i acc : Nat) : Option Nat :=
  if h : i < bs.size then
    match hexVal bs[i] with
    | none => none
    | some d =>
      let acc' := acc * 16 + d
      if acc' > u64Max then none else parseHexAux bs (i + 1) acc'
  else
    some acc
termination_by bs.size - i

def parseUint64Hex (bs : ByteArray) : Option Nat :=
  if bs.size == 0 then none else parseHexAux bs 0 0

def findFirstHeaderAux (hdrs : Array Header) (key : ByteArray) (i : Nat) : Option ByteArray :=
  if h : i < hdrs.size then
    if asciiEqIgnoreCase key hdrs[i].key then some hdrs[i].val
    else findFirstHeaderAux hdrs key (i + 1)
  else
    none
termination_by hdrs.size - i

def findFirstHeader (hdrs : Array Header) (key : ByteArray) : Option ByteArray :=
  findFirstHeaderAux hdrs key 0

def findAllHeaders (hdrs : Array Header) (key : ByteArray) : Array ByteArray :=
  hdrs.foldl (fun acc h => if asciiEqIgnoreCase key h.key then acc.push h.val else acc) #[]

def removeAllHeaders (hdrs : Array Header) (key : ByteArray) : Array Header :=
  hdrs.filter (fun h => !asciiEqIgnoreCase key h.key)

def isAmbiguousTeHeaders (hdrs : Array Header) : Bool :=
  let te := findAllHeaders hdrs teKeyBytes
  let cl := findAllHeaders hdrs clKeyBytes
  if h : 0 < te.size then
    cl.size > 0 || te.size != 1 || !asciiEqIgnoreCase te[0] chunkedBytes
  else
    false

def classifyFraming (mode : Mode) (hdrs : Array Header) : Framing :=
  let te := findAllHeaders hdrs teKeyBytes
  match mode with
  | .coreCompat =>
    if h : 0 < te.size then
      if asciiEqIgnoreCase te[0] chunkedBytes then .chunked else .contentLength
    else
      .contentLength
  | .strictRfc =>
    let cl := findAllHeaders hdrs clKeyBytes
    if h : 0 < te.size then
      if cl.size > 0 then .framingError
      else if te.size == 1 && asciiEqIgnoreCase te[0] chunkedBytes then .chunked
      else .framingError
    else
      .contentLength

def allEqualBytesAux (xs : Array ByteArray) (first : ByteArray) (i : Nat) : Bool :=
  if h : i < xs.size then
    if xs[i] == first then allEqualBytesAux xs first (i + 1) else false
  else
    true
termination_by xs.size - i

def statusReason : Nat → String
  | 200 => "OK"
  | 204 => "No Content"
  | 400 => "Bad Request"
  | 401 => "Unauthorized"
  | 403 => "Forbidden"
  | 404 => "Not Found"
  | 405 => "Method Not Allowed"
  | 413 => "Content too large"
  | 500 => "Internal Server Error"
  | 503 => "Service Unavailable"
  | _ => ""

def stringifyHeaders (hdrs : Array Header) : ByteArray :=
  let init := hdrs.foldl (fun acc h => acc ++ h.key ++ strBytes ": " ++ h.val ++ strBytes "\r\n") ByteArray.empty
  init ++ strBytes "\r\n"

def buildReply (req : Request) (preHdrs : Array Header) (status : Nat) (replyBody : ByteArray) : Bool × ByteArray :=
  let needsBody := status != 204 && (status < 100 || status >= 200)
  let connHdr := findFirstHeader req.headers connKeyBytes
  let (hdrs1, keepAlive1, needsCL1) :=
    if req.version.major == 1 then
      let (h0, ka0, ncl0) :=
        if req.version.minor == 0 then
          match connHdr with
          | some v =>
            if asciiEqIgnoreCase v keepAliveBytes then
              (preHdrs.push ⟨connKeyBytes, keepAliveBytes⟩, true, needsBody)
            else
              (preHdrs, false, false)
          | none => (preHdrs, false, false)
        else
          (preHdrs, false, false)
      if req.version.minor >= 1 then
        (h0.push ⟨strBytes "Date", fixedDateBytes⟩, true, if needsBody then true else ncl0)
      else
        (h0, ka0, ncl0)
    else
      (preHdrs, false, false)
  let hdrs2 :=
    if needsCL1 then
      hdrs1.push ⟨clKeyBytes, strBytes (toString replyBody.size)⟩
    else
      hdrs1
  let hdrs3 :=
    if needsBody && (findFirstHeader hdrs2 ctKeyBytes).isNone then
      hdrs2.push ⟨ctKeyBytes, strBytes "text/html; charset=ISO-8859-1"⟩
    else
      hdrs2
  let (hdrs4, keepAlive2) :=
    match connHdr with
    | some v =>
      if asciiEqIgnoreCase v closeBytes then
        ((removeAllHeaders hdrs3 connKeyBytes).push ⟨connKeyBytes, closeBytes⟩, false)
      else
        (hdrs3, keepAlive1)
    | none => (hdrs3, keepAlive1)
  let statusLine :=
    strBytes ("HTTP/" ++ toString req.version.major ++ "." ++ toString req.version.minor ++ " " ++ toString status ++ " " ++ statusReason status ++ "\r\n")
  let wire := statusLine ++ stringifyHeaders hdrs4 ++ replyBody
  (keepAlive2, wire)

def chooseReplySpec (req : Request) : Array Header × Nat × ByteArray :=
  if req.method == .unknown then
    (#[⟨strBytes "Cache-Control", strBytes "no-store"⟩], 405, ByteArray.empty)
  else if bytesStartsWith req.target (strBytes "/204") then
    (#[], 204, ByteArray.empty)
  else if bytesStartsWith req.target (strBytes "/100") then
    (#[], 100, ByteArray.empty)
  else if bytesStartsWith req.target (strBytes "/ct") then
    (#[⟨ctKeyBytes, strBytes "application/json"⟩], 200, strBytes "ok")
  else if req.method == .head then
    (#[], 200, ByteArray.empty)
  else
    (#[], 200, strBytes "ok")

def failConn (st : ConnState) (req : Request) (status : Nat) : ConnState :=
  let (ka, wire) := buildReply req #[⟨strBytes "Cache-Control", strBytes "no-store"⟩] status ByteArray.empty
  { lineBuf := ByteArray.empty
    curReq := { req with phase := .error }
    disconnect := true
    keepAlive := ka
    completed := st.completed
    error := some ⟨status, req.version, ka⟩
    sentWire := st.sentWire ++ wire }

def completeRequest (st : ConnState) (req : Request) : ConnState :=
  let (preHdrs, status, replyBody) := chooseReplySpec req
  let (ka, wire) := buildReply req preHdrs status replyBody
  let comp : CompletedRequest :=
    { method := req.method
      target := req.target
      version := req.version
      headers := req.headers
      body := req.body
      replyStatus := status
      replyKeepAlive := ka }
  { lineBuf := ByteArray.empty
    curReq := {}
    disconnect := !ka
    keepAlive := ka
    completed := st.completed.push comp
    error := st.error
    sentWire := st.sentWire ++ wire }

def stripTrailingCR (bs : ByteArray) : ByteArray :=
  if h : 0 < bs.size then
    if bs[bs.size - 1] == 0x0d then bs.extract 0 (bs.size - 1) else bs
  else
    bs

def parseMethod (bs : ByteArray) : Method :=
  if bs == strBytes "GET" then .get
  else if bs == strBytes "POST" then .post
  else if bs == strBytes "HEAD" then .head
  else if bs == strBytes "PUT" then .put
  else .unknown

def parseVersion (bs : ByteArray) : Option Version :=
  if h : bs.size = 8 then
    if bs.extract 0 5 == strBytes "HTTP/" && bs[5] == 0x31 && bs[6] == 0x2e then
      let m := bs[7]
      if 48 ≤ m && m ≤ 57 then some ⟨1, m.toNat - 48⟩ else none
    else
      none
  else
    none

def finishHeaders (mode : Mode) (st : ConnState) (req : Request) : ConnState :=
  match classifyFraming mode req.headers with
  | .framingError => failConn st req 400
  | .chunked =>
    { st with lineBuf := ByteArray.empty, curReq := { req with phase := .chunkSize } }
  | .contentLength =>
    let clVals := findAllHeaders req.headers clKeyBytes
    if h : 0 < clVals.size then
      let first := clVals[0]
      if !allEqualBytesAux clVals first 1 then
        failConn st req 400
      else
        match parseUint64Dec first with
        | none => failConn st req 400
        | some cl =>
          if cl > maxBodySize then
            failConn st req 413
          else if cl == 0 then
            completeRequest st req
          else
            { st with lineBuf := ByteArray.empty, curReq := { req with phase := .clBody cl } }
    else
      completeRequest st req

def loadHeaders (mode : Mode) (st : ConnState) (req : Request) (line : ByteArray) (rawLen : Nat) (write : Bool) : ConnState :=
  let consumed' := req.hdrConsumed + rawLen
  if consumed' > maxHeadersSize then
    failConn st req 400
  else if line.size == 0 then
    let req' := { req with hdrConsumed := consumed' }
    if write then
      finishHeaders mode st req'
    else
      completeRequest st req'
  else if anyByte line (fun c => c == 0x0d || c == 0x0a || c == 0x00) then
    failConn st req 400
  else
    match findByte line 0x3a with
    | none => failConn st req 400
    | some colonPos =>
      let key := line.extract 0 colonPos
      if anyByte key isSpaceByte || key.size == 0 then
        failConn st req 400
      else
        let val := trimBytes (line.extract (colonPos + 1) line.size)
        let hdrs' := if write then req.headers.push ⟨key, val⟩ else req.headers
        { st with lineBuf := ByteArray.empty, curReq := { req with headers := hdrs', hdrConsumed := consumed' } }

def loadControlData (st : ConnState) (line : ByteArray) : ConnState :=
  let req := st.curReq
  if line.size < minRequestLineLen then
    failConn st req 400
  else if anyByte line (fun c => c == 0x00) then
    failConn st req 400
  else
    let parts := splitByte line 0x20
    if h : parts.size = 3 then
      match parseVersion parts[2] with
      | none => failConn st req 400
      | some ver =>
        let req' :=
          { req with
            method := parseMethod parts[0]
            target := parts[1]
            version := ver
            phase := .needsHeaders }
        { st with lineBuf := ByteArray.empty, curReq := req' }
    else
      failConn st req 400

def processChunkSizeLine (st : ConnState) (line : ByteArray) : ConnState :=
  let req := st.curReq
  let noExt :=
    match findByte line 0x3b with
    | some p => line.extract 0 p
    | none => line
  match parseUint64Hex (trimBytes noExt) with
  | none => failConn st req 400
  | some sz =>
    if req.body.size > maxBodySize || sz > maxBodySize - req.body.size then
      failConn st req 413
    else if sz == 0 then
      { st with lineBuf := ByteArray.empty, curReq := { req with phase := .trailers } }
    else
      { st with lineBuf := ByteArray.empty, curReq := { req with phase := .chunkData sz 0 } }

def stepLineByte (st : ConnState) (b : UInt8) (onLine : ConnState → ByteArray → Nat → ConnState) : ConnState :=
  if b == 0x0a then
    let rawLen := st.lineBuf.size + 1
    let line := stripTrailingCR st.lineBuf
    onLine st line rawLen
  else
    let lb := st.lineBuf.push b
    if lb.size > maxHeadersSize then
      failConn st st.curReq 400
    else
      { st with lineBuf := lb }

def stepByte (mode : Mode) (st : ConnState) (b : UInt8) : ConnState :=
  if st.disconnect then
    st
  else
    match st.curReq.phase with
    | .init =>
      stepLineByte st b (fun s line _ => loadControlData s line)
    | .needsHeaders =>
      stepLineByte st b (fun s line rawLen => loadHeaders mode s s.curReq line rawLen true)
    | .clBody expected =>
      let body' := st.curReq.body.push b
      let req' := { st.curReq with body := body' }
      if body'.size == expected then
        completeRequest st req'
      else
        { st with curReq := req' }
    | .chunkSize =>
      stepLineByte st b (fun s line _ => processChunkSizeLine s line)
    | .chunkData sz read =>
      let body' := st.curReq.body.push b
      let read' := read + 1
      let phase' := if read' == sz then Phase.chunkCrlf else Phase.chunkData sz read'
      { st with curReq := { st.curReq with body := body', phase := phase' } }
    | .chunkCrlf =>
      stepLineByte st b (fun s line _ =>
        if line.size != 0 then failConn s s.curReq 400
        else { s with lineBuf := ByteArray.empty, curReq := { s.curReq with phase := .chunkSize } })
    | .trailers =>
      stepLineByte st b (fun s line rawLen => loadHeaders mode s s.curReq line rawLen false)
    | .error =>
      st

def feedBytes (mode : Mode) (st : ConnState) (bs : ByteArray) : ConnState :=
  bs.data.foldl (stepByte mode) st

def concatChunks (chunks : List ByteArray) : ByteArray :=
  chunks.foldl (fun acc c => acc ++ c) ByteArray.empty

def feedChunks (mode : Mode) (st : ConnState) (chunks : List ByteArray) : ConnState :=
  chunks.foldl (feedBytes mode) st

def PhaseWf (p : Phase) (bodyLen : Nat) : Prop :=
  match p with
  | .clBody expected => expected ≤ maxBodySize ∧ bodyLen < expected
  | .chunkData sz read => sz > 0 ∧ read < sz ∧ bodyLen + (sz - read) ≤ maxBodySize
  | _ => bodyLen ≤ maxBodySize

def ConnWf (st : ConnState) : Prop :=
  PhaseWf st.curReq.phase st.curReq.body.size ∧
  (st.curReq.phase = .init ∨ st.curReq.phase = .needsHeaders → st.curReq.body.size = 0)

theorem disconnect_absorbing_step (mode : Mode) (st : ConnState) (b : UInt8)
    (h : st.disconnect = true) :
    stepByte mode st b = st := by
  simp [stepByte, h]

theorem disconnect_absorbing_list (mode : Mode) (bs : List UInt8) (st : ConnState)
    (h : st.disconnect = true) :
    bs.foldl (stepByte mode) st = st := by
  induction bs generalizing st with
  | nil => rfl
  | cons b rest ih =>
    simp [List.foldl, disconnect_absorbing_step mode st b h]
    exact ih st h

theorem disconnect_absorbing_feed (mode : Mode) (st : ConnState) (bs : ByteArray)
    (h : st.disconnect = true) :
    feedBytes mode st bs = st := by
  unfold feedBytes
  rw [← Array.foldl_toList]
  exact disconnect_absorbing_list mode bs.data.toList st h

theorem feedBytes_append (mode : Mode) (st : ConnState) (a b : ByteArray) :
    feedBytes mode (feedBytes mode st a) b = feedBytes mode st (a ++ b) := by
  unfold feedBytes
  rw [ByteArray.data_append]
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList]
  rw [Array.toList_append, List.foldl_append]

theorem concatChunks_cons (c : ByteArray) (cs : List ByteArray) :
    concatChunks (c :: cs) = c ++ concatChunks cs := by
  unfold concatChunks
  simp only [List.foldl]
  have aux : ∀ (ls : List ByteArray) (acc : ByteArray),
      ls.foldl (fun a x => a ++ x) acc = acc ++ ls.foldl (fun a x => a ++ x) ByteArray.empty := by
    intro ls
    induction ls with
    | nil =>
      intro acc
      simp [ByteArray.append_empty]
    | cons x xs ih =>
      intro acc
      simp only [List.foldl]
      rw [ih (acc ++ x), ih (ByteArray.empty ++ x)]
      simp [ByteArray.empty_append, ByteArray.append_assoc]
  rw [aux cs (ByteArray.empty ++ c), ByteArray.empty_append]

theorem feedChunks_eq_concat (mode : Mode) (chunks : List ByteArray) (st : ConnState) :
    feedChunks mode st chunks = feedBytes mode st (concatChunks chunks) := by
  induction chunks generalizing st with
  | nil =>
    unfold feedChunks concatChunks feedBytes
    rfl
  | cons c cs ih =>
    simp only [feedChunks, List.foldl]
    change feedChunks mode (feedBytes mode st c) cs = _
    rw [ih (feedBytes mode st c)]
    rw [feedBytes_append]
    rw [concatChunks_cons]

theorem strict_vs_compat_framing_eq (hdrs : Array Header)
    (h : isAmbiguousTeHeaders hdrs = false) :
    classifyFraming .strictRfc hdrs = classifyFraming .coreCompat hdrs := by
  unfold isAmbiguousTeHeaders at h
  unfold classifyFraming
  by_cases hte : 0 < (findAllHeaders hdrs teKeyBytes).size
  · simp [hte] at h ⊢
    rcases h with ⟨⟨hcl0, hte1⟩, hch⟩
    simp [hcl0, hte1, hch]
  · simp [hte]

theorem strict_rejects_ambiguous_te (hdrs : Array Header)
    (h : isAmbiguousTeHeaders hdrs = true) :
    classifyFraming .strictRfc hdrs = .framingError := by
  unfold isAmbiguousTeHeaders at h
  unfold classifyFraming
  by_cases hte : 0 < (findAllHeaders hdrs teKeyBytes).size
  · simp only [hte, dite_true] at h ⊢
    by_cases hcl0 : 0 < (findAllHeaders hdrs clKeyBytes).size
    · simp [hcl0]
    · simp only [hcl0, decide_false, Bool.false_or, ite_false] at h ⊢
      by_cases hte1 : (findAllHeaders hdrs teKeyBytes).size = 1
      · simp only [hte1, bne_self_eq_false, Bool.false_or, beq_self_eq_true, Bool.true_and] at h ⊢
        simp only [Bool.not_eq_true'] at h
        simp [h]
      · simp [hte1]
  · simp [hte] at h

theorem finishHeaders_strict_eq_compat (st : ConnState) (req : Request)
    (h : isAmbiguousTeHeaders req.headers = false) :
    finishHeaders .strictRfc st req = finishHeaders .coreCompat st req := by
  unfold finishHeaders
  rw [strict_vs_compat_framing_eq req.headers h]

theorem ambiguous_te_cl_separation :
    let hdrs : Array Header := #[⟨teKeyBytes, chunkedBytes⟩, ⟨clKeyBytes, strBytes "99"⟩]
    classifyFraming .strictRfc hdrs = .framingError ∧
    classifyFraming .coreCompat hdrs = .chunked := by
  decide

theorem ambiguous_te_nonchunked_separation :
    let hdrs : Array Header := #[⟨teKeyBytes, strBytes "identity"⟩, ⟨clKeyBytes, strBytes "4"⟩]
    classifyFraming .strictRfc hdrs = .framingError ∧
    classifyFraming .coreCompat hdrs = .contentLength := by
  decide

theorem phaseWf_implies_bounded (p : Phase) (n : Nat) (h : PhaseWf p n) :
    n ≤ maxBodySize := by
  cases p <;> simp [PhaseWf] at h <;> omega

theorem failConn_connWf (st : ConnState) (req : Request) (status : Nat)
    (hb : req.body.size ≤ maxBodySize) :
    ConnWf (failConn st req status) := by
  constructor
  · simp only [failConn, PhaseWf]
    exact hb
  · simp [failConn]

theorem completeRequest_connWf (st : ConnState) (req : Request) :
    ConnWf (completeRequest st req) := by
  constructor
  · simp only [completeRequest, PhaseWf, ByteArray.size_empty]
    omega
  · intro _
    simp only [completeRequest, ByteArray.size_empty]

theorem finishHeaders_connWf (mode : Mode) (st : ConnState) (req : Request)
    (hb : req.body.size = 0) :
    ConnWf (finishHeaders mode st req) := by
  unfold finishHeaders
  cases classifyFraming mode req.headers
  · constructor
    · simp only [PhaseWf, hb]; omega
    · simp
  · dsimp only
    by_cases hcl : 0 < (findAllHeaders req.headers clKeyBytes).size
    · simp only [hcl, dite_true]
      by_cases heq : allEqualBytesAux (findAllHeaders req.headers clKeyBytes) (findAllHeaders req.headers clKeyBytes)[0] 1
      · simp only [heq, Bool.not_true, Bool.false_eq_true, ite_false]
        cases parseUint64Dec (findAllHeaders req.headers clKeyBytes)[0] with
        | none => exact failConn_connWf st req 400 (by omega)
        | some cl =>
          by_cases hbig : cl > maxBodySize
          · simp only [hbig, ite_true]
            exact failConn_connWf st req 413 (by omega)
          · simp only [hbig, ite_false]
            by_cases hz : cl = 0
            · simp only [hz, beq_self_eq_true, ite_true]
              exact completeRequest_connWf st req
            · simp only [beq_iff_eq, hz, ite_false]
              constructor
              · simp only [PhaseWf, hb]; omega
              · simp
      · simp only [heq, Bool.not_false, ite_true]
        exact failConn_connWf st req 400 (by omega)
    · simp only [hcl, dite_false]
      exact completeRequest_connWf st req
  · exact failConn_connWf st req 400 (by omega)

theorem loadHeaders_connWf (mode : Mode) (st : ConnState) (req : Request)
    (line : ByteArray) (rawLen : Nat) (write : Bool)
    (hp : PhaseWf req.phase req.body.size)
    (hzero : req.phase = .init ∨ req.phase = .needsHeaders → req.body.size = 0)
    (hw : write = true → req.body.size = 0) :
    ConnWf (loadHeaders mode st req line rawLen write) := by
  have hb : req.body.size ≤ maxBodySize := phaseWf_implies_bounded _ _ hp
  unfold loadHeaders
  dsimp only
  by_cases hsz : req.hdrConsumed + rawLen > maxHeadersSize
  · simp only [hsz, ite_true]
    exact failConn_connWf st req 400 hb
  · simp only [hsz, ite_false]
    by_cases hempty : line.size = 0
    · simp only [beq_iff_eq, hempty, ite_true]
      cases write
      · simp only [Bool.false_eq_true, ite_false]
        exact completeRequest_connWf st _
      · simp only [ite_true]
        exact finishHeaders_connWf mode st _ (hw rfl)
    · simp only [beq_iff_eq, hempty, ite_false]
      by_cases hbad : anyByte line (fun c => c == 0x0d || c == 0x0a || c == 0x00)
      · simp only [hbad, ite_true]
        exact failConn_connWf st req 400 hb
      · simp only [hbad, Bool.false_eq_true, ite_false]
        cases findByte line 0x3a with
        | none => exact failConn_connWf st req 400 hb
        | some colonPos =>
          dsimp only
          by_cases hkey : anyByte (line.extract 0 colonPos) isSpaceByte || (line.extract 0 colonPos).size == 0
          · simp only [hkey, ite_true]
            exact failConn_connWf st req 400 hb
          · simp only [hkey, Bool.false_eq_true, ite_false]
            exact ⟨hp, hzero⟩

theorem loadControlData_connWf (st : ConnState) (line : ByteArray)
    (hb0 : st.curReq.body.size = 0) :
    ConnWf (loadControlData st line) := by
  have hb : st.curReq.body.size ≤ maxBodySize := by omega
  unfold loadControlData
  dsimp only
  by_cases hlen : line.size < minRequestLineLen
  · simp only [hlen, ite_true]
    exact failConn_connWf st st.curReq 400 hb
  · simp only [hlen, ite_false]
    by_cases hnul : anyByte line (fun c => c == 0x00)
    · simp only [hnul, ite_true]
      exact failConn_connWf st st.curReq 400 hb
    · simp only [hnul, Bool.false_eq_true, ite_false]
      by_cases h3 : (splitByte line 0x20).size = 3
      · simp only [h3, dite_true]
        cases parseVersion (splitByte line 0x20)[2] with
        | none => exact failConn_connWf st st.curReq 400 hb
        | some ver =>
          constructor
          · simp only [PhaseWf, hb0]; omega
          · intro _; exact hb0
      · simp only [h3, dite_false]
        exact failConn_connWf st st.curReq 400 hb

theorem processChunkSizeLine_connWf (st : ConnState) (line : ByteArray)
    (hb : st.curReq.body.size ≤ maxBodySize) :
    ConnWf (processChunkSizeLine st line) := by
  unfold processChunkSizeLine
  dsimp only
  cases parseUint64Hex (trimBytes (match findByte line 0x3b with | some p => line.extract 0 p | none => line)) with
  | none => exact failConn_connWf st st.curReq 400 hb
  | some sz =>
    cases hover : (decide (st.curReq.body.size > maxBodySize) || decide (sz > maxBodySize - st.curReq.body.size))
    · simp only [hover, Bool.false_eq_true, ite_false]
      by_cases hz : sz = 0
      · simp only [hz, beq_self_eq_true, ite_true]
        exact ⟨by simp only [PhaseWf]; exact hb, by simp⟩
      · simp only [beq_iff_eq, hz, ite_false]
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hover
        constructor
        · simp only [PhaseWf]
          omega
        · simp
    · simp only [hover, ite_true]
      exact failConn_connWf st st.curReq 413 hb

theorem stepLineByte_connWf (st : ConnState) (b : UInt8)
    (onLine : ConnState → ByteArray → Nat → ConnState)
    (hw : ConnWf st)
    (hon : ∀ line rawLen, ConnWf (onLine st line rawLen)) :
    ConnWf (stepLineByte st b onLine) := by
  unfold stepLineByte
  cases hnl : (b == 0x0a)
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hbig : (st.lineBuf.push b).size > maxHeadersSize
    · simp only [hbig, ite_true]
      exact failConn_connWf st st.curReq 400 (phaseWf_implies_bounded _ _ hw.1)
    · simp only [hbig, ite_false]
      exact hw
  · simp only [ite_true]
    exact hon _ _

theorem connWf_init : ConnWf {} := by
  constructor
  · simp only [PhaseWf, ByteArray.size_empty]; omega
  · intro _; simp only [ByteArray.size_empty]

theorem connWf_preserved_step (mode : Mode) (st : ConnState) (b : UInt8) (hw : ConnWf st) :
    ConnWf (stepByte mode st b) := by
  unfold stepByte
  cases hdisc : st.disconnect
  · simp only [Bool.false_eq_true, ite_false]
    cases hph : st.curReq.phase with
    | init =>
      exact stepLineByte_connWf st b _ hw (fun line _ => loadControlData_connWf st line (hw.2 (Or.inl hph)))
    | needsHeaders =>
      exact stepLineByte_connWf st b _ hw (fun line rawLen =>
        loadHeaders_connWf mode st st.curReq line rawLen true hw.1 hw.2 (fun _ => hw.2 (Or.inr hph)))
    | clBody expected =>
      have hp := hw.1
      rw [hph] at hp
      simp only [PhaseWf] at hp
      dsimp only
      cases hdone : ((st.curReq.body.push b).size == expected)
      · simp only [Bool.false_eq_true, ite_false]
        simp only [beq_eq_false_iff_ne, ByteArray.size_push] at hdone
        constructor
        · simp only [PhaseWf, ByteArray.size_push]; omega
        · simp
      · simp only [ite_true]
        exact completeRequest_connWf st _
    | chunkSize =>
      exact stepLineByte_connWf st b _ hw (fun line _ =>
        processChunkSizeLine_connWf st line (phaseWf_implies_bounded _ _ hw.1))
    | chunkData sz read =>
      have hp := hw.1
      rw [hph] at hp
      simp only [PhaseWf] at hp
      dsimp only
      cases hdone : (read + 1 == sz)
      · simp only [Bool.false_eq_true, ite_false]
        simp only [beq_eq_false_iff_ne] at hdone
        constructor
        · simp only [PhaseWf, ByteArray.size_push]; omega
        · simp
      · simp only [ite_true]
        constructor
        · simp only [PhaseWf, ByteArray.size_push]; omega
        · simp
    | chunkCrlf =>
      exact stepLineByte_connWf st b _ hw (fun line _ => by
        cases hne : (line.size != 0)
        · simp only [Bool.false_eq_true, ite_false]
          exact ⟨by simp only [PhaseWf]; exact phaseWf_implies_bounded _ _ hw.1, by simp⟩
        · simp only [ite_true]
          exact failConn_connWf st st.curReq 400 (phaseWf_implies_bounded _ _ hw.1))
    | trailers =>
      exact stepLineByte_connWf st b _ hw (fun line rawLen =>
        loadHeaders_connWf mode st st.curReq line rawLen false hw.1 hw.2 (by simp))
    | error =>
      exact hw
  · simp only [ite_true]; exact hw

theorem connWf_preserved_list (mode : Mode) (bs : List UInt8) (st : ConnState) (hw : ConnWf st) :
    ConnWf (bs.foldl (stepByte mode) st) := by
  induction bs generalizing st with
  | nil => exact hw
  | cons b rest ih =>
    exact ih (stepByte mode st b) (connWf_preserved_step mode st b hw)

theorem body_size_bounded_from_init (mode : Mode) (bs : ByteArray) :
    (feedBytes mode {} bs).curReq.body.size ≤ maxBodySize := by
  unfold feedBytes
  rw [← Array.foldl_toList]
  have hw := connWf_preserved_list mode bs.data.toList {} connWf_init
  exact phaseWf_implies_bounded _ _ hw.1

theorem failConn_completed_le (st : ConnState) (req : Request) (status : Nat) :
    st.completed.size ≤ (failConn st req status).completed.size := by
  simp only [failConn]; omega

theorem completeRequest_completed_le (st : ConnState) (req : Request) :
    st.completed.size ≤ (completeRequest st req).completed.size := by
  simp only [completeRequest, Array.size_push]; omega

theorem finishHeaders_completed_le (mode : Mode) (st : ConnState) (req : Request) :
    st.completed.size ≤ (finishHeaders mode st req).completed.size := by
  unfold finishHeaders
  cases classifyFraming mode req.headers
  · exact Nat.le_refl _
  · dsimp only
    by_cases hcl : 0 < (findAllHeaders req.headers clKeyBytes).size
    · simp only [hcl, dite_true]
      by_cases heq : allEqualBytesAux (findAllHeaders req.headers clKeyBytes) (findAllHeaders req.headers clKeyBytes)[0] 1
      · simp only [heq, Bool.not_true, Bool.false_eq_true, ite_false]
        cases parseUint64Dec (findAllHeaders req.headers clKeyBytes)[0] with
        | none => exact failConn_completed_le st req 400
        | some cl =>
          by_cases hbig : cl > maxBodySize
          · simp only [hbig, ite_true]; exact failConn_completed_le st req 413
          · simp only [hbig, ite_false]
            by_cases hz : cl = 0
            · simp only [hz, beq_self_eq_true, ite_true]; exact completeRequest_completed_le st req
            · simp only [beq_iff_eq, hz, ite_false]; exact Nat.le_refl _
      · simp only [heq, Bool.not_false, ite_true]; exact failConn_completed_le st req 400
    · simp only [hcl, dite_false]; exact completeRequest_completed_le st req
  · exact failConn_completed_le st req 400

theorem loadHeaders_completed_le (mode : Mode) (st : ConnState) (req : Request)
    (line : ByteArray) (rawLen : Nat) (write : Bool) :
    st.completed.size ≤ (loadHeaders mode st req line rawLen write).completed.size := by
  unfold loadHeaders
  dsimp only
  by_cases hsz : req.hdrConsumed + rawLen > maxHeadersSize
  · simp only [hsz, ite_true]; exact failConn_completed_le st req 400
  · simp only [hsz, ite_false]
    by_cases hempty : line.size = 0
    · simp only [beq_iff_eq, hempty, ite_true]
      cases write
      · simp only [Bool.false_eq_true, ite_false]; exact completeRequest_completed_le st _
      · simp only [ite_true]; exact finishHeaders_completed_le mode st _
    · simp only [beq_iff_eq, hempty, ite_false]
      by_cases hbad : anyByte line (fun c => c == 0x0d || c == 0x0a || c == 0x00)
      · simp only [hbad, ite_true]; exact failConn_completed_le st req 400
      · simp only [hbad, Bool.false_eq_true, ite_false]
        cases findByte line 0x3a with
        | none => exact failConn_completed_le st req 400
        | some colonPos =>
          dsimp only
          by_cases hkey : anyByte (line.extract 0 colonPos) isSpaceByte || (line.extract 0 colonPos).size == 0
          · simp only [hkey, ite_true]; exact failConn_completed_le st req 400
          · simp only [hkey, Bool.false_eq_true, ite_false]; omega

theorem stepLineByte_completed_le (st : ConnState) (b : UInt8)
    (onLine : ConnState → ByteArray → Nat → ConnState)
    (hon : ∀ line rawLen, st.completed.size ≤ (onLine st line rawLen).completed.size) :
    st.completed.size ≤ (stepLineByte st b onLine).completed.size := by
  unfold stepLineByte
  cases hnl : (b == 0x0a)
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hbig : (st.lineBuf.push b).size > maxHeadersSize
    · simp only [hbig, ite_true]; exact failConn_completed_le st st.curReq 400
    · simp only [hbig, ite_false]; exact Nat.le_refl _
  · simp only [ite_true]; exact hon _ _

theorem completed_monotonic_step (mode : Mode) (st : ConnState) (b : UInt8) :
    st.completed.size ≤ (stepByte mode st b).completed.size := by
  unfold stepByte
  cases hdisc : st.disconnect
  · simp only [Bool.false_eq_true, ite_false]
    cases st.curReq.phase with
    | init =>
      exact stepLineByte_completed_le st b _ (fun line _ => by
        unfold loadControlData; dsimp only
        by_cases hlen : line.size < minRequestLineLen
        · simp only [hlen, ite_true]; exact failConn_completed_le st st.curReq 400
        · simp only [hlen, ite_false]
          by_cases hnul : anyByte line (fun c => c == 0x00)
          · simp only [hnul, ite_true]; exact failConn_completed_le st st.curReq 400
          · simp only [hnul, Bool.false_eq_true, ite_false]
            by_cases h3 : (splitByte line 0x20).size = 3
            · simp only [h3, dite_true]
              cases parseVersion (splitByte line 0x20)[2] with
              | none => exact failConn_completed_le st st.curReq 400
              | some _ => exact Nat.le_refl _
            · simp only [h3, dite_false]; exact failConn_completed_le st st.curReq 400)
    | needsHeaders =>
      exact stepLineByte_completed_le st b _ (fun line rawLen =>
        loadHeaders_completed_le mode st st.curReq line rawLen true)
    | clBody expected =>
      dsimp only
      cases hdone : ((st.curReq.body.push b).size == expected)
      · simp only [Bool.false_eq_true, ite_false]; exact Nat.le_refl _
      · simp only [ite_true]; exact completeRequest_completed_le st _
    | chunkSize =>
      exact stepLineByte_completed_le st b _ (fun line _ => by
        unfold processChunkSizeLine; dsimp only
        cases parseUint64Hex (trimBytes (match findByte line 0x3b with | some p => line.extract 0 p | none => line)) with
        | none => exact failConn_completed_le st st.curReq 400
        | some sz =>
          cases hover : (decide (st.curReq.body.size > maxBodySize) || decide (sz > maxBodySize - st.curReq.body.size))
          · simp only [hover, Bool.false_eq_true, ite_false]
            by_cases hz : sz = 0
            · simp only [hz, beq_self_eq_true, ite_true]; exact Nat.le_refl _
            · simp only [beq_iff_eq, hz, ite_false]; exact Nat.le_refl _
          · simp only [hover, ite_true]; exact failConn_completed_le st st.curReq 413)
    | chunkData _ _ =>
      dsimp only; exact Nat.le_refl _
    | chunkCrlf =>
      exact stepLineByte_completed_le st b _ (fun line _ => by
        cases hne : (line.size != 0)
        · simp only [Bool.false_eq_true, ite_false]; exact Nat.le_refl _
        · simp only [ite_true]; exact failConn_completed_le st st.curReq 400)
    | trailers =>
      exact stepLineByte_completed_le st b _ (fun line rawLen =>
        loadHeaders_completed_le mode st st.curReq line rawLen false)
    | error =>
      exact Nat.le_refl _
  · simp only [ite_true]; exact Nat.le_refl _

theorem completed_monotonic_list (mode : Mode) (bs : List UInt8) (st : ConnState) :
    st.completed.size ≤ (bs.foldl (stepByte mode) st).completed.size := by
  induction bs generalizing st with
  | nil => simp only [List.foldl]; omega
  | cons b rest ih =>
    simp only [List.foldl]
    have h1 := completed_monotonic_step mode st b
    have h2 := ih (stepByte mode st b)
    omega

theorem completed_monotonic_feed (mode : Mode) (st : ConnState) (bs : ByteArray) :
    st.completed.size ≤ (feedBytes mode st bs).completed.size := by
  unfold feedBytes
  rw [← Array.foldl_toList]
  exact completed_monotonic_list mode bs.data.toList st

def SentExt (a b : ConnState) : Prop := ∃ w, b.sentWire = a.sentWire ++ w

theorem sentExt_of_eq {a b : ConnState} (h : b.sentWire = a.sentWire) : SentExt a b :=
  ⟨ByteArray.empty, by rw [h, ByteArray.append_empty]⟩

theorem sentExt_trans {a b c : ConnState} (hab : SentExt a b) (hbc : SentExt b c) : SentExt a c := by
  obtain ⟨w1, h1⟩ := hab
  obtain ⟨w2, h2⟩ := hbc
  exact ⟨w1 ++ w2, by rw [h2, h1, ByteArray.append_assoc]⟩

theorem failConn_sentExt (st : ConnState) (req : Request) (status : Nat) :
    SentExt st (failConn st req status) :=
  ⟨_, rfl⟩

theorem completeRequest_sentExt (st : ConnState) (req : Request) :
    SentExt st (completeRequest st req) :=
  ⟨_, rfl⟩

theorem finishHeaders_sentExt (mode : Mode) (st : ConnState) (req : Request) :
    SentExt st (finishHeaders mode st req) := by
  unfold finishHeaders
  cases classifyFraming mode req.headers
  · exact sentExt_of_eq rfl
  · dsimp only
    by_cases hcl : 0 < (findAllHeaders req.headers clKeyBytes).size
    · simp only [hcl, dite_true]
      by_cases heq : allEqualBytesAux (findAllHeaders req.headers clKeyBytes) (findAllHeaders req.headers clKeyBytes)[0] 1
      · simp only [heq, Bool.not_true, Bool.false_eq_true, ite_false]
        cases parseUint64Dec (findAllHeaders req.headers clKeyBytes)[0] with
        | none => exact failConn_sentExt st req 400
        | some cl =>
          by_cases hbig : cl > maxBodySize
          · simp only [hbig, ite_true]; exact failConn_sentExt st req 413
          · simp only [hbig, ite_false]
            by_cases hz : cl = 0
            · simp only [hz, beq_self_eq_true, ite_true]; exact completeRequest_sentExt st req
            · simp only [beq_iff_eq, hz, ite_false]; exact sentExt_of_eq rfl
      · simp only [heq, Bool.not_false, ite_true]; exact failConn_sentExt st req 400
    · simp only [hcl, dite_false]; exact completeRequest_sentExt st req
  · exact failConn_sentExt st req 400

theorem loadHeaders_sentExt (mode : Mode) (st : ConnState) (req : Request)
    (line : ByteArray) (rawLen : Nat) (write : Bool) :
    SentExt st (loadHeaders mode st req line rawLen write) := by
  unfold loadHeaders
  dsimp only
  by_cases hsz : req.hdrConsumed + rawLen > maxHeadersSize
  · simp only [hsz, ite_true]; exact failConn_sentExt st req 400
  · simp only [hsz, ite_false]
    by_cases hempty : line.size = 0
    · simp only [beq_iff_eq, hempty, ite_true]
      cases write
      · simp only [Bool.false_eq_true, ite_false]; exact completeRequest_sentExt st _
      · simp only [ite_true]; exact finishHeaders_sentExt mode st _
    · simp only [beq_iff_eq, hempty, ite_false]
      by_cases hbad : anyByte line (fun c => c == 0x0d || c == 0x0a || c == 0x00)
      · simp only [hbad, ite_true]; exact failConn_sentExt st req 400
      · simp only [hbad, Bool.false_eq_true, ite_false]
        cases findByte line 0x3a with
        | none => exact failConn_sentExt st req 400
        | some colonPos =>
          dsimp only
          by_cases hkey : anyByte (line.extract 0 colonPos) isSpaceByte || (line.extract 0 colonPos).size == 0
          · simp only [hkey, ite_true]; exact failConn_sentExt st req 400
          · simp only [hkey, Bool.false_eq_true, ite_false]; exact sentExt_of_eq rfl

theorem stepLineByte_sentExt (st : ConnState) (b : UInt8)
    (onLine : ConnState → ByteArray → Nat → ConnState)
    (hon : ∀ line rawLen, SentExt st (onLine st line rawLen)) :
    SentExt st (stepLineByte st b onLine) := by
  unfold stepLineByte
  cases hnl : (b == 0x0a)
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hbig : (st.lineBuf.push b).size > maxHeadersSize
    · simp only [hbig, ite_true]; exact failConn_sentExt st st.curReq 400
    · simp only [hbig, ite_false]; exact sentExt_of_eq rfl
  · simp only [ite_true]; exact hon _ _

theorem sentWire_extends_step (mode : Mode) (st : ConnState) (b : UInt8) :
    SentExt st (stepByte mode st b) := by
  unfold stepByte
  cases hdisc : st.disconnect
  · simp only [Bool.false_eq_true, ite_false]
    cases st.curReq.phase with
    | init =>
      exact stepLineByte_sentExt st b _ (fun line _ => by
        unfold loadControlData; dsimp only
        by_cases hlen : line.size < minRequestLineLen
        · simp only [hlen, ite_true]; exact failConn_sentExt st st.curReq 400
        · simp only [hlen, ite_false]
          by_cases hnul : anyByte line (fun c => c == 0x00)
          · simp only [hnul, ite_true]; exact failConn_sentExt st st.curReq 400
          · simp only [hnul, Bool.false_eq_true, ite_false]
            by_cases h3 : (splitByte line 0x20).size = 3
            · simp only [h3, dite_true]
              cases parseVersion (splitByte line 0x20)[2] with
              | none => exact failConn_sentExt st st.curReq 400
              | some _ => exact sentExt_of_eq rfl
            · simp only [h3, dite_false]; exact failConn_sentExt st st.curReq 400)
    | needsHeaders =>
      exact stepLineByte_sentExt st b _ (fun line rawLen =>
        loadHeaders_sentExt mode st st.curReq line rawLen true)
    | clBody expected =>
      dsimp only
      cases hdone : ((st.curReq.body.push b).size == expected)
      · simp only [Bool.false_eq_true, ite_false]; exact sentExt_of_eq rfl
      · simp only [ite_true]; exact completeRequest_sentExt st _
    | chunkSize =>
      exact stepLineByte_sentExt st b _ (fun line _ => by
        unfold processChunkSizeLine; dsimp only
        cases parseUint64Hex (trimBytes (match findByte line 0x3b with | some p => line.extract 0 p | none => line)) with
        | none => exact failConn_sentExt st st.curReq 400
        | some sz =>
          cases hover : (decide (st.curReq.body.size > maxBodySize) || decide (sz > maxBodySize - st.curReq.body.size))
          · simp only [hover, Bool.false_eq_true, ite_false]
            by_cases hz : sz = 0
            · simp only [hz, beq_self_eq_true, ite_true]; exact sentExt_of_eq rfl
            · simp only [beq_iff_eq, hz, ite_false]; exact sentExt_of_eq rfl
          · simp only [hover, ite_true]; exact failConn_sentExt st st.curReq 413)
    | chunkData _ _ =>
      dsimp only; exact sentExt_of_eq rfl
    | chunkCrlf =>
      exact stepLineByte_sentExt st b _ (fun line _ => by
        cases hne : (line.size != 0)
        · simp only [Bool.false_eq_true, ite_false]; exact sentExt_of_eq rfl
        · simp only [ite_true]; exact failConn_sentExt st st.curReq 400)
    | trailers =>
      exact stepLineByte_sentExt st b _ (fun line rawLen =>
        loadHeaders_sentExt mode st st.curReq line rawLen false)
    | error =>
      exact sentExt_of_eq rfl
  · simp only [ite_true]; exact sentExt_of_eq rfl

theorem sentWire_extends_list (mode : Mode) (bs : List UInt8) (st : ConnState) :
    SentExt st (bs.foldl (stepByte mode) st) := by
  induction bs generalizing st with
  | nil => exact sentExt_of_eq rfl
  | cons b rest ih =>
    simp only [List.foldl]
    exact sentExt_trans (sentWire_extends_step mode st b) (ih (stepByte mode st b))

theorem sentWire_extends_feed (mode : Mode) (st : ConnState) (bs : ByteArray) :
    SentExt st (feedBytes mode st bs) := by
  unfold feedBytes
  rw [← Array.foldl_toList]
  exact sentWire_extends_list mode bs.data.toList st

end HttpSpec
