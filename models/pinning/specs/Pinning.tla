---- MODULE Pinning ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, FeeFrac, Util

CONSTANTS Mode, Mut

ASSUME Mode \in {
    "v2_bip125",
    "v3_truc_1p1c",
    "v3_truc_trim",
    "v3_truc_reorg",
    "v3_truc_scale",
    "v3_truc_reorg_scale"
}
ASSUME Mut \in {
    "none",
    "no_truc_sibling_evict",
    "no_1p1c",
    "no_ephemeral_check",
    "no_rbf_diagram",
    "no_orph_peer_isolation",
    "hard_reject_lowfee_parent",
    "no_chunk_order",
    "no_orph_add_ann",
    "no_req_pref"
}

HasDustMode == Mode \in {"v3_truc_1p1c", "v3_truc_scale", "v3_truc_reorg_scale"}
HasTrimMode == Mode \in {"v3_truc_trim", "v3_truc_scale", "v3_truc_reorg_scale"}
HasReorgMode == Mode \in {"v3_truc_reorg", "v3_truc_reorg_scale"}
HasMultiAdv == Mode = "v3_truc_scale"
IsV3Mode == Mode # "v2_bip125"

Peers == IF HasMultiAdv THEN {"H", "A", "A2"} ELSE {"H", "A"}
AdvPeers == Peers \ {"H"}
ReqHashes == {"Pt", "Pw"}
MainTxs == {"P", "J", "J_diag", "C", "J2"}
DustTxs == {"Pe", "Je_bad", "Ce"}
FillerTxs == {"F1", "F2", "F3"}
OrphFloodTxsA == {"O1", "O2", "O3"}
OrphFloodTxsA2 == {"O4"}
OrphFloodTxs == IF HasMultiAdv THEN OrphFloodTxsA \cup OrphFloodTxsA2 ELSE OrphFloodTxsA
AllTxs == MainTxs \cup DustTxs \cup FillerTxs \cup OrphFloodTxs
MpDomain == MainTxs \cup DustTxs \cup FillerTxs
OrphDomain == {"C"} \cup OrphFloodTxs
RejDomain == IF HasMultiAdv THEN {"P", "P_mal", "P_mal2", "C", "Je_bad"} ELSE {"P", "P_mal", "C", "Je_bad"}
ReconsDomain == {"P", "J_diag", "PJ"}
Tips == {"base", "blkA", "blkB2", "blkB3"}

ActiveFillers ==
    IF Mode = "v3_truc_reorg_scale" THEN {"F1", "F2", "F3"}
    ELSE IF HasTrimMode THEN {"F1", "F2"}
    ELSE IF Mode = "v3_truc_1p1c" THEN {"F1"}
    ELSE {}

TrucSet == IF IsV3Mode THEN MainTxs \cup DustTxs ELSE {}

TxIn == [t \in AllTxs |->
    CASE t = "P"      -> {"f_p"}
      [] t = "J"      -> {"p_a"}
      [] t = "J_diag" -> {"p_a"}
      [] t = "C"      -> {"p_h"}
      [] t = "J2"     -> {"j0"}
      [] t = "Pe"     -> {"f_pe"}
      [] t = "Je_bad" -> {"pe_norm"}
      [] t = "Ce"     -> {"pe_dust"}
      [] t = "F1"     -> {"f_1"}
      [] t = "F2"     -> {"f_2"}
      [] t = "F3"     -> {"f_3"}
      [] t = "O1"     -> {"miss_1"}
      [] t = "O2"     -> {"miss_2"}
      [] t = "O3"     -> {"miss_3"}
      [] OTHER        -> {"miss_4"}]

TxOut == [t \in AllTxs |->
    CASE t = "P"      -> {"p_a", "p_h"}
      [] t = "J"      -> {"j0"}
      [] t = "J_diag" -> {"jd0"}
      [] t = "C"      -> {"c0"}
      [] t = "J2"     -> {"j2_0"}
      [] t = "Pe"     -> {"pe_norm", "pe_dust"}
      [] t = "Je_bad" -> {"jeb_0"}
      [] t = "Ce"     -> {"ce_0"}
      [] t = "F1"     -> {"f1_0"}
      [] t = "F2"     -> {"f2_0"}
      [] t = "F3"     -> {"f3_0"}
      [] t = "O1"     -> {"o1_0"}
      [] t = "O2"     -> {"o2_0"}
      [] t = "O3"     -> {"o3_0"}
      [] OTHER        -> {"o4_0"}]

TxDustOut == [t \in AllTxs |-> IF t = "Pe" THEN {"pe_dust"} ELSE {}]

TxSize == [t \in AllTxs |->
    CASE t = "P"      -> 11
      [] t = "J"      -> IF IsV3Mode THEN 2 ELSE 998
      [] t = "J_diag" -> 9
      [] t = "C"      -> 2
      [] t = "J2"     -> 2
      [] t = "Pe"     -> 2
      [] t = "Je_bad" -> 2
      [] t = "Ce"     -> 2
      [] t = "F1"     -> 10
      [] t = "F2"     -> 10
      [] t = "F3"     -> 8
      [] OTHER        -> 875]

TxFee == [t \in AllTxs |->
    CASE t = "P"      -> 0
      [] t = "J"      -> IF IsV3Mode THEN 20 ELSE 1020
      [] t = "J_diag" -> 29
      [] t = "C"      -> 200
      [] t = "J2"     -> 18
      [] t = "Pe"     -> 0
      [] t = "Je_bad" -> 20
      [] t = "Ce"     -> 50
      [] t = "F1"     -> 32
      [] t = "F2"     -> 30
      [] t = "F3"     -> 20
      [] OTHER        -> 10]

OrphWeight == [t \in OrphDomain |-> IF t = "C" THEN 8 ELSE 3500]

ClusterSizeMax == 1010
BlockSizeCap == 16
MaxBytesVal == IF HasTrimMode THEN 25 ELSE 0
MaxOrphPerPeer == 4040
MinRelayRate == <<1, 1>>
IncRelayRate == 1

EmptyReq == [st |-> "-", t |-> 0, pref |-> FALSE]
ReqRank == [h \in ReqHashes |-> [p \in Peers |->
    IF Mut = "no_req_pref" /\ h = "Pw" THEN
        CASE p = "H"  -> 3
          [] p = "A2" -> 2
          [] OTHER    -> 1
    ELSE
        CASE p = "A"  -> 3
          [] p = "A2" -> 2
          [] OTHER    -> 1]]

TipIdx(t) ==
    CASE t = "base"  -> 0
      [] t = "blkA"  -> 1
      [] t = "blkB2" -> 2
      [] OTHER       -> 3

ConfirmedOf(t) ==
    CASE t = "blkA"  -> {"P", "J"}
      [] t = "blkB3" -> {"P", "J", "J2"}
      [] OTHER       -> {}

FloodOnly(seq) == SelectSeq(seq, LAMBDA x : x # "C")

NextFloodTx(seq, a) ==
    LET fs == FloodOnly(seq) IN
    IF a = "A" THEN
        IF Len(fs) = 0 THEN "O1"
        ELSE LET last == fs[Len(fs)]
             IN CASE last = "O1" -> "O2"
                  [] last = "O2" -> "O3"
                  [] OTHER       -> "O1"
    ELSE "O4"

VARIABLES
    req,
    reqExpired,
    cOrph,
    cRecon,
    advOrph,
    adv2Orph,
    rej,
    recons,
    mp,
    minFee,
    tmpl,
    tmplTip,
    tip,
    confFilt

vars == <<req, reqExpired, cOrph, cRecon, advOrph, adv2Orph, rej, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>

DirectDeps(S) == {<<p, c>> \in S \X S : TxOut[p] \cap TxIn[c] # {}}

DepsOf(S) ==
    LET d1 == DirectDeps(S)
        d2 == {<<a, c>> \in S \X S : \E b \in S : <<a, b>> \in d1 /\ <<b, c>> \in d1}
    IN d1 \cup d2

OrphAbsMap == [t \in OrphDomain |->
    IF t = "C" THEN cOrph
    ELSE (IF t \in Range(FloodOnly(advOrph)) THEN {"A"} ELSE {})
         \cup (IF HasMultiAdv /\ t \in Range(FloodOnly(adv2Orph)) THEN {"A2"} ELSE {})]

ReconAbsMap == [t \in OrphDomain |-> IF t = "C" THEN cRecon ELSE {}]

TR == INSTANCE TxRequest_If WITH
    ReqPeers <- Peers,
    ReqHashes <- ReqHashes,
    MaxPeerAnn <- 5000,
    MaxPeerInFlight <- 100,
    absSt <- [k \in Peers \X ReqHashes |-> req[k].st]

ORPH == INSTANCE Orphanage_If WITH
    OrphPeers <- Peers,
    OrphTxs <- OrphDomain,
    MaxLatScore <- 3000,
    MaxMemPerPeer <- MaxOrphPerPeer,
    absOrph <- OrphAbsMap,
    absRecon <- ReconAbsMap

MP == INSTANCE Mempool_If WITH
    Txs <- AllTxs,
    In <- TxIn,
    Out <- TxOut,
    Truc <- TrucSet,
    Size <- TxSize,
    MaxCluster <- 64,
    MaxPool <- 20,
    MaxBytes <- MaxBytesVal,
    TrucMax <- 100,
    TrucChildMax <- 10,
    absMp <- mp,
    absDeps <- DepsOf(mp),
    absDelta <- [t \in AllTxs |-> 0],
    absMinFee <- minFee

IsAncClosed(sub, S) ==
    \A t \in sub : \A p \in S : MP!MpParent(p, t) => p \in sub

ChunkFee(ch) == SumOf(ch, TxFee)
ChunkSize(ch) == SumOf(ch, TxSize)

ChunkBetter(a, b) ==
    IF ~FREq(ChunkFee(a), ChunkSize(a), ChunkFee(b), ChunkSize(b))
    THEN FRGt(ChunkFee(a), ChunkSize(a), ChunkFee(b), ChunkSize(b))
    ELSE ChunkSize(a) < ChunkSize(b)

BestPrefix(S) ==
    LET cands == {sub \in SUBSET S : sub # {} /\ IsAncClosed(sub, S)}
    IN CHOOSE best \in cands : \A other \in cands : ~ChunkBetter(other, best)

RECURSIVE LinearizeCluster(_)
LinearizeCluster(S) ==
    IF S = {} THEN <<>>
    ELSE LET ch == BestPrefix(S)
         IN <<ch>> \o LinearizeCluster(S \ ch)

ChunksOf(P) ==
    LET cMain == LinearizeCluster(P \cap MainTxs)
        cDust == LinearizeCluster(P \cap DustTxs)
        cF1 == IF "F1" \in P THEN <<{"F1"}>> ELSE <<>>
        cF2 == IF "F2" \in P THEN <<{"F2"}>> ELSE <<>>
        cF3 == IF "F3" \in P THEN <<{"F3"}>> ELSE <<>>
    IN cMain \o cDust \o cF1 \o cF2 \o cF3

ChunkSetOf(P) == Range(ChunksOf(P))

PickNextChunk(rem) ==
    IF Mut = "no_chunk_order"
    THEN CHOOSE ch \in rem : \A o \in rem : ~ChunkBetter(ch, o)
    ELSE CHOOSE ch \in rem : \A o \in rem : ~ChunkBetter(o, ch)

RECURSIVE AssembleChunks(_, _, _)
AssembleChunks(rem, cur, used) ==
    IF rem = {} THEN cur
    ELSE LET ch == PickNextChunk(rem)
             sz == ChunkSize(ch)
             fe == ChunkFee(ch)
             okRate == FRGe(fe, sz, MinRelayRate[1], MinRelayRate[2])
             fits == used + sz <= BlockSizeCap
         IN IF okRate /\ fits
            THEN AssembleChunks(rem \ {ch}, cur \cup ch, used + sz)
            ELSE AssembleChunks(rem \ {ch}, cur, used)

BestTemplateFor(P) == AssembleChunks(ChunkSetOf(P), {}, 0)
BestTemplate == BestTemplateFor(mp)

MN == INSTANCE Mining_If WITH
    Slots <- {"T"},
    FeeThresh <- 10,
    absTip <- 1 + TipIdx(tip),
    absFees <- SumOf(BestTemplate, TxFee),
    absLive <- [s \in {"T"} |-> TRUE],
    absPrev <- [s \in {"T"} |-> 1 + TipIdx(tmplTip)],
    absTfee <- [s \in {"T"} |-> SumOf(tmpl, TxFee)],
    absIntr <- [s \in {"T"} |-> FALSE],
    absSubd <- [s \in {"T"} |-> FALSE],
    absRunning <- TRUE

WorstChunkOf(P) ==
    LET cs == ChunkSetOf(P)
    IN CHOOSE ch \in cs : \A o \in cs : ~ChunkBetter(ch, o)

BumpMinFee(mf, ch) ==
    LET newNum == ChunkFee(ch) + IncRelayRate * ChunkSize(ch)
        newDen == ChunkSize(ch)
    IN IF FRGt(newNum, newDen, mf[1], mf[2]) THEN <<newNum, newDen>> ELSE mf

RECURSIVE TrimPool(_, _)
TrimPool(P, mf) ==
    IF MaxBytesVal = 0 \/ SumOf(P, TxSize) <= MaxBytesVal \/ P = {}
    THEN [p |-> P, mf |-> mf]
    ELSE LET wc == WorstChunkOf(P)
             rem == MP!MpDescOf(wc, DepsOf(P)) \cap P
             mf1 == BumpMinFee(mf, wc)
         IN TrimPool(P \ rem, mf1)

OrphUsageOf(co, ao, ao2) ==
    (IF co # {} THEN OrphWeight["C"] ELSE 0)
    + Len(FloodOnly(ao)) * OrphWeight["O1"]
    + Len(FloodOnly(ao2)) * OrphWeight["O1"]

OrphGlobalLimit(co, ao, ao2) ==
    LET activePeers ==
        co
        \cup (IF Len(ao) > 0 THEN {"A"} ELSE {})
        \cup (IF Len(ao2) > 0 THEN {"A2"} ELSE {})
    IN Cardinality(activePeers) * MaxOrphPerPeer

PeerOrphUsage(seq) ==
    Len(FloodOnly(seq)) * OrphWeight["O1"]
    + (IF "C" \in Range(seq) THEN OrphWeight["C"] ELSE 0)

RECURSIVE TrimAdvOrphs(_, _, _)
TrimAdvOrphs(co, ao, ao2) ==
    IF OrphUsageOf(co, ao, ao2) <= OrphGlobalLimit(co, ao, ao2) \/ (Len(ao) = 0 /\ Len(ao2) = 0)
    THEN [co |-> co, ao |-> ao, ao2 |-> ao2]
    ELSE IF PeerOrphUsage(ao) >= PeerOrphUsage(ao2)
    THEN LET co1 == IF Head(ao) = "C" THEN co \ {"A"} ELSE co
         IN TrimAdvOrphs(co1, Tail(ao), ao2)
    ELSE LET co1 == IF Head(ao2) = "C" THEN co \ {"A2"} ELSE co
         IN TrimAdvOrphs(co1, ao, Tail(ao2))

LimitOrphState(co, cr, ao, ao2) ==
    IF OrphUsageOf(co, ao, ao2) <= OrphGlobalLimit(co, ao, ao2)
    THEN [co |-> co, cr |-> cr, ao |-> ao, ao2 |-> ao2]
    ELSE IF Mut = "no_orph_peer_isolation" /\ co # {}
    THEN LET tr == TrimAdvOrphs({}, FloodOnly(ao), FloodOnly(ao2))
         IN [co |-> {}, cr |-> {}, ao |-> tr.ao, ao2 |-> tr.ao2]
    ELSE LET tr == TrimAdvOrphs(co, ao, ao2)
         IN [co |-> tr.co, cr |-> cr \cap tr.co, ao |-> tr.ao, ao2 |-> tr.ao2]

CheckEphemeralOk(pkg, P) ==
    IF Mut = "no_ephemeral_check" THEN TRUE
    ELSE \A t \in pkg :
           \A par \in (pkg \cup P) :
             MP!MpParent(par, t) => TxDustOut[par] \subseteq TxIn[t]

PaysForRBFCheck(origFee, replFee, replSize) ==
    replFee >= origFee + IncRelayRate * replSize

DiagramImproves(oldMain, newMain) ==
    IF Mut = "no_rbf_diagram" THEN TRUE
    ELSE LET oldF == SumOf(oldMain, TxFee)
             oldS == SumOf(oldMain, TxSize)
             newF == SumOf(newMain, TxFee)
             newS == SumOf(newMain, TxSize)
         IN IF oldS = 0 THEN TRUE
            ELSE FRGt(newF, newS, oldF, oldS) /\ newF >= oldF

ForgetBothP(r) == TR!DelAll(TR!DelAll(r, "Pt", EmptyReq), "Pw", EmptyReq)

HasPeerInFlight(r, p) == r[<<p, "Pt">>].st = "REQ" \/ r[<<p, "Pw">>].st = "REQ"

HasAdvInFlight(r) == \E a \in AdvPeers : HasPeerInFlight(r, a)

HasAnyInFlight(r) == \E p \in Peers : HasPeerInFlight(r, p)

ExpirePeer(r, p) ==
    LET r1 == IF r[<<p, "Pt">>].st = "REQ" THEN TR!Complete(r, p, "Pt", TRUE, EmptyReq) ELSE r
    IN IF r1[<<p, "Pw">>].st = "REQ" THEN TR!Complete(r1, p, "Pw", TRUE, EmptyReq) ELSE r1

ExpireAllPeers(r) ==
    LET r1 == ExpirePeer(ExpirePeer(r, "H"), "A")
    IN IF "A2" \in AdvPeers THEN ExpirePeer(r1, "A2") ELSE r1

MalTag(a) == IF a = "A" THEN "P_mal" ELSE "P_mal2"

Init ==
    /\ req = [k \in Peers \X ReqHashes |-> EmptyReq]
    /\ reqExpired = FALSE
    /\ cOrph = {}
    /\ cRecon = {}
    /\ advOrph = <<>>
    /\ adv2Orph = <<>>
    /\ rej = {}
    /\ recons = {}
    /\ mp = {}
    /\ minFee = MinRelayRate
    /\ tmpl = {}
    /\ tmplTip = "base"
    /\ tip = "base"
    /\ confFilt = FALSE

HAnnounceP ==
    /\ "P" \notin mp
    /\ "P" \notin ConfirmedOf(tip)
    /\ ~confFilt
    /\ "P" \notin rej
    /\ "P" \notin recons
    /\ req[<<"H", "Pw">>].st = "-"
    /\ req' = TR!AnnounceEntry(req, "H", "Pw", 0, TRUE)
    /\ UNCHANGED <<reqExpired, cOrph, cRecon, advOrph, adv2Orph, rej, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>

AAnnounceP(a) ==
    /\ a \in AdvPeers
    /\ "P" \notin mp
    /\ "P" \notin ConfirmedOf(tip)
    /\ ~confFilt
    /\ "P" \notin rej
    /\ "P" \notin recons
    /\ req[<<a, "Pw">>].st = "-"
    /\ req' = TR!AnnounceEntry(req, a, "Pw", 0, TRUE)
    /\ UNCHANGED <<reqExpired, cOrph, cRecon, advOrph, adv2Orph, rej, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>

AAnnounceC(a) ==
    /\ a = "A"
    /\ "H" \in cOrph
    /\ a \notin cOrph
    /\ "P" \notin mp
    /\ "P" \notin ConfirmedOf(tip)
    /\ ~confFilt
    /\ "P" \notin rej
    /\ (Mut # "no_orph_add_ann" \/ req[<<a, "Pt">>].st = "-")
    /\ IF Mut = "no_orph_add_ann" THEN
         /\ UNCHANGED <<cOrph, advOrph, adv2Orph>>
         /\ req' = TR!AnnounceEntry(req, a, "Pt", 0, TRUE)
       ELSE
         /\ cOrph' = ORPH!AddOrphAnnouncer(OrphAbsMap, "C", a)["C"]
         /\ advOrph' = IF a = "A" THEN Append(advOrph, "C") ELSE advOrph
         /\ adv2Orph' = IF a = "A2" THEN Append(adv2Orph, "C") ELSE adv2Orph
         /\ req' = IF req[<<a, "Pt">>].st = "-"
                   THEN TR!AnnounceEntry(req, a, "Pt", 0, TRUE)
                   ELSE req
    /\ UNCHANGED <<reqExpired, cRecon, rej, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>

GetReq(p) ==
    /\ p \in Peers
    /\ LET rBase == IF reqExpired THEN ExpireAllPeers(req) ELSE req
           dropP == "P" \in mp \/ "P" \in ConfirmedOf(tip) \/ confFilt \/ "P" \in rej
           reqSet == {h \in ReqHashes : TR!RequestableEntry(rBase, ReqRank, 0, p, h, TRUE)}
       IN /\ reqSet # {} \/ (reqExpired /\ HasAnyInFlight(req))
          /\ req' = [k \in Peers \X ReqHashes |->
                       IF k[2] \in reqSet /\ dropP THEN EmptyReq
                       ELSE IF k[1] = p /\ k[2] \in reqSet THEN [rBase[k] EXCEPT !.st = "REQ"]
                       ELSE rBase[k]]
          /\ reqExpired' = FALSE
    /\ UNCHANGED <<cOrph, cRecon, advOrph, adv2Orph, rej, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>

TickReqTimeout ==
    /\ HasAdvInFlight(req)
    /\ ~HasPeerInFlight(req, "H")
    /\ ~reqExpired
    /\ reqExpired' = TRUE
    /\ UNCHANGED <<req, cOrph, cRecon, advOrph, adv2Orph, rej, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>

ANotFoundP(a) ==
    /\ a \in AdvPeers
    /\ HasPeerInFlight(req, a)
    /\ LET r1 == ExpirePeer(req, a)
       IN /\ req' = r1
          /\ reqExpired' = IF HasAnyInFlight(r1) THEN reqExpired ELSE FALSE
    /\ UNCHANGED <<cOrph, cRecon, advOrph, adv2Orph, rej, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>

ASendPmal(a) ==
    /\ a \in AdvPeers
    /\ MalTag(a) \notin rej
    /\ "P" \notin mp
    /\ "P" \notin ConfirmedOf(tip)
    /\ LET r1 == IF req[<<a, "Pt">>].st \in {"CAND", "REQ"}
                 THEN TR!Complete(req, a, "Pt", TRUE, EmptyReq)
                 ELSE req
       IN /\ req' = r1
          /\ reqExpired' = IF HasAnyInFlight(r1) THEN reqExpired ELSE FALSE
    /\ rej' = rej \cup {MalTag(a)}
    /\ UNCHANGED <<cOrph, cRecon, advOrph, adv2Orph, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>

SubmitC(fromRecon) ==
    LET pAvail == "P" \in mp \/ "P" \in ConfirmedOf(tip)
        hasJ == "J" \in mp
        hasJd == "J_diag" \in mp
        hasJ2 == "J2" \in mp
        sib == IF hasJ THEN {"J"} ELSE IF hasJd THEN {"J_diag"} ELSE {}
        mainSz == SumOf(mp \cap MainTxs, TxSize) + TxSize["C"]
        coAfter == IF fromRecon THEN {} ELSE cOrph
        aoAfter == IF fromRecon THEN FloodOnly(advOrph) ELSE advOrph
        ao2After == IF fromRecon THEN FloodOnly(adv2Orph) ELSE adv2Orph
        trAfter == TrimAdvOrphs(coAfter, aoAfter, ao2After)
        trEmpty == TrimAdvOrphs({}, FloodOnly(advOrph), FloodOnly(adv2Orph))
    IN IF pAvail THEN
         IF ~IsV3Mode THEN
           IF mainSz > ClusterSizeMax THEN
             /\ rej' = rej \cup {"C"}
             /\ cOrph' = trAfter.co
             /\ cRecon' = IF fromRecon THEN {} ELSE cRecon
             /\ advOrph' = trAfter.ao
             /\ adv2Orph' = trAfter.ao2
             /\ UNCHANGED <<req, reqExpired, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>
           ELSE
             LET trimmed == TrimPool(mp \cup {"C"}, minFee)
             IN /\ mp' = trimmed.p
                /\ minFee' = trimmed.mf
                /\ cOrph' = {}
                /\ cRecon' = {}
                /\ advOrph' = trEmpty.ao
                /\ adv2Orph' = trEmpty.ao2
                /\ UNCHANGED <<req, reqExpired, rej, recons, tmpl, tmplTip, tip, confFilt>>
         ELSE IF "P" \in ConfirmedOf(tip) THEN
           LET trimmed == TrimPool(mp \cup {"C"}, minFee)
           IN /\ mp' = trimmed.p
              /\ minFee' = trimmed.mf
              /\ cOrph' = {}
              /\ cRecon' = {}
              /\ advOrph' = trEmpty.ao
              /\ adv2Orph' = trEmpty.ao2
              /\ UNCHANGED <<req, reqExpired, rej, recons, tmpl, tmplTip, tip, confFilt>>
         ELSE IF hasJ2 THEN
           /\ rej' = rej \cup {"C"}
           /\ cOrph' = trAfter.co
           /\ cRecon' = IF fromRecon THEN {} ELSE cRecon
           /\ advOrph' = trAfter.ao
           /\ adv2Orph' = trAfter.ao2
           /\ UNCHANGED <<req, reqExpired, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>
         ELSE IF sib # {} THEN
           IF Mut = "no_truc_sibling_evict" THEN
             /\ rej' = rej \cup {"C"}
             /\ cOrph' = trAfter.co
             /\ cRecon' = IF fromRecon THEN {} ELSE cRecon
             /\ advOrph' = trAfter.ao
             /\ adv2Orph' = trAfter.ao2
             /\ UNCHANGED <<req, reqExpired, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>
           ELSE
             LET candMp == (mp \ sib) \cup {"C"}
                 trimmed == TrimPool(candMp, minFee)
             IN /\ PaysForRBFCheck(SumOf(sib, TxFee), TxFee["C"], TxSize["C"])
                /\ DiagramImproves(mp \cap MainTxs, candMp \cap MainTxs)
                /\ mp' = trimmed.p
                /\ minFee' = trimmed.mf
                /\ cOrph' = {}
                /\ cRecon' = {}
                /\ advOrph' = trEmpty.ao
                /\ adv2Orph' = trEmpty.ao2
                /\ UNCHANGED <<req, reqExpired, rej, recons, tmpl, tmplTip, tip, confFilt>>
         ELSE
           LET trimmed == TrimPool(mp \cup {"C"}, minFee)
           IN /\ mp' = trimmed.p
              /\ minFee' = trimmed.mf
              /\ cOrph' = {}
              /\ cRecon' = {}
              /\ advOrph' = trEmpty.ao
              /\ adv2Orph' = trEmpty.ao2
              /\ UNCHANGED <<req, reqExpired, rej, recons, tmpl, tmplTip, tip, confFilt>>
       ELSE
         IF fromRecon THEN
           /\ cRecon' = {}
           /\ UNCHANGED <<req, reqExpired, cOrph, advOrph, adv2Orph, rej, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>
         ELSE IF "P" \in rej THEN
           /\ rej' = rej \cup {"C"}
           /\ cOrph' = {}
           /\ cRecon' = {}
           /\ advOrph' = trEmpty.ao
           /\ adv2Orph' = trEmpty.ao2
           /\ UNCHANGED <<req, reqExpired, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>
         ELSE
           LET co1 == ORPH!AddOrphAnnouncer(OrphAbsMap, "C", "H")["C"]
               lim == LimitOrphState(co1, cRecon, advOrph, adv2Orph)
           IN /\ cOrph' = lim.co
              /\ cRecon' = lim.cr
              /\ advOrph' = lim.ao
              /\ adv2Orph' = lim.ao2
              /\ req' = IF ~confFilt /\ req[<<"H", "Pt">>].st = "-"
                        THEN TR!AnnounceEntry(req, "H", "Pt", 0, TRUE)
                        ELSE req
              /\ UNCHANGED <<reqExpired, rej, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>

HSendC ==
    /\ "C" \notin mp
    /\ "C" \notin ConfirmedOf(tip)
    /\ "C" \notin rej
    /\ "H" \notin cOrph
    /\ SubmitC(FALSE)

ReconsiderC ==
    /\ "H" \in cRecon
    /\ "C" \notin mp
    /\ "C" \notin ConfirmedOf(tip)
    /\ SubmitC(TRUE)

SendP(p) ==
    /\ p \in Peers
    /\ IF p = "H"
       THEN req[<<"H", "Pt">>].st = "REQ" \/ req[<<"H", "Pw">>].st = "REQ"
       ELSE req[<<p, "Pt">>].st = "REQ" \/ req[<<p, "Pw">>].st = "REQ"
            \/ ("P" \notin mp /\ "P" \notin ConfirmedOf(tip) /\ ~confFilt /\ "P" \notin rej /\ "P" \notin recons)
    /\ LET r1 == TR!Complete(TR!Complete(req, p, "Pt", TRUE, EmptyReq), p, "Pw", TRUE, EmptyReq)
           rForgetW == TR!DelAll(r1, "Pw", EmptyReq)
       IN IF "P" \in mp \/ "P" \in ConfirmedOf(tip) \/ confFilt \/ "P" \in rej THEN
            /\ req' = r1
            /\ reqExpired' = IF HasAnyInFlight(r1) THEN reqExpired ELSE FALSE
            /\ UNCHANGED <<cOrph, cRecon, advOrph, adv2Orph, rej, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>
          ELSE IF Mut = "hard_reject_lowfee_parent" THEN
            /\ req' = ForgetBothP(r1)
            /\ reqExpired' = FALSE
            /\ rej' = rej \cup {"P"}
            /\ UNCHANGED <<cOrph, cRecon, advOrph, adv2Orph, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>
          ELSE IF p \in cOrph /\ Mut # "no_1p1c" /\ "C" \notin rej /\ FRGe(TxFee["C"], TxSize["P"] + TxSize["C"], minFee[1], minFee[2]) THEN
            LET trimmed == TrimPool(mp \cup {"P", "C"}, minFee)
                co0 == ORPH!EraseOrphTx(OrphAbsMap, "C")["C"]
                tr0 == TrimAdvOrphs(co0, FloodOnly(advOrph), FloodOnly(adv2Orph))
            IN /\ mp' = trimmed.p
               /\ minFee' = trimmed.mf
               /\ recons' = recons \cup {"P"}
               /\ req' = ForgetBothP(r1)
               /\ reqExpired' = FALSE
               /\ cOrph' = co0
               /\ cRecon' = {}
               /\ advOrph' = tr0.ao
               /\ adv2Orph' = tr0.ao2
               /\ UNCHANGED <<rej, tmpl, tmplTip, tip, confFilt>>
          ELSE
            /\ req' = rForgetW
            /\ reqExpired' = IF HasAnyInFlight(rForgetW) THEN reqExpired ELSE FALSE
            /\ recons' = recons \cup {"P"}
            /\ UNCHANGED <<cOrph, cRecon, advOrph, adv2Orph, rej, mp, minFee, tmpl, tmplTip, tip, confFilt>>

AFloodOrph(a) ==
    /\ a \in AdvPeers
    /\ a = "A" \/ Len(FloodOnly(adv2Orph)) = 0
    /\ LET nxt == NextFloodTx(IF a = "A" THEN advOrph ELSE adv2Orph, a)
       IN /\ nxt \notin Range(IF a = "A" THEN advOrph ELSE adv2Orph)
          /\ LET ao1 == IF a = "A" THEN Append(advOrph, nxt) ELSE advOrph
                 ao2_1 == IF a = "A2" THEN Append(adv2Orph, nxt) ELSE adv2Orph
                 lim == LimitOrphState(cOrph, cRecon, ao1, ao2_1)
             IN /\ cOrph' = lim.co
                /\ cRecon' = lim.cr
                /\ advOrph' = lim.ao
                /\ adv2Orph' = lim.ao2
    /\ UNCHANGED <<req, reqExpired, rej, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>

ASendPJ ==
    /\ "P" \notin mp
    /\ "P" \notin ConfirmedOf(tip)
    /\ ~confFilt
    /\ "P" \notin rej
    /\ "PJ" \notin recons
    /\ LET rNoW == TR!DelAll(req, "Pw", EmptyReq)
       IN IF ~FRGe(TxFee["J"], TxSize["P"] + TxSize["J"], minFee[1], minFee[2]) THEN
            /\ req' = rNoW
            /\ reqExpired' = IF HasAnyInFlight(rNoW) THEN reqExpired ELSE FALSE
            /\ recons' = recons \cup {"P", "PJ"}
            /\ UNCHANGED <<cOrph, cRecon, advOrph, adv2Orph, rej, mp, minFee, tmpl, tmplTip, tip, confFilt>>
          ELSE
            LET trimmed == TrimPool(mp \cup {"P", "J"}, minFee)
                survived == "P" \in trimmed.p /\ "J" \in trimmed.p
            IN /\ mp' = trimmed.p
               /\ minFee' = trimmed.mf
               /\ IF survived THEN
                    /\ req' = ForgetBothP(req)
                    /\ reqExpired' = FALSE
                    /\ cRecon' = IF "H" \in cOrph THEN {"H"} ELSE cRecon
                    /\ recons' = recons \cup {"P"}
                  ELSE
                    /\ req' = rNoW
                    /\ reqExpired' = IF HasAnyInFlight(rNoW) THEN reqExpired ELSE FALSE
                    /\ cRecon' = cRecon
                    /\ recons' = recons \cup {"P", "PJ"}
               /\ UNCHANGED <<cOrph, advOrph, adv2Orph, rej, tmpl, tmplTip, tip, confFilt>>

ASendJDiag ==
    /\ IsV3Mode
    /\ "P" \in mp
    /\ "J" \in mp
    /\ "J2" \notin mp
    /\ "J_diag" \notin mp
    /\ "J_diag" \notin recons
    /\ LET candMp == (mp \ {"J"}) \cup {"J_diag"}
       IN IF PaysForRBFCheck(TxFee["J"], TxFee["J_diag"], TxSize["J_diag"])
             /\ DiagramImproves(mp \cap MainTxs, candMp \cap MainTxs)
          THEN LET trimmed == TrimPool(candMp, minFee)
               IN /\ mp' = trimmed.p
                  /\ minFee' = trimmed.mf
                  /\ UNCHANGED <<req, reqExpired, cOrph, cRecon, advOrph, adv2Orph, rej, recons, tmpl, tmplTip, tip, confFilt>>
          ELSE /\ recons' = recons \cup {"J_diag"}
               /\ UNCHANGED <<req, reqExpired, cOrph, cRecon, advOrph, adv2Orph, rej, mp, minFee, tmpl, tmplTip, tip, confFilt>>

ASendFiller(f) ==
    /\ f \in ActiveFillers
    /\ f \notin mp
    /\ FRGe(TxFee[f], TxSize[f], minFee[1], minFee[2])
    /\ LET trimmed == TrimPool(mp \cup {f}, minFee)
       IN /\ mp' = trimmed.p
          /\ minFee' = trimmed.mf
          /\ UNCHANGED <<req, reqExpired, cOrph, cRecon, advOrph, adv2Orph, rej, recons, tmpl, tmplTip, tip, confFilt>>

ASendEphemeralBad ==
    /\ HasDustMode
    /\ "Pe" \notin mp
    /\ "Je_bad" \notin rej
    /\ IF CheckEphemeralOk({"Pe", "Je_bad"}, mp) THEN
         LET trimmed == TrimPool(mp \cup {"Pe", "Je_bad"}, minFee)
         IN /\ mp' = trimmed.p
            /\ minFee' = trimmed.mf
            /\ UNCHANGED <<req, reqExpired, cOrph, cRecon, advOrph, adv2Orph, rej, recons, tmpl, tmplTip, tip, confFilt>>
       ELSE
         /\ rej' = rej \cup {"Je_bad"}
         /\ UNCHANGED <<req, reqExpired, cOrph, cRecon, advOrph, adv2Orph, recons, mp, minFee, tmpl, tmplTip, tip, confFilt>>

HSendEphemeralOk ==
    /\ HasDustMode
    /\ "Pe" \notin mp
    /\ CheckEphemeralOk({"Pe", "Ce"}, mp)
    /\ FRGe(TxFee["Ce"], TxSize["Pe"] + TxSize["Ce"], minFee[1], minFee[2])
    /\ LET trimmed == TrimPool(mp \cup {"Pe", "Ce"}, minFee)
       IN /\ mp' = trimmed.p
          /\ minFee' = trimmed.mf
          /\ UNCHANGED <<req, reqExpired, cOrph, cRecon, advOrph, adv2Orph, rej, recons, tmpl, tmplTip, tip, confFilt>>

RebuildTemplate ==
    /\ (tmpl # BestTemplate \/ tmplTip # tip)
    /\ MN!CanSubmitSolution(1 + TipIdx(tip), 1 + TipIdx(tip), FALSE, TRUE)
    /\ tmpl' = BestTemplate
    /\ tmplTip' = tip
    /\ UNCHANGED <<req, reqExpired, cOrph, cRecon, advOrph, adv2Orph, rej, recons, mp, minFee, tip, confFilt>>

ConnectBlkA ==
    /\ HasReorgMode
    /\ tip = "base"
    /\ tip' = "blkA"
    /\ confFilt' = TRUE
    /\ rej' = {}
    /\ recons' = {}
    /\ mp' = mp \ {"P", "J", "J_diag"}
    /\ req' = ForgetBothP(req)
    /\ reqExpired' = FALSE
    /\ cRecon' = IF "H" \in cOrph THEN {"H"} ELSE cRecon
    /\ UNCHANGED <<cOrph, advOrph, adv2Orph, minFee, tmpl, tmplTip>>

ASendJ2 ==
    /\ HasReorgMode
    /\ tip = "blkA"
    /\ "J2" \notin mp
    /\ FRGe(TxFee["J2"], TxSize["J2"], minFee[1], minFee[2])
    /\ LET trimmed == TrimPool(mp \cup {"J2"}, minFee)
       IN /\ mp' = trimmed.p
          /\ minFee' = trimmed.mf
    /\ UNCHANGED <<req, reqExpired, cOrph, cRecon, advOrph, adv2Orph, rej, recons, tmpl, tmplTip, tip, confFilt>>

ReorgToBlkB2 ==
    /\ HasReorgMode
    /\ tip = "blkA"
    /\ tip' = "blkB2"
    /\ confFilt' = FALSE
    /\ rej' = {}
    /\ recons' = {}
    /\ LET trimmed == TrimPool(mp \cup {"P", "J"}, minFee)
       IN /\ mp' = trimmed.p
          /\ minFee' = trimmed.mf
    /\ UNCHANGED <<req, reqExpired, cOrph, cRecon, advOrph, adv2Orph, tmpl, tmplTip>>

ConnectBlkB3 ==
    /\ HasReorgMode
    /\ tip = "blkB2"
    /\ tip' = "blkB3"
    /\ confFilt' = TRUE
    /\ rej' = {}
    /\ recons' = {}
    /\ mp' = mp \ {"P", "J", "J_diag", "J2"}
    /\ req' = ForgetBothP(req)
    /\ reqExpired' = FALSE
    /\ cRecon' = IF "H" \in cOrph THEN {"H"} ELSE cRecon
    /\ UNCHANGED <<cOrph, advOrph, adv2Orph, minFee, tmpl, tmplTip>>

Next ==
    \/ HAnnounceP
    \/ \E a \in AdvPeers : AAnnounceP(a)
    \/ \E a \in AdvPeers : AAnnounceC(a)
    \/ \E p \in Peers : GetReq(p)
    \/ TickReqTimeout
    \/ \E a \in AdvPeers : ANotFoundP(a)
    \/ \E a \in AdvPeers : ASendPmal(a)
    \/ HSendC
    \/ ReconsiderC
    \/ \E p \in Peers : SendP(p)
    \/ \E a \in AdvPeers : AFloodOrph(a)
    \/ ASendPJ
    \/ ASendJDiag
    \/ \E f \in ActiveFillers : ASendFiller(f)
    \/ ASendEphemeralBad
    \/ HSendEphemeralOk
    \/ RebuildTemplate
    \/ ConnectBlkA
    \/ ASendJ2
    \/ ReorgToBlkB2
    \/ ConnectBlkB3

Fair ==
    /\ WF_vars(HAnnounceP)
    /\ \A p \in Peers : WF_vars(GetReq(p))
    /\ WF_vars(TickReqTimeout)
    /\ WF_vars(SendP("H"))
    /\ WF_vars(HSendC)
    /\ WF_vars(ReconsiderC)
    /\ WF_vars(RebuildTemplate)
    /\ WF_vars(ConnectBlkB3)

Spec == Init /\ [][Next]_vars
FairSpec == Init /\ [][Next]_vars /\ Fair

TypeOK ==
    /\ req \in [Peers \X ReqHashes -> [st : {"-", "CAND", "REQ", "COMP"}, t : {0}, pref : BOOLEAN]]
    /\ reqExpired \in BOOLEAN
    /\ cOrph \subseteq Peers
    /\ cRecon \subseteq {"H"}
    /\ Len(FloodOnly(advOrph)) <= 3 /\ Range(advOrph) \subseteq OrphFloodTxsA \cup {"C"}
    /\ Len(FloodOnly(adv2Orph)) <= 2 /\ Range(adv2Orph) \subseteq OrphFloodTxsA2 \cup {"C"}
    /\ rej \subseteq RejDomain
    /\ recons \subseteq ReconsDomain
    /\ mp \subseteq MpDomain
    /\ minFee[1] >= 1 /\ minFee[2] >= 1
    /\ tmpl \subseteq MpDomain
    /\ tmplTip \in Tips
    /\ tip \in Tips
    /\ confFilt \in BOOLEAN

ComponentInvs ==
    /\ TR!AbsTypeOK
    /\ TR!AbsOneInFlight
    /\ TR!AbsNoOnlyCompleted
    /\ ORPH!AbsTypeOK
    /\ ORPH!AbsReconSubset
    /\ MP!AbsTypeOK
    /\ MP!AbsNoConflicts
    /\ MN!AbsTypeOK

ComponentSteps ==
    MP!AbsStepSpec

TrucInv == MP!AbsTrucOK

WNoPostReorgTrucCluster ==
    ~(~TrucInv /\ {"P", "J", "J2"} \subseteq mp /\ "C" \in rej)

EphemeralDustSpent ==
    \A t \in mp : \A o \in TxDustOut[t] : \E c \in mp : o \in TxIn[c]

TemplateValid ==
    /\ BestTemplate \subseteq mp
    /\ IsAncClosed(BestTemplate, mp)
    /\ SumOf(BestTemplate, TxSize) <= BlockSizeCap
    /\ SumOf(tmpl, TxSize) <= BlockSizeCap

TemplateFeerateOrder ==
    (tmplTip = tip /\ tmpl = BestTemplate /\ {"P", "C"} \subseteq mp) => "C" \in tmpl

NoHonestPermanentReject ==
    "P" \notin rej /\ "C" \notin rej

NoDiagramRegression ==
    "J_diag" \notin mp

RescueEventuallyInMempool ==
    <>("C" \in mp \/ "C" \in ConfirmedOf(tip))

RescueEventuallyInTemplate ==
    <>("C" \in tmpl \/ "C" \in ConfirmedOf(tip))

====
