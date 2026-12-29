---------------------------- MODULE BlockCheck ----------------------------
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    Blocks,
    Par,
    BaseTimes,
    BaseHeight,
    HalvingInterval,
    BlkTime,
    MaxFuture,
    BlkVer,
    Bip34Active,
    Bip66Active,
    Bip65Active,
    SegwitActive,
    PowOk,
    CbHeightOk,
    WitnessOk,
    WeightOk,
    Mut

VARIABLES
    hdrOk,
    validData,
    mutatedDropped,
    invalidPoisoned

vars == <<hdrOk, validData, mutatedDropped, invalidPoisoned>>

DeliveryModes == {"honest", "mutated_merkle", "bad_witness_commit", "bad_header"}

RECURSIVE Ancestors(_)
Ancestors(b) ==
    IF b = 0 THEN {0}
    ELSE {b} \cup Ancestors(Par[b])

StrictAncestors(b) == Ancestors(b) \ {b}

StrictDescendants(b) == {c \in Blocks : b \in StrictAncestors(c)}

Lineage(b) == Ancestors(b) \cup StrictDescendants(b)

RECURSIVE Depth(_)
Depth(b) ==
    IF b = 0 THEN 0
    ELSE 1 + Depth(Par[b])

RECURSIVE WindowTimes(_, _)
WindowTimes(b, k) ==
    IF k = 0 THEN <<>>
    ELSE IF b = 0 THEN SubSeq(BaseTimes, Len(BaseTimes) - k + 1, Len(BaseTimes))
    ELSE Append(WindowTimes(Par[b], k - 1), BlkTime[b])

MedianOf(seq) ==
    LET n == Len(seq)
        mid == n \div 2
        idx == CHOOSE k \in 1..n :
            /\ Cardinality({i \in 1..n : seq[i] < seq[k]}) <= mid
            /\ Cardinality({i \in 1..n : seq[i] <= seq[k]}) > mid
    IN seq[idx]

MtpOf(b) == MedianOf(WindowTimes(b, 11))

RECURSIVE HalvePair(_, _)
HalvePair(p, k) ==
    IF k <= 0 \/ (p[1] = 0 /\ p[2] = 0) THEN p
    ELSE HalvePair(<<p[1] \div 2, ((p[1] % 2) * 100000000 + p[2]) \div 2>>, k - 1)

BlockSubsidy(h, interval) ==
    LET halvings == h \div interval
    IN IF halvings >= 64 THEN <<0, 0>> ELSE HalvePair(<<50, 0>>, halvings)

VersionGateOk(b) ==
    /\ (~Bip34Active \/ BlkVer[b] >= 2)
    /\ (~Bip66Active \/ BlkVer[b] >= 3)
    /\ (~Bip65Active \/ BlkVer[b] >= 4)

MtpGateOk(b) ==
    LET mtp == MtpOf(Par[b])
    IN IF Mut = "allow_mtp_equal"
       THEN BlkTime[b] >= mtp
       ELSE BlkTime[b] > mtp

TimeGateOk(b) ==
    /\ MtpGateOk(b)
    /\ BlkTime[b] <= MaxFuture

HeaderChecksPass(b, badHdr) ==
    /\ ~badHdr
    /\ b \in PowOk
    /\ Par[b] \in hdrOk
    /\ Par[b] \notin invalidPoisoned
    /\ TimeGateOk(b)
    /\ VersionGateOk(b)

HonestHeader(b) ==
    /\ b \in PowOk
    /\ BlkTime[b] > MtpOf(Par[b])
    /\ BlkTime[b] <= MaxFuture
    /\ VersionGateOk(b)

HonestBody(b) ==
    /\ (~Bip34Active \/ b \in CbHeightOk)
    /\ (~SegwitActive \/ b \in WitnessOk)
    /\ b \in WeightOk

HonestBlock(b) ==
    b = 0 \/ (HonestHeader(b) /\ HonestBody(b))

HeaderOutcome(b, badHdr) ==
    IF badHdr THEN "header_reject"
    ELSE IF b \in hdrOk THEN
        IF b \in invalidPoisoned THEN "invalid_poison" ELSE "ok"
    ELSE IF HeaderChecksPass(b, FALSE) THEN "ok"
    ELSE "header_reject"

BlockOutcome(b, mode) ==
    IF mode = "bad_header" THEN "header_reject"
    ELSE IF b \in invalidPoisoned THEN "invalid_poison"
    ELSE IF b \in validData THEN "ok"
    ELSE IF mode = "mutated_merkle" THEN
        IF Mut = "poison_on_mutated" THEN "invalid_poison" ELSE "mutated_drop"
    ELSE IF Bip34Active /\ Mut # "skip_bip34_height" /\ b \notin CbHeightOk THEN "invalid_poison"
    ELSE IF SegwitActive /\ Mut # "skip_witness_commit" /\ (mode = "bad_witness_commit" \/ b \notin WitnessOk) THEN
        IF Mut = "poison_on_mutated" THEN "invalid_poison" ELSE "mutated_drop"
    ELSE IF b \notin WeightOk THEN "invalid_poison"
    ELSE "ok"

Init ==
    /\ hdrOk = {0}
    /\ validData = {0}
    /\ mutatedDropped = {}
    /\ invalidPoisoned = {}

TypeOK ==
    /\ hdrOk \subseteq Blocks
    /\ validData \subseteq Blocks
    /\ mutatedDropped \subseteq Blocks
    /\ invalidPoisoned \subseteq Blocks
    /\ 0 \in hdrOk
    /\ 0 \in validData
    /\ 0 \notin invalidPoisoned

DeliverHeader(b, badHdr) ==
    /\ b \in Blocks \ {0}
    /\ badHdr \in BOOLEAN
    /\ IF b \notin hdrOk /\ HeaderChecksPass(b, badHdr)
       THEN hdrOk' = hdrOk \cup {b}
       ELSE UNCHANGED hdrOk
    /\ UNCHANGED <<validData, mutatedDropped, invalidPoisoned>>

DeliverBlock(b, mode) ==
    /\ b \in Blocks \ {0}
    /\ mode \in DeliveryModes
    /\ (mode = "bad_header" \/ b \in hdrOk)
    /\ LET out == BlockOutcome(b, mode)
       IN IF out = "header_reject" THEN
              UNCHANGED vars
          ELSE IF out = "mutated_drop" THEN
              /\ mutatedDropped' = mutatedDropped \cup {b}
              /\ UNCHANGED <<hdrOk, validData, invalidPoisoned>>
          ELSE IF out = "invalid_poison" THEN
              IF b \in invalidPoisoned THEN
                  UNCHANGED vars
              ELSE
                  /\ invalidPoisoned' = invalidPoisoned \cup {b} \cup (StrictDescendants(b) \cap hdrOk)
                  /\ UNCHANGED <<hdrOk, validData, mutatedDropped>>
          ELSE
              /\ validData' = validData \cup {b}
              /\ UNCHANGED <<hdrOk, mutatedDropped, invalidPoisoned>>

Reconsider(b) ==
    /\ b \in hdrOk \ {0}
    /\ Lineage(b) \cap invalidPoisoned # {}
    /\ invalidPoisoned' = invalidPoisoned \ Lineage(b)
    /\ UNCHANGED <<hdrOk, validData, mutatedDropped>>

Next ==
    \/ \E b \in Blocks \ {0}, badHdr \in BOOLEAN : DeliverHeader(b, badHdr)
    \/ \E b \in Blocks \ {0}, mode \in DeliveryModes : DeliverBlock(b, mode)
    \/ \E b \in Blocks \ {0} : Reconsider(b)

Spec == Init /\ [][Next]_vars

MutatedNeverPoisons ==
    \A b \in Blocks :
        (\A a \in Ancestors(b) : HonestBlock(a)) => b \notin invalidPoisoned

ValidRequiresHeader ==
    validData \subseteq hdrOk

PoisonExcludesValid ==
    \A b \in validData \cap invalidPoisoned :
        \E a \in StrictAncestors(b) : ~HonestBlock(a)

ContextualGatesEnforced ==
    \A b \in validData \ {0} :
        /\ BlkTime[b] > MtpOf(Par[b])
        /\ BlkTime[b] <= MaxFuture
        /\ VersionGateOk(b)
        /\ (~Bip34Active \/ b \in CbHeightOk)
        /\ (~SegwitActive \/ b \in WitnessOk)
        /\ b \in WeightOk

SubsidyValid ==
    \A b \in validData :
        LET s == BlockSubsidy(BaseHeight + Depth(b), HalvingInterval)
            ps == BlockSubsidy(BaseHeight + Depth(Par[b]), HalvingInterval)
        IN /\ s[1] >= 0 /\ s[2] >= 0 /\ s[2] < 100000000
           /\ (s[1] < ps[1] \/ (s[1] = ps[1] /\ s[2] <= ps[2]))

WNoHonestAfterMutated ==
    ~(\E b \in Blocks \ {0} : b \in mutatedDropped /\ b \in validData)

WNoDescendantPoisoned ==
    ~(\E p, c \in Blocks \ {0} :
        /\ Par[c] = p
        /\ p \in invalidPoisoned
        /\ c \in invalidPoisoned)

WNoSiblingStillPoisoned ==
    ~(\E p, c1, c2 \in Blocks \ {0} :
        /\ Par[c1] = p
        /\ Par[c2] = p
        /\ c1 # c2
        /\ p \notin invalidPoisoned
        /\ c1 \in hdrOk
        /\ c1 \notin invalidPoisoned
        /\ c2 \in invalidPoisoned)

=============================================================================
