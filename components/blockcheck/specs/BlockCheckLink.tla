-------------------------- MODULE BlockCheckLink --------------------------
EXTENDS BlockCheck

VARIABLES
    evOp,
    evBlk,
    evMode,
    evOut

linkVars == <<vars, evOp, evBlk, evMode, evOut>>

LinkInit ==
    /\ Init
    /\ evOp = "init"
    /\ evBlk = 0
    /\ evMode = "honest"
    /\ evOut = "ok"

LinkTypeOK ==
    /\ TypeOK
    /\ evOp \in {"init", "hdr", "blk", "reconsider"}
    /\ evBlk \in Blocks
    /\ evMode \in DeliveryModes
    /\ evOut \in {"ok", "header_reject", "mutated_drop", "invalid_poison"}

LDeliverHeader(b, badHdr) ==
    /\ (badHdr => b \notin hdrOk)
    /\ (~badHdr => (b \notin hdrOk \/ b \in invalidPoisoned))
    /\ DeliverHeader(b, badHdr)
    /\ evOp' = "hdr"
    /\ evBlk' = b
    /\ evMode' = IF badHdr THEN "bad_header" ELSE "honest"
    /\ evOut' = HeaderOutcome(b, badHdr)

LDeliverBlock(b, mode) ==
    /\ (mode = "bad_header" => b \notin hdrOk)
    /\ (mode # "honest" => b \notin validData)
    /\ DeliverBlock(b, mode)
    /\ evOp' = "blk"
    /\ evBlk' = b
    /\ evMode' = mode
    /\ evOut' = BlockOutcome(b, mode)

LReconsider(b) ==
    /\ Reconsider(b)
    /\ evOp' = "reconsider"
    /\ evBlk' = b
    /\ evMode' = "honest"
    /\ evOut' = "ok"

LinkNext ==
    \/ \E b \in Blocks \ {0}, badHdr \in BOOLEAN : LDeliverHeader(b, badHdr)
    \/ \E b \in Blocks \ {0}, mode \in DeliveryModes : LDeliverBlock(b, mode)
    \/ \E b \in Blocks \ {0} : LReconsider(b)

LinkSpec == LinkInit /\ [][LinkNext]_linkVars

=============================================================================
