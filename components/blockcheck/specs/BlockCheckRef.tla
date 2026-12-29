--------------------------- MODULE BlockCheckRef ---------------------------
EXTENDS BlockCheck

If == INSTANCE BlockCheck_If WITH
    Blocks <- Blocks,
    absHdrOk <- hdrOk,
    absMutatedDropped <- mutatedDropped,
    absInvalidPoisoned <- invalidPoisoned

RefTypeOK ==
    /\ If!AbsTypeOK
    /\ If!AbsHeaderBeforePoison
    /\ If!AbsHeaderBeforeMutDrop

RefHelpers ==
    /\ \A b \in Blocks \ {0} :
        /\ If!HeaderVersionOk(BlkVer[b], Bip34Active, Bip66Active, Bip65Active) = VersionGateOk(b)
        /\ If!TimeOk(BlkTime[b], MtpOf(Par[b]), MaxFuture) = TimeGateOk(b)
        /\ \A badHdr \in BOOLEAN :
             LET ho == HeaderOutcome(b, badHdr)
             IN /\ ho \in If!BlockCheckOutcomes
                /\ (badHdr => ~If!OutcomeAllowsRetry(ho) /\ ~If!OutcomePoisons(ho))
        /\ \A mode \in DeliveryModes :
             LET bo == BlockOutcome(b, mode)
             IN /\ bo \in If!BlockCheckOutcomes
                /\ (If!OutcomePoisons(bo) => (b \in invalidPoisoned \/ ~HonestBlock(b)))
                /\ (mode = "mutated_merkle" /\ b \notin invalidPoisoned /\ b \notin validData =>
                      If!OutcomeAllowsRetry(bo) /\ ~If!OutcomePoisons(bo))
    /\ \A b \in validData \ {0} :
        /\ If!HeaderVersionOk(BlkVer[b], Bip34Active, Bip66Active, Bip65Active)
        /\ If!TimeOk(BlkTime[b], MtpOf(Par[b]), MaxFuture)

RefActionMatch ==
    /\ \A b \in Blocks \ {0}, badHdr \in BOOLEAN :
         DeliverHeader(b, badHdr) =>
           IF HeaderOutcome(b, badHdr) = "ok" /\ b \notin hdrOk
           THEN If!AbsAcceptHeader(b)
           ELSE UNCHANGED If!absVars
    /\ \A b \in Blocks \ {0}, mode \in DeliveryModes :
         DeliverBlock(b, mode) =>
           LET out == BlockOutcome(b, mode)
           IN CASE out = "mutated_drop" -> If!AbsMutatedDrop(b)
                [] out = "invalid_poison" ->
                     IF b \in invalidPoisoned THEN UNCHANGED If!absVars
                     ELSE If!AbsInvalidPoisonSet(b, {b} \cup (StrictDescendants(b) \cap hdrOk))
                [] OTHER -> UNCHANGED If!absVars
    /\ \A b \in Blocks \ {0} :
         Reconsider(b) =>
           IF Lineage(b) \cap invalidPoisoned # {}
           THEN If!AbsClearPoison(Lineage(b) \cap invalidPoisoned)
           ELSE UNCHANGED If!absVars

RefSpec == If!AbsSpec /\ [][RefActionMatch /\ If!AbsRestartStep]_vars

=============================================================================
