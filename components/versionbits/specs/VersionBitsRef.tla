---- MODULE VersionBitsRef ----
EXTENDS VersionBits

If == INSTANCE VersionBits_If WITH
    Blocks <- Blocks,
    absKnown <- known,
    absState <- state,
    absSince <- since

RefTypeOK == If!AbsTypeOK

RefHelpers ==
    /\ (obs.kind = "deploy" =>
          /\ obs.bip9After = If!AbsActiveAfter(state, obs.blk)
          /\ obs.bip9At = If!AbsActiveAt(state, Par, NoBlk, GenState = "ACTIVE", obs.blk))
    /\ (obs.kind = "state" =>
          /\ obs.st = state[obs.blk]
          /\ obs.sh = since[obs.blk])
    /\ \A b \in known :
          /\ (Par[b] /= NoBlk =>
                /\ If!ValidVBTransition(state[Par[b]], state[b])
                /\ (If!IsTerminalVB(state[Par[b]]) => state[b] = state[Par[b]])
                /\ (state[b] = state[Par[b]] => since[b] = since[Par[b]])
                /\ (state[b] /= state[Par[b]] => since[b] = Height[b] + 1))
          /\ (state[b] = "DEFINED" => since[b] = 0)

RefNoRestartStep ==
    \/ \E b \in Blocks \ known, s \in If!VBStates : If!AbsRecordBlock(b, s, since'[b])
    \/ If!AbsClearCache
    \/ UNCHANGED If!absVars

RefActionMatch ==
    /\ \A b \in Blocks \ known, sig \in BOOLEAN, dt \in TimeSteps :
         MineBlock(b, sig, dt) => If!AbsRecordBlock(b, state'[b], since'[b])
    /\ ((\E b \in known : QueryState(b) \/ QueryDeployStatus(b)) \/ ClearCache) => If!AbsClearCache

RefSpec == If!AbsSpec /\ [][RefNoRestartStep /\ RefActionMatch]_vars

====
