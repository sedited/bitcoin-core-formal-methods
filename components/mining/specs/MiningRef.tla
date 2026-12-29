---- MODULE MiningRef ----
EXTENDS Mining

AbsLive == [t \in T |-> impl[t] = "live"]
AbsRunning == sd \in Running

If == INSTANCE Mining_If WITH
    Slots <- T,
    FeeThresh <- 1,
    absTip <- tip,
    absFees <- fees,
    absLive <- AbsLive,
    absPrev <- prev,
    absTfee <- tfee,
    absIntr <- intr,
    absSubd <- subd,
    absRunning <- AbsRunning

RefTypeOK == If!AbsTypeOK

RefHelpers ==
    /\ \A t \in T :
         If!CanSubmitSolution(prev[t], tip, subd[t], AbsRunning) =
           (AbsRunning /\ ~subd[t] /\ prev[t] = tip)
    /\ \A t \in T :
         If!WaitNextWakes(tip, prev[t], fees, tfee[t], intr[t]) =
           (~intr[t] /\ (tip # prev[t] \/ fees >= tfee[t] + 1))
    /\ \A t \in T :
         If!WaitNextNullOnIntr(intr[t]) = intr[t]

RefSpec == If!AbsSpec

====
