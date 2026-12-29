---- MODULE Mining_If ----
EXTENDS Naturals

CONSTANTS Slots, FeeThresh

VARIABLES absTip, absFees, absLive, absPrev, absTfee, absIntr, absSubd, absRunning

absVars == <<absTip, absFees, absLive, absPrev, absTfee, absIntr, absSubd, absRunning>>

CanSubmitSolution(tmplPrev, curTip, subd, running) ==
    running /\ ~subd /\ tmplPrev = curTip

FeeWaitTriggered(curFees, tmplFee) ==
    curFees >= tmplFee + FeeThresh

WaitNextWakes(curTip, tmplPrev, curFees, tmplFee, interrupted) ==
    ~interrupted /\ (curTip # tmplPrev \/ FeeWaitTriggered(curFees, tmplFee))

WaitNextNullOnIntr(interrupted) == interrupted

AbsInit ==
    /\ absTip = 1
    /\ absFees = 0
    /\ absLive \in [Slots -> BOOLEAN]
    /\ absPrev = [t \in Slots |-> 1]
    /\ absTfee = [t \in Slots |-> 0]
    /\ absIntr = [t \in Slots |-> FALSE]
    /\ absSubd = [t \in Slots |-> FALSE]
    /\ absRunning = TRUE

AbsTypeOK ==
    /\ absTip \in Nat /\ absTip >= 1
    /\ absFees \in Nat
    /\ absLive \in [Slots -> BOOLEAN]
    /\ absPrev \in [Slots -> Nat]
    /\ absTfee \in [Slots -> Nat]
    /\ absIntr \in [Slots -> BOOLEAN]
    /\ absSubd \in [Slots -> BOOLEAN]
    /\ absRunning \in BOOLEAN

AbsNewTip ==
    /\ absTip' = absTip + 1
    /\ UNCHANGED <<absFees, absLive, absPrev, absTfee, absIntr, absSubd, absRunning>>

AbsFeeRise ==
    /\ absFees' = absFees + 1
    /\ UNCHANGED <<absTip, absLive, absPrev, absTfee, absIntr, absSubd, absRunning>>

AbsCreateTemplate(t) ==
    /\ t \in Slots
    /\ ~absLive[t]
    /\ absLive' = [absLive EXCEPT ![t] = TRUE]
    /\ absPrev' = [absPrev EXCEPT ![t] = absTip]
    /\ absTfee' = [absTfee EXCEPT ![t] = absFees]
    /\ UNCHANGED <<absTip, absFees, absIntr, absSubd, absRunning>>

AbsFreeTemplate(t) ==
    /\ t \in Slots
    /\ absLive[t]
    /\ absLive' = [absLive EXCEPT ![t] = FALSE]
    /\ UNCHANGED <<absTip, absFees, absPrev, absTfee, absIntr, absSubd, absRunning>>

AbsInterrupt(t) ==
    /\ t \in Slots
    /\ absIntr' = [absIntr EXCEPT ![t] = ~absIntr[t]]
    /\ UNCHANGED <<absTip, absFees, absLive, absPrev, absTfee, absSubd, absRunning>>

AbsSubmit(t) ==
    /\ t \in Slots
    /\ CanSubmitSolution(absPrev[t], absTip, absSubd[t], absRunning)
    /\ absTip' = absTip + 1
    /\ absSubd' = [absSubd EXCEPT ![t] = TRUE]
    /\ UNCHANGED <<absFees, absLive, absPrev, absTfee, absIntr, absRunning>>

AbsShutdown ==
    /\ absRunning
    /\ absRunning' = FALSE
    /\ UNCHANGED <<absTip, absFees, absLive, absPrev, absTfee, absIntr, absSubd>>

AbsNext ==
    \/ AbsNewTip
    \/ AbsFeeRise
    \/ AbsShutdown
    \/ \E t \in Slots :
         AbsCreateTemplate(t) \/ AbsFreeTemplate(t) \/ AbsInterrupt(t) \/ AbsSubmit(t)

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
