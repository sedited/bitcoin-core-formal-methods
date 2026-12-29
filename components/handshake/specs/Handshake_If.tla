---- MODULE Handshake_If ----
EXTENDS Integers

CONSTANTS Endpoints

VARIABLES absPhase, absWtx, absA2, absRc

absVars == <<absPhase, absWtx, absA2, absRc>>

IsHandshaked(phase) == phase = "conn"

CanAcceptNeg(phase) == phase = "ver"

CanAcceptPostVerack(phase) == phase = "conn"

ReconSurvivesVerack(wtx, rc) == IF wtx /\ rc = "reg" THEN "reg" ELSE "none"

AbsInit ==
    /\ absPhase = [e \in Endpoints |-> "init"]
    /\ absWtx = [e \in Endpoints |-> FALSE]
    /\ absA2 = [e \in Endpoints |-> FALSE]
    /\ absRc = [e \in Endpoints |-> "none"]

AbsTypeOK ==
    /\ absPhase \in [Endpoints -> {"init", "ver", "conn", "disc"}]
    /\ absWtx \in [Endpoints -> BOOLEAN]
    /\ absA2 \in [Endpoints -> BOOLEAN]
    /\ absRc \in [Endpoints -> {"none", "pre", "reg"}]

AbsReconValid ==
    \A e \in Endpoints :
        IsHandshaked(absPhase[e]) /\ absRc[e] # "none" => (absWtx[e] /\ absRc[e] = "reg")

AbsRecvVersion(e) ==
    /\ e \in Endpoints
    /\ absPhase[e] = "init"
    /\ absPhase' = [absPhase EXCEPT ![e] = "ver"]
    /\ absRc'[e] \in {"none", "pre"}
    /\ \A o \in Endpoints \ {e} : absRc'[o] = absRc[o]
    /\ UNCHANGED <<absWtx, absA2>>

AbsNegotiate(e) ==
    /\ e \in Endpoints
    /\ CanAcceptNeg(absPhase[e])
    /\ UNCHANGED absPhase
    /\ \/ /\ absWtx' = [absWtx EXCEPT ![e] = TRUE]
          /\ UNCHANGED <<absA2, absRc>>
       \/ /\ absA2' = [absA2 EXCEPT ![e] = TRUE]
          /\ UNCHANGED <<absWtx, absRc>>
       \/ /\ absRc[e] = "pre"
          /\ absRc' = [absRc EXCEPT ![e] = "reg"]
          /\ UNCHANGED <<absWtx, absA2>>

AbsComplete(e) ==
    /\ e \in Endpoints
    /\ CanAcceptNeg(absPhase[e])
    /\ absPhase' = [absPhase EXCEPT ![e] = "conn"]
    /\ absRc' = [absRc EXCEPT ![e] = ReconSurvivesVerack(absWtx[e], absRc[e])]
    /\ UNCHANGED <<absWtx, absA2>>

AbsDisconnect(e) ==
    /\ e \in Endpoints
    /\ absPhase[e] # "disc"
    /\ absPhase' = [absPhase EXCEPT ![e] = "disc"]
    /\ UNCHANGED <<absWtx, absA2, absRc>>

AbsNext ==
    \E e \in Endpoints :
        \/ AbsRecvVersion(e)
        \/ AbsNegotiate(e)
        \/ AbsComplete(e)
        \/ AbsDisconnect(e)

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
