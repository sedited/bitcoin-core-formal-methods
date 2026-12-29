---- MODULE I2PSession_If ----
EXTENDS Naturals

CONSTANTS Transient

VARIABLES
    absPhase,
    absKeySaved,
    absLastProxyErr

absVars == <<absPhase, absKeySaved, absLastProxyErr>>

Phases == {"IDLE", "READY", "DEAD_CTRL", "LISTENING"}

IsActivePhase(p) == p \in {"READY", "LISTENING"}

IsPortAllowed(port) == port = 0

IsPeerConnectError(res) == res \in {"CANT_REACH_PEER", "TIMEOUT"}

NeedsSessionTeardown(res) == res = "INVALID_ID"

AbsInit ==
    /\ absPhase = "IDLE"
    /\ absKeySaved = FALSE
    /\ absLastProxyErr = FALSE

AbsTypeOK ==
    /\ absPhase \in Phases
    /\ absKeySaved \in BOOLEAN
    /\ absLastProxyErr \in BOOLEAN

AbsTransientNoDisk ==
    Transient => ~absKeySaved

AbsListenOk ==
    /\ absPhase \in {"IDLE", "READY", "DEAD_CTRL"}
    /\ absPhase' = "LISTENING"
    /\ absKeySaved' = IF Transient THEN absKeySaved ELSE TRUE
    /\ absLastProxyErr' = FALSE

AbsListenFail ==
    /\ absPhase \in {"IDLE", "READY", "DEAD_CTRL"}
    /\ absPhase' \in IF absPhase = "READY" THEN {"IDLE", "READY"} ELSE {"IDLE"}
    /\ absKeySaved' \in IF Transient THEN {absKeySaved} ELSE {absKeySaved, TRUE}
    /\ absLastProxyErr' = FALSE

AbsAcceptOk ==
    /\ absPhase = "LISTENING"
    /\ absPhase' \in {"IDLE", "READY", "DEAD_CTRL"}
    /\ absLastProxyErr' = FALSE
    /\ UNCHANGED absKeySaved

AbsAcceptFail ==
    /\ absPhase = "LISTENING"
    /\ absPhase' \in {"IDLE", "READY"}
    /\ absLastProxyErr' = FALSE
    /\ UNCHANGED absKeySaved

AbsConnectOk ==
    /\ absPhase' = IF absPhase = "LISTENING" THEN "LISTENING" ELSE "READY"
    /\ absKeySaved' \in IF Transient THEN {absKeySaved} ELSE {absKeySaved, TRUE}
    /\ absLastProxyErr' = TRUE

AbsConnectFail ==
    /\ absPhase' \in IF absPhase = "READY" THEN {"IDLE", "READY"} ELSE {absPhase}
    /\ absLastProxyErr' \in BOOLEAN
    /\ UNCHANGED absKeySaved

AbsDropControl ==
    /\ absPhase = "READY"
    /\ absPhase' = "DEAD_CTRL"
    /\ UNCHANGED <<absKeySaved, absLastProxyErr>>

AbsRecreate ==
    /\ absPhase \in {"IDLE", "READY", "DEAD_CTRL"}
    /\ absPhase' = "IDLE"
    /\ absLastProxyErr' = FALSE
    /\ UNCHANGED absKeySaved

AbsNext ==
    \/ AbsListenOk
    \/ AbsListenFail
    \/ AbsAcceptOk
    \/ AbsAcceptFail
    \/ AbsConnectOk
    \/ AbsConnectFail
    \/ AbsDropControl
    \/ AbsRecreate

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
