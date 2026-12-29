---- MODULE I2PSession ----
EXTENDS Naturals, Integers

CONSTANTS Transient, MaxSessions, MaxRecreates, Mut

VARIABLES
    ctrlSock,
    ctrlAlive,
    hasSess,
    sessGen,
    keyGen,
    keyId,
    diskKeyId,
    reusedDiskKey,
    hasAddr,
    listening,
    interrupted,
    lastProxyErr,
    lastEvent,
    recreates

vars == <<ctrlSock, ctrlAlive, hasSess, sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr,
          listening, interrupted, lastProxyErr, lastEvent, recreates>>

hasKey == keyId > 0
keyOnDisk == diskKeyId > 0

Events == {
    "none",
    "listen_create_fail",
    "listen_invalid_id",
    "listen_stream_err",
    "accept_ok",
    "accept_i2p_err",
    "connect_ok",
    "connect_no_proxy_err",
    "connect_proxy_err",
    "connect_invalid_id"
}

NeedsCreate == IF Mut = "reuse_dead_ctrl" THEN ~ctrlSock ELSE ~(ctrlSock /\ ctrlAlive)

CanCreate == (~NeedsCreate) \/ (sessGen < MaxSessions)

Init ==
    /\ ctrlSock = FALSE
    /\ ctrlAlive = FALSE
    /\ hasSess = FALSE
    /\ sessGen = 0
    /\ keyGen = 0
    /\ keyId = 0
    /\ diskKeyId = 0
    /\ reusedDiskKey = FALSE
    /\ hasAddr = FALSE
    /\ listening = FALSE
    /\ interrupted = FALSE
    /\ lastProxyErr = FALSE
    /\ lastEvent = "none"
    /\ recreates = 0

TypeOK ==
    /\ ctrlSock \in BOOLEAN
    /\ ctrlAlive \in BOOLEAN
    /\ hasSess \in BOOLEAN
    /\ sessGen \in 0..MaxSessions
    /\ keyGen \in 0..MaxSessions
    /\ keyId \in 0..MaxSessions
    /\ diskKeyId \in 0..MaxSessions
    /\ reusedDiskKey \in BOOLEAN
    /\ hasAddr \in BOOLEAN
    /\ listening \in BOOLEAN
    /\ interrupted \in BOOLEAN
    /\ lastProxyErr \in BOOLEAN
    /\ lastEvent \in Events
    /\ recreates \in 0..MaxRecreates

ListenOk ==
    /\ ~interrupted
    /\ ~listening
    /\ CanCreate
    /\ IF NeedsCreate THEN
           /\ ctrlSock' = TRUE
           /\ ctrlAlive' = TRUE
           /\ hasSess' = TRUE
           /\ sessGen' = sessGen + 1
           /\ IF Transient THEN
                  /\ keyGen' = keyGen + 1
                  /\ keyId' = keyGen + 1
                  /\ diskKeyId' = IF Mut = "transient_writes_disk" THEN keyGen + 1 ELSE diskKeyId
                  /\ reusedDiskKey' = FALSE
              ELSE IF diskKeyId > 0 THEN
                  /\ keyGen' = keyGen
                  /\ keyId' = diskKeyId
                  /\ diskKeyId' = diskKeyId
                  /\ reusedDiskKey' = (keyId = 0 \/ reusedDiskKey)
              ELSE
                  /\ keyGen' = keyGen + 1
                  /\ keyId' = keyGen + 1
                  /\ diskKeyId' = keyGen + 1
                  /\ reusedDiskKey' = FALSE
           /\ hasAddr' = TRUE
       ELSE
           UNCHANGED <<ctrlSock, ctrlAlive, hasSess, sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr>>
    /\ listening' = TRUE
    /\ lastProxyErr' = FALSE
    /\ lastEvent' = "none"
    /\ UNCHANGED <<interrupted, recreates>>

ListenCreateFail ==
    /\ ~interrupted
    /\ ~listening
    /\ NeedsCreate
    /\ ctrlSock' = FALSE
    /\ ctrlAlive' = FALSE
    /\ hasSess' = FALSE
    /\ IF Transient \/ Mut = "create_fail_no_save_key" THEN
           UNCHANGED <<keyGen, keyId, diskKeyId, reusedDiskKey>>
       ELSE IF diskKeyId > 0 THEN
           /\ keyGen' = keyGen
           /\ keyId' = diskKeyId
           /\ diskKeyId' = diskKeyId
           /\ reusedDiskKey' = (keyId = 0 \/ reusedDiskKey)
       ELSE
           /\ keyGen' = keyGen + 1
           /\ keyId' = keyGen + 1
           /\ diskKeyId' = keyGen + 1
           /\ reusedDiskKey' = FALSE
    /\ lastProxyErr' = FALSE
    /\ lastEvent' = "listen_create_fail"
    /\ UNCHANGED <<sessGen, hasAddr, listening, interrupted, recreates>>

ListenHelloFail ==
    /\ ~interrupted
    /\ ~listening
    /\ IF NeedsCreate THEN
           /\ ctrlSock' = FALSE
           /\ ctrlAlive' = FALSE
           /\ hasSess' = FALSE
       ELSE
           UNCHANGED <<ctrlSock, ctrlAlive, hasSess>>
    /\ lastProxyErr' = FALSE
    /\ lastEvent' = "none"
    /\ UNCHANGED <<sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr, listening, interrupted, recreates>>

ListenInvalidId ==
    /\ ~interrupted
    /\ ~listening
    /\ ctrlSock
    /\ ctrlAlive
    /\ IF Mut = "accept_invalid_id_keep" THEN
           UNCHANGED <<ctrlSock, ctrlAlive, hasSess>>
       ELSE
           /\ ctrlSock' = FALSE
           /\ ctrlAlive' = FALSE
           /\ hasSess' = FALSE
    /\ lastProxyErr' = FALSE
    /\ lastEvent' = "listen_invalid_id"
    /\ UNCHANGED <<sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr, listening, interrupted, recreates>>

ListenStreamErr ==
    /\ ~interrupted
    /\ ~listening
    /\ ctrlSock
    /\ ctrlAlive
    /\ IF Mut = "stream_err_disconnect" THEN
           /\ ctrlSock' = FALSE
           /\ ctrlAlive' = FALSE
           /\ hasSess' = FALSE
       ELSE
           UNCHANGED <<ctrlSock, ctrlAlive, hasSess>>
    /\ lastProxyErr' = FALSE
    /\ lastEvent' = "listen_stream_err"
    /\ UNCHANGED <<sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr, listening, interrupted, recreates>>

AcceptOk ==
    /\ ~interrupted
    /\ listening
    /\ listening' = FALSE
    /\ lastProxyErr' = FALSE
    /\ lastEvent' = "accept_ok"
    /\ UNCHANGED <<ctrlSock, ctrlAlive, hasSess, sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr, interrupted, recreates>>

AcceptI2PError ==
    /\ ~interrupted
    /\ listening
    /\ IF Mut = "accept_i2p_err_keep" THEN
           UNCHANGED <<ctrlSock, ctrlAlive, hasSess>>
       ELSE
           /\ ctrlSock' = FALSE
           /\ ctrlAlive' = FALSE
           /\ hasSess' = FALSE
    /\ listening' = FALSE
    /\ lastProxyErr' = FALSE
    /\ lastEvent' = "accept_i2p_err"
    /\ UNCHANGED <<sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr, interrupted, recreates>>

AcceptBadDest ==
    /\ ~interrupted
    /\ listening
    /\ IF ctrlSock /\ ~ctrlAlive THEN
           /\ ctrlSock' = FALSE
           /\ ctrlAlive' = FALSE
           /\ hasSess' = FALSE
       ELSE
           UNCHANGED <<ctrlSock, ctrlAlive, hasSess>>
    /\ listening' = FALSE
    /\ lastProxyErr' = FALSE
    /\ lastEvent' = "none"
    /\ UNCHANGED <<sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr, interrupted, recreates>>

AcceptInterrupted ==
    /\ interrupted
    /\ listening
    /\ Mut # "accept_ignores_interrupt"
    /\ IF ctrlSock /\ ~ctrlAlive THEN
           /\ ctrlSock' = FALSE
           /\ ctrlAlive' = FALSE
           /\ hasSess' = FALSE
       ELSE
           UNCHANGED <<ctrlSock, ctrlAlive, hasSess>>
    /\ listening' = FALSE
    /\ lastProxyErr' = FALSE
    /\ lastEvent' = "none"
    /\ UNCHANGED <<sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr, interrupted, recreates>>

ConnectBadPort ==
    /\ IF Mut = "bad_port_creates_session" /\ NeedsCreate /\ CanCreate THEN
           /\ ctrlSock' = TRUE
           /\ ctrlAlive' = TRUE
           /\ hasSess' = TRUE
           /\ sessGen' = sessGen + 1
           /\ UNCHANGED <<keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr>>
       ELSE
           UNCHANGED <<ctrlSock, ctrlAlive, hasSess, sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr>>
    /\ lastProxyErr' = IF Mut = "bad_port_proxy_err" THEN TRUE ELSE FALSE
    /\ lastEvent' = "connect_no_proxy_err"
    /\ UNCHANGED <<listening, interrupted, recreates>>

ConnectOk ==
    /\ ~interrupted
    /\ CanCreate
    /\ IF NeedsCreate THEN
           /\ ctrlSock' = TRUE
           /\ ctrlAlive' = TRUE
           /\ hasSess' = TRUE
           /\ sessGen' = sessGen + 1
           /\ IF Transient THEN
                  /\ keyGen' = keyGen + 1
                  /\ keyId' = keyGen + 1
                  /\ diskKeyId' = IF Mut = "transient_writes_disk" THEN keyGen + 1 ELSE diskKeyId
                  /\ reusedDiskKey' = FALSE
              ELSE IF diskKeyId > 0 THEN
                  /\ keyGen' = keyGen
                  /\ keyId' = diskKeyId
                  /\ diskKeyId' = diskKeyId
                  /\ reusedDiskKey' = (keyId = 0 \/ reusedDiskKey)
              ELSE
                  /\ keyGen' = keyGen + 1
                  /\ keyId' = keyGen + 1
                  /\ diskKeyId' = keyGen + 1
                  /\ reusedDiskKey' = FALSE
           /\ hasAddr' = TRUE
       ELSE
           UNCHANGED <<ctrlSock, ctrlAlive, hasSess, sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr>>
    /\ lastProxyErr' = TRUE
    /\ lastEvent' = "connect_ok"
    /\ UNCHANGED <<listening, interrupted, recreates>>

ConnectLookupFail ==
    /\ ~interrupted
    /\ ctrlSock
    /\ ctrlAlive
    /\ lastProxyErr' = IF Mut = "lookup_fail_no_proxy_err" THEN FALSE ELSE TRUE
    /\ lastEvent' = "connect_proxy_err"
    /\ UNCHANGED <<ctrlSock, ctrlAlive, hasSess, sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr, listening, interrupted, recreates>>

ConnectCantReach ==
    /\ ~interrupted
    /\ ctrlSock
    /\ ctrlAlive
    /\ lastProxyErr' = IF Mut = "cant_reach_proxy_err" THEN TRUE ELSE FALSE
    /\ lastEvent' = "connect_no_proxy_err"
    /\ UNCHANGED <<ctrlSock, ctrlAlive, hasSess, sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr, listening, interrupted, recreates>>

ConnectInvalidId ==
    /\ ~interrupted
    /\ ctrlSock
    /\ ctrlAlive
    /\ IF Mut = "connect_invalid_id_keep" THEN
           UNCHANGED <<ctrlSock, ctrlAlive, hasSess>>
       ELSE
           /\ ctrlSock' = FALSE
           /\ ctrlAlive' = FALSE
           /\ hasSess' = FALSE
    /\ lastProxyErr' = TRUE
    /\ lastEvent' = "connect_invalid_id"
    /\ UNCHANGED <<sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr, listening, interrupted, recreates>>

ConnectI2PError ==
    /\ ~interrupted
    /\ ctrlSock
    /\ ctrlAlive
    /\ lastProxyErr' = TRUE
    /\ lastEvent' = "connect_proxy_err"
    /\ UNCHANGED <<ctrlSock, ctrlAlive, hasSess, sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr, listening, interrupted, recreates>>

DropControl ==
    /\ ctrlSock
    /\ ctrlAlive
    /\ ctrlAlive' = FALSE
    /\ lastEvent' = "none"
    /\ UNCHANGED <<ctrlSock, hasSess, sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr, listening, interrupted, lastProxyErr, recreates>>

SetInterrupt ==
    /\ ~interrupted
    /\ interrupted' = TRUE
    /\ lastEvent' = "none"
    /\ UNCHANGED <<ctrlSock, ctrlAlive, hasSess, sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr, listening, lastProxyErr, recreates>>

ClearInterrupt ==
    /\ interrupted
    /\ interrupted' = FALSE
    /\ lastEvent' = "none"
    /\ UNCHANGED <<ctrlSock, ctrlAlive, hasSess, sessGen, keyGen, keyId, diskKeyId, reusedDiskKey, hasAddr, listening, lastProxyErr, recreates>>

DestroyRecreate ==
    /\ recreates < MaxRecreates
    /\ ~listening
    /\ ctrlSock' = FALSE
    /\ ctrlAlive' = FALSE
    /\ hasSess' = FALSE
    /\ keyId' = 0
    /\ reusedDiskKey' = FALSE
    /\ hasAddr' = FALSE
    /\ recreates' = recreates + 1
    /\ lastProxyErr' = FALSE
    /\ lastEvent' = "none"
    /\ UNCHANGED <<sessGen, keyGen, diskKeyId, listening, interrupted>>

Next ==
    \/ ListenOk
    \/ ListenCreateFail
    \/ ListenHelloFail
    \/ ListenInvalidId
    \/ ListenStreamErr
    \/ AcceptOk
    \/ AcceptI2PError
    \/ AcceptBadDest
    \/ AcceptInterrupted
    \/ ConnectBadPort
    \/ ConnectOk
    \/ ConnectLookupFail
    \/ ConnectCantReach
    \/ ConnectInvalidId
    \/ ConnectI2PError
    \/ DropControl
    \/ SetInterrupt
    \/ ClearInterrupt
    \/ DestroyRecreate

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(AcceptInterrupted)

TransientNeverWritesDisk ==
    Transient => ~keyOnDisk

ControlAliveImpliesSock ==
    ctrlAlive => ctrlSock

SessionMatchesControlSock ==
    hasSess <=> ctrlSock

SessionImpliesKeyAndAddr ==
    hasSess => (hasKey /\ hasAddr /\ sessGen >= 1)

PersistentKeySurvives ==
    /\ (~Transient /\ hasAddr) => (keyOnDisk /\ keyId = diskKeyId /\ keyGen = 1)
    /\ (~Transient /\ hasKey) => (keyId = diskKeyId /\ keyGen = 1)

PersistentCreateFailSavesKey ==
    (~Transient /\ lastEvent = "listen_create_fail") => (hasKey /\ keyOnDisk)

InvalidIdTearsDown ==
    (lastEvent \in {"listen_invalid_id", "connect_invalid_id"}) => (~ctrlSock /\ ~hasSess)

AcceptI2PErrTearsDown ==
    (lastEvent = "accept_i2p_err") => (~ctrlSock /\ ~hasSess)

StreamErrPreservesSession ==
    (lastEvent = "listen_stream_err") => (ctrlSock /\ ctrlAlive /\ hasSess)

ProxyErrorSemantics ==
    /\ (lastEvent = "connect_ok" => lastProxyErr)
    /\ (lastEvent = "connect_no_proxy_err" => ~lastProxyErr)
    /\ (lastEvent \in {"connect_proxy_err", "connect_invalid_id"} => lastProxyErr)

WNoPersistentReuse ==
    ~(reusedDiskKey /\ hasSess /\ sessGen >= 2 /\ keyId = diskKeyId /\ keyId > 0 /\ keyGen = 1)

WNoControlDropRecovery ==
    ~(lastEvent = "connect_ok" /\ sessGen >= 2)

WNoAcceptOk ==
    ~(lastEvent = "accept_ok")

InterruptedListeningExits ==
    (listening /\ interrupted) ~> (~listening \/ ~interrupted)

DeadControlRecovers ==
    WF_vars(ConnectOk) =>
        ((ctrlSock /\ ~ctrlAlive /\ sessGen < MaxSessions /\ ~interrupted) ~>
            ((ctrlSock /\ ctrlAlive) \/ interrupted \/ sessGen = MaxSessions))

====
