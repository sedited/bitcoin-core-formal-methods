---------------------------- MODULE V2Framing ----------------------------
EXTENDS Integers

CONSTANTS MaxMsgs,
          AllowDecoy,
          AllowFaults,
          ChunkBytes,
          RekeyStep,
          Mut

VARIABLES phase,
          sendSlot,
          w1,
          w2,
          recvSlot,
          sent,
          authSent,
          deliv,
          decoys,
          rekeyed,
          err,
          lastRes

vars == <<phase, sendSlot, w1, w2, recvSlot, sent, authSent, deliv, decoys, rekeyed, err, lastRes>>

MsgKinds == {"short", "long", "bad"}

IsAuth(m) == m \in {"short", "long"} \/ (Mut = "bad_deliver" /\ m = "bad")

InFlight == (IF IsAuth(sendSlot) THEN 1 ELSE 0)
          + (IF IsAuth(w1) THEN 1 ELSE 0)
          + (IF IsAuth(w2) THEN 1 ELSE 0)
          + (IF IsAuth(recvSlot) THEN 1 ELSE 0)

Init ==
    /\ phase = "pre_hs"
    /\ sendSlot = "none"
    /\ w1 = "none"
    /\ w2 = "none"
    /\ recvSlot = "none"
    /\ sent = 0
    /\ authSent = 0
    /\ deliv = 0
    /\ decoys = 0
    /\ rekeyed = FALSE
    /\ err = FALSE
    /\ lastRes = "init"

TrySendNotReady ==
    /\ ~err
    /\ phase = "pre_hs"
    /\ phase' = "hs_ready"
    /\ lastRes' = "rej_not_ready"
    /\ UNCHANGED <<sendSlot, w1, w2, recvSlot, sent, authSent, deliv, decoys, rekeyed, err>>

TrySendHsBusy ==
    /\ ~err
    /\ phase = "hs_ready"
    /\ phase' = "v2_app"
    /\ lastRes' = "rej_busy"
    /\ UNCHANGED <<sendSlot, w1, w2, recvSlot, sent, authSent, deliv, decoys, rekeyed, err>>

EnterV1Fallback ==
    /\ ~err
    /\ phase = "pre_hs"
    /\ phase' = "v1_fb"
    /\ lastRes' = "v1_ok"
    /\ UNCHANGED <<sendSlot, w1, w2, recvSlot, sent, authSent, deliv, decoys, rekeyed, err>>

QueueShort ==
    /\ ~err
    /\ phase = "v2_app"
    /\ sendSlot = "none"
    /\ sent < MaxMsgs
    /\ sendSlot' = "short"
    /\ sent' = sent + 1
    /\ authSent' = authSent + 1
    /\ lastRes' = "ok"
    /\ UNCHANGED <<phase, w1, w2, recvSlot, deliv, decoys, rekeyed, err>>

QueueLong ==
    /\ ~err
    /\ phase = "v2_app"
    /\ sendSlot = "none"
    /\ sent < MaxMsgs
    /\ sendSlot' = "long"
    /\ sent' = sent + 1
    /\ authSent' = authSent + 1
    /\ lastRes' = "ok"
    /\ UNCHANGED <<phase, w1, w2, recvSlot, deliv, decoys, rekeyed, err>>

QueueBad ==
    /\ ~err
    /\ phase = "v2_app"
    /\ sendSlot = "none"
    /\ sent < MaxMsgs
    /\ sendSlot' = "bad"
    /\ sent' = sent + 1
    /\ authSent' = IF Mut = "bad_deliver" THEN authSent + 1 ELSE authSent
    /\ lastRes' = "ok"
    /\ UNCHANGED <<phase, w1, w2, recvSlot, deliv, decoys, rekeyed, err>>

TrySendAppBusy ==
    /\ ~err
    /\ phase = "v2_app"
    /\ sendSlot # "none"
    /\ lastRes # "rej_busy"
    /\ lastRes' = "rej_busy"
    /\ UNCHANGED <<phase, sendSlot, w1, w2, recvSlot, sent, authSent, deliv, decoys, rekeyed, err>>

FlushSend ==
    /\ ~err
    /\ phase = "v2_app"
    /\ sendSlot # "none"
    /\ w2 = "none"
    /\ IF w1 = "none"
       THEN w1' = sendSlot /\ w2' = "none"
       ELSE w1' = w1 /\ w2' = sendSlot
    /\ sendSlot' = "none"
    /\ lastRes' = "ok"
    /\ UNCHANGED <<phase, recvSlot, sent, authSent, deliv, decoys, rekeyed, err>>

RecvFromWire ==
    /\ ~err
    /\ phase = "v2_app"
    /\ recvSlot = "none"
    /\ w1 # "none"
    /\ recvSlot' = w1
    /\ w1' = w2
    /\ w2' = "none"
    /\ lastRes' = "ok"
    /\ UNCHANGED <<phase, sendSlot, sent, authSent, deliv, decoys, rekeyed, err>>

DeliverMsg ==
    /\ ~err
    /\ phase = "v2_app"
    /\ recvSlot # "none"
    /\ lastRes' = IF IsAuth(recvSlot) THEN "delivered" ELSE "rejected_msg"
    /\ deliv' = IF IsAuth(recvSlot) THEN deliv + 1 ELSE deliv
    /\ recvSlot' = "none"
    /\ UNCHANGED <<phase, sendSlot, w1, w2, sent, authSent, decoys, rekeyed, err>>

InjectDecoy ==
    /\ AllowDecoy
    /\ ~err
    /\ phase = "v2_app"
    /\ recvSlot = "none"
    /\ w1 = "none"
    /\ decoys = 0
    /\ decoys' = 1
    /\ lastRes' = "decoy_ok"
    /\ UNCHANGED <<phase, sendSlot, w1, w2, recvSlot, sent, authSent, deliv, rekeyed, err>>

CrossRekey ==
    /\ RekeyStep
    /\ ~err
    /\ phase = "v2_app"
    /\ recvSlot = "none"
    /\ w1 = "none"
    /\ ~rekeyed
    /\ rekeyed' = TRUE
    /\ lastRes' = "rekey_ok"
    /\ UNCHANGED <<phase, sendSlot, w1, w2, recvSlot, sent, authSent, deliv, decoys, err>>

TamperLen ==
    /\ AllowFaults
    /\ ~err
    /\ phase = "v2_app"
    /\ recvSlot = "none"
    /\ w1 = "none"
    /\ err' = TRUE
    /\ lastRes' = "err_term"
    /\ UNCHANGED <<phase, sendSlot, w1, w2, recvSlot, sent, authSent, deliv, decoys, rekeyed>>

TamperMac ==
    /\ AllowFaults
    /\ ~err
    /\ phase = "v2_app"
    /\ recvSlot = "none"
    /\ w1 = "none"
    /\ IF Mut = "tamper_recov"
       THEN err' = FALSE /\ lastRes' = "ok"
       ELSE err' = TRUE /\ lastRes' = "err_term"
    /\ UNCHANGED <<phase, sendSlot, w1, w2, recvSlot, sent, authSent, deliv, decoys, rekeyed>>

OversizedGarbage ==
    /\ AllowFaults
    /\ ~err
    /\ phase = "pre_hs"
    /\ err' = TRUE
    /\ lastRes' = "err_term"
    /\ UNCHANGED <<phase, sendSlot, w1, w2, recvSlot, sent, authSent, deliv, decoys, rekeyed>>

Next ==
    \/ TrySendNotReady
    \/ TrySendHsBusy
    \/ EnterV1Fallback
    \/ QueueShort
    \/ QueueLong
    \/ QueueBad
    \/ TrySendAppBusy
    \/ FlushSend
    \/ RecvFromWire
    \/ DeliverMsg
    \/ InjectDecoy
    \/ CrossRekey
    \/ TamperLen
    \/ TamperMac
    \/ OversizedGarbage

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ phase \in {"pre_hs", "hs_ready", "v2_app", "v1_fb"}
    /\ sendSlot \in {"none"} \cup MsgKinds
    /\ w1 \in {"none"} \cup MsgKinds
    /\ w2 \in {"none"} \cup MsgKinds
    /\ recvSlot \in {"none"} \cup MsgKinds
    /\ sent \in 0..MaxMsgs
    /\ authSent \in 0..MaxMsgs
    /\ deliv \in 0..MaxMsgs
    /\ decoys \in 0..1
    /\ rekeyed \in BOOLEAN
    /\ err \in BOOLEAN
    /\ lastRes \in {"init", "ok", "rej_not_ready", "rej_busy", "delivered", "rejected_msg", "v1_ok", "decoy_ok", "rekey_ok", "err_term"}

WirePacked == w1 = "none" => w2 = "none"

NoAppDataBeforeReady ==
    phase # "v2_app" => (sendSlot = "none" /\ w1 = "none" /\ w2 = "none" /\ recvSlot = "none")

Conservation ==
    sent >= (IF sendSlot = "none" THEN 0 ELSE 1)
          + (IF w1 = "none" THEN 0 ELSE 1)
          + (IF w2 = "none" THEN 0 ELSE 1)
          + (IF recvSlot = "none" THEN 0 ELSE 1)

ResConsistent ==
    /\ (lastRes = "rej_not_ready" => phase = "hs_ready")
    /\ (lastRes = "v1_ok" => phase = "v1_fb")
    /\ (lastRes \in {"delivered", "rejected_msg"} => phase = "v2_app" /\ recvSlot = "none")
    /\ (lastRes = "decoy_ok" => phase = "v2_app" /\ decoys = 1)
    /\ (lastRes = "rekey_ok" => phase = "v2_app" /\ rekeyed)
    /\ (lastRes = "err_term" => err)

ExactAuthenticDelivery ==
    ~err => authSent = deliv + InFlight

ErrorIsTerminal ==
    err => (recvSlot = "none" /\ lastRes = "err_term")

NoFalseAccept ==
    lastRes = "delivered" => (~err /\ deliv > 0)

SendBufferBounded ==
    /\ (w1 = "none" => w2 = "none")
    /\ (lastRes = "rej_busy" => phase = "v2_app")
    /\ (ChunkBytes >= 0)
=============================================================================
