---- MODULE TorController ----
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
  Mode,
  InitBackoff,
  MaxBackoff,
  FixOversizedCookie,
  FixPersistNewKey,
  FixBackoffReset,
  FixDisconnectOnError,
  Mut

VARIABLES
  connState,
  envReady,
  interrupt,
  backoff,
  failStreak,
  backoffStuck,
  zombieDetected,
  pendingCmds,
  offeredMethods,
  authMethod,
  hasPassword,
  onionArgSet,
  onlynetAllowsOnion,
  cookieState,
  authenticated,
  socksProxy,
  onionReachable,
  memKey,
  diskKey,
  service,
  localAddrs,
  powRetried,
  powErr512,
  hmacMismatchAccepted,
  lastEv

vars == <<connState, envReady, interrupt, backoff, failStreak, backoffStuck,
          zombieDetected, pendingCmds, offeredMethods, authMethod, hasPassword,
          onionArgSet, onlynetAllowsOnion, cookieState,
          authenticated, socksProxy, onionReachable,
          memKey, diskKey, service, localAddrs, powRetried,
          powErr512, hmacMismatchAccepted, lastEv>>

IsAuthNullMode == Mode = "ctrl_auth_null"
IsAuthPwMode == Mode = "ctrl_auth_pw"
IsAuthSafeMode == Mode = "ctrl_auth_safecookie"
IsOnionMode == Mode = "ctrl_onion_lifecycle"
IsSocksMode == Mode = "ctrl_socks"
IsReconnectMode == Mode = "ctrl_reconnect"
IsLinkAuth == Mode = "link_auth"
IsLinkSocks == Mode = "link_socks"
IsLinkOnion == Mode = "link_onion"
IsLinkReconnect == Mode = "link_reconnect"

IsLinkMode == IsLinkAuth \/ IsLinkSocks \/ IsLinkOnion \/ IsLinkReconnect
NeedsEnv == IsAuthSafeMode \/ IsAuthNullMode \/ IsAuthPwMode \/ IsLinkAuth \/ IsSocksMode \/ IsLinkSocks \/ IsOnionMode \/ IsLinkOnion

NewPrefix == "NEW:ED25519-V3"
KeyPrefix == "ED25519-V3:"
Key(p, n) == [p |-> p, n |-> n]
NoKey == Key("none", 0)
SentinelKey == Key(NewPrefix, 0)
ValidKey == Key(KeyPrefix, 64)
MalformedKey == Key(KeyPrefix, -1)
IsWellFormedKey(k) ==
  \/ (k.p = NewPrefix /\ k.n = 0)
  \/ (k.p = KeyPrefix /\ k.n = 64)
DiskKeys ==
  IF IsLinkOnion
  THEN {NoKey, SentinelKey, Key(NewPrefix, 1), ValidKey, MalformedKey,
        Key(KeyPrefix, 63), Key(KeyPrefix, 65), Key("ED25519-V2:", 64)}
  ELSE {NoKey, ValidKey, MalformedKey}
KeySet == DiskKeys \cup {NoKey, SentinelKey, ValidKey, MalformedKey}

TagEv(e) == IF IsLinkMode THEN e ELSE "none"

IncFail(n) == IF n < 2 THEN n + 1 ELSE 2

NextBackoff(b) ==
  LET grown == (b * 3) \div 2
  IN IF Mut = "no_backoff_cap" THEN grown
     ELSE IF grown > MaxBackoff THEN MaxBackoff ELSE grown

InitHasPassword ==
  IF IsAuthPwMode THEN TRUE
  ELSE FALSE

Init ==
  /\ connState = "disconnected"
  /\ envReady = ~NeedsEnv
  /\ interrupt = FALSE
  /\ backoff = InitBackoff
  /\ failStreak = 0
  /\ backoffStuck = FALSE
  /\ zombieDetected = FALSE
  /\ pendingCmds = <<>>
  /\ offeredMethods = {}
  /\ authMethod = "none"
  /\ hasPassword = InitHasPassword
  /\ onionArgSet = FALSE
  /\ onlynetAllowsOnion = TRUE
  /\ cookieState = "exact32"
  /\ authenticated = FALSE
  /\ socksProxy = "none"
  /\ onionReachable = FALSE
  /\ memKey = NoKey
  /\ diskKey = NoKey
  /\ service = "none"
  /\ localAddrs = {}
  /\ powRetried = FALSE
  /\ powErr512 = FALSE
  /\ hmacMismatchAccepted = FALSE
  /\ lastEv = "none"

ConfigureAuthEnv ==
  /\ (IsAuthSafeMode \/ IsAuthNullMode \/ IsAuthPwMode \/ IsLinkAuth)
  /\ ~envReady
  /\ ~interrupt
  /\ connState = "disconnected"
  /\ \E pw \in (IF IsAuthPwMode THEN {TRUE} ELSE IF IsLinkAuth THEN {FALSE, TRUE} ELSE {FALSE}) :
     \E ck \in (IF (IsAuthSafeMode \/ IsLinkAuth) /\ ~pw THEN {"missing", "short", "exact32", "oversized"} ELSE {"exact32"}) :
       /\ envReady' = TRUE
       /\ hasPassword' = pw
       /\ cookieState' = ck
       /\ onionArgSet' = IF IsLinkAuth THEN TRUE ELSE onionArgSet
       /\ UNCHANGED <<connState, interrupt, backoff, failStreak,
                      backoffStuck, zombieDetected, pendingCmds, offeredMethods,
                      authMethod, onlynetAllowsOnion,
                      authenticated, socksProxy,
                      onionReachable, memKey, diskKey, service,
                      localAddrs, powRetried, powErr512, hmacMismatchAccepted,
                      lastEv>>

ConfigureSocksEnv ==
  /\ (IsSocksMode \/ IsLinkSocks)
  /\ ~envReady
  /\ ~interrupt
  /\ connState = "disconnected"
  /\ \E onSet \in {FALSE, TRUE} :
     \E onlyOk \in {FALSE, TRUE} :
       /\ envReady' = TRUE
       /\ onionArgSet' = onSet
       /\ onlynetAllowsOnion' = onlyOk
       /\ UNCHANGED <<connState, interrupt, backoff, failStreak,
                      backoffStuck, zombieDetected, pendingCmds, offeredMethods,
                      authMethod, hasPassword, cookieState,
                      authenticated, socksProxy,
                      onionReachable, memKey, diskKey, service,
                      localAddrs, powRetried, powErr512, hmacMismatchAccepted,
                      lastEv>>

ConfigureOnionEnv ==
  /\ (IsOnionMode \/ IsLinkOnion)
  /\ ~envReady
  /\ ~interrupt
  /\ connState = "disconnected"
  /\ \E dk \in DiskKeys :
       /\ envReady' = TRUE
       /\ diskKey' = dk
       /\ memKey' = dk
       /\ onionArgSet' = TRUE
       /\ onionReachable' = TRUE
       /\ UNCHANGED <<connState, interrupt, backoff, failStreak,
                      backoffStuck, zombieDetected, pendingCmds, offeredMethods,
                      authMethod, hasPassword, onlynetAllowsOnion, cookieState,
                      authenticated, socksProxy,
                      service, localAddrs, powRetried, powErr512,
                      hmacMismatchAccepted, lastEv>>

ConnectSuccess ==
  /\ connState = "disconnected"
  /\ ~interrupt
  /\ envReady
  /\ LET nb == IF FixBackoffReset THEN backoff ELSE InitBackoff
     IN /\ connState' = "connected"
        /\ backoff' = nb
        /\ backoffStuck' = (backoffStuck \/ (failStreak >= 2 /\ nb = InitBackoff))
        /\ pendingCmds' = <<"PROTOCOLINFO">>
        /\ offeredMethods' = {}
        /\ authenticated' = FALSE
        /\ authMethod' = "none"
        /\ powErr512' = FALSE
        /\ lastEv' = "none"
        /\ UNCHANGED <<envReady, interrupt, failStreak, zombieDetected, hasPassword,
                       onionArgSet, onlynetAllowsOnion, cookieState,
                       socksProxy, onionReachable, memKey,
                       diskKey, service, localAddrs, powRetried,
                       hmacMismatchAccepted>>

ConnectFail ==
  /\ (IsReconnectMode \/ IsLinkReconnect)
  /\ connState = "disconnected"
  /\ ~interrupt
  /\ backoff <= MaxBackoff
  /\ backoff' = NextBackoff(backoff)
  /\ lastEv' = "none"
  /\ UNCHANGED <<connState, envReady, interrupt, failStreak, backoffStuck, zombieDetected,
                 pendingCmds, offeredMethods, authMethod, hasPassword, onionArgSet,
                 onlynetAllowsOnion, cookieState,
                 authenticated, socksProxy,
                 onionReachable, memKey, diskKey, service,
                 localAddrs, powRetried, powErr512, hmacMismatchAccepted>>

ProtoInfoMethods ==
  IF IsAuthNullMode THEN {{"NULL"}, {"NULL", "SAFECOOKIE"}}
  ELSE IF IsAuthPwMode THEN {{"HASHEDPASSWORD"}, {"NULL"}}
  ELSE IF IsAuthSafeMode THEN {{"SAFECOOKIE"}, {"SAFECOOKIE", "HASHEDPASSWORD"}}
  ELSE IF IsLinkAuth THEN {{"NULL", "SAFECOOKIE"}, {"SAFECOOKIE"}, {"HASHEDPASSWORD"}, {"COOKIE"}}
  ELSE {{"NULL"}}

HandleProtocolInfo ==
  /\ connState = "connected"
  /\ Len(pendingCmds) > 0
  /\ Head(pendingCmds) = "PROTOCOLINFO"
  /\ \E code \in (IF IsAuthNullMode \/ IsAuthSafeMode \/ IsLinkAuth THEN {250, 515} ELSE {250}) :
     \E methods \in (IF IsLinkAuth /\ hasPassword THEN {{"HASHEDPASSWORD"}, {"NULL"}} ELSE ProtoInfoMethods) :
       LET rest == Tail(pendingCmds)
       IN IF code # 250 THEN
            IF FixDisconnectOnError THEN
              /\ backoff <= MaxBackoff
              /\ connState' = "disconnected"
              /\ pendingCmds' = <<>>
              /\ offeredMethods' = {}
              /\ failStreak' = IncFail(failStreak)
              /\ backoff' = NextBackoff(backoff)
              /\ lastEv' = TagEv("pi_515")
              /\ UNCHANGED <<envReady, interrupt, backoffStuck, zombieDetected,
                             authMethod, hasPassword, onionArgSet, onlynetAllowsOnion,
                             cookieState, authenticated, socksProxy, onionReachable,
                             memKey, diskKey, service, localAddrs,
                             powRetried, powErr512, hmacMismatchAccepted>>
            ELSE
              /\ zombieDetected' = TRUE
              /\ pendingCmds' = rest
              /\ lastEv' = TagEv("pi_515")
              /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                             backoffStuck, offeredMethods, authMethod, hasPassword,
                             onionArgSet, onlynetAllowsOnion, cookieState,
                             authenticated, socksProxy, onionReachable, memKey, diskKey,
                             service, localAddrs, powRetried,
                             powErr512, hmacMismatchAccepted>>
          ELSE IF hasPassword THEN
            IF "HASHEDPASSWORD" \in methods THEN
              /\ offeredMethods' = methods
              /\ authMethod' = "HASHEDPASSWORD"
              /\ pendingCmds' = Append(rest, "AUTHENTICATE")
              /\ lastEv' = TagEv("pi_pw")
              /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                             backoffStuck, zombieDetected, hasPassword, onionArgSet,
                             onlynetAllowsOnion, cookieState,
                             authenticated, socksProxy,
                             onionReachable, memKey, diskKey, service,
                             localAddrs, powRetried, powErr512, hmacMismatchAccepted>>
            ELSE IF FixDisconnectOnError THEN
              /\ backoff <= MaxBackoff
              /\ connState' = "disconnected"
              /\ pendingCmds' = <<>>
              /\ offeredMethods' = {}
              /\ failStreak' = IncFail(failStreak)
              /\ backoff' = NextBackoff(backoff)
              /\ lastEv' = TagEv("pi_pw_unavail")
              /\ UNCHANGED <<envReady, interrupt, backoffStuck, zombieDetected,
                             authMethod, hasPassword, onionArgSet, onlynetAllowsOnion,
                             cookieState, authenticated, socksProxy, onionReachable,
                             memKey, diskKey, service, localAddrs,
                             powRetried, powErr512, hmacMismatchAccepted>>
            ELSE
              /\ offeredMethods' = methods
              /\ zombieDetected' = TRUE
              /\ pendingCmds' = rest
              /\ lastEv' = TagEv("pi_pw_unavail")
              /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                             backoffStuck, authMethod, hasPassword, onionArgSet,
                             onlynetAllowsOnion, cookieState,
                             authenticated, socksProxy,
                             onionReachable, memKey, diskKey, service,
                             localAddrs, powRetried, powErr512, hmacMismatchAccepted>>
          ELSE
            LET pickCookieFirst == Mut = "prefer_cookie_over_null" /\ "SAFECOOKIE" \in methods /\ "NULL" \in methods
                useNull == "NULL" \in methods /\ ~pickCookieFirst
                useSafe == ("SAFECOOKIE" \in methods) /\ (~useNull)
            IN IF useNull THEN
                 /\ offeredMethods' = methods
                 /\ authMethod' = "NULL"
                 /\ pendingCmds' = Append(rest, "AUTHENTICATE")
                 /\ lastEv' = TagEv("pi_null")
                 /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                                backoffStuck, zombieDetected, hasPassword, onionArgSet,
                                onlynetAllowsOnion, cookieState,
                                authenticated, socksProxy,
                                onionReachable, memKey, diskKey, service,
                                localAddrs, powRetried, powErr512, hmacMismatchAccepted>>
               ELSE IF useSafe THEN
                 LET cookieOk == cookieState = "exact32" \/ (cookieState = "oversized" /\ ~FixOversizedCookie)
                 IN IF cookieOk THEN
                      /\ offeredMethods' = methods
                      /\ authMethod' = "SAFECOOKIE"
                      /\ pendingCmds' = Append(rest, "AUTHCHALLENGE")
                      /\ lastEv' = TagEv("pi_safe")
                      /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                                     backoffStuck, zombieDetected, hasPassword, onionArgSet,
                                     onlynetAllowsOnion, cookieState, authenticated,
                                     socksProxy, onionReachable, memKey, diskKey,
                                     service, localAddrs, powRetried,
                                     powErr512, hmacMismatchAccepted>>
                    ELSE IF FixDisconnectOnError THEN
                      /\ backoff <= MaxBackoff
                      /\ connState' = "disconnected"
                      /\ pendingCmds' = <<>>
                      /\ offeredMethods' = {}
                      /\ failStreak' = IncFail(failStreak)
                      /\ backoff' = NextBackoff(backoff)
                      /\ lastEv' = TagEv("pi_safe_badcookie")
                      /\ UNCHANGED <<envReady, interrupt, backoffStuck, zombieDetected,
                                     authMethod, hasPassword, onionArgSet, onlynetAllowsOnion,
                                     cookieState, authenticated, socksProxy,
                                     onionReachable, memKey, diskKey,
                                     service, localAddrs, powRetried, powErr512,
                                     hmacMismatchAccepted>>
                    ELSE
                      /\ offeredMethods' = methods
                      /\ zombieDetected' = TRUE
                      /\ pendingCmds' = rest
                      /\ lastEv' = TagEv("pi_safe_badcookie")
                      /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                                     backoffStuck, authMethod, hasPassword, onionArgSet,
                                     onlynetAllowsOnion, cookieState,
                                     authenticated,
                                     socksProxy, onionReachable, memKey, diskKey,
                                     service, localAddrs, powRetried,
                                     powErr512, hmacMismatchAccepted>>
               ELSE IF FixDisconnectOnError THEN
                 /\ backoff <= MaxBackoff
                 /\ connState' = "disconnected"
                 /\ pendingCmds' = <<>>
                 /\ offeredMethods' = {}
                 /\ failStreak' = IncFail(failStreak)
                 /\ backoff' = NextBackoff(backoff)
                 /\ lastEv' = TagEv(IF "HASHEDPASSWORD" \in methods THEN "pi_pw_needed" ELSE "pi_no_method")
                 /\ UNCHANGED <<envReady, interrupt, backoffStuck, zombieDetected,
                                authMethod, hasPassword, onionArgSet, onlynetAllowsOnion,
                                cookieState, authenticated, socksProxy, onionReachable,
                                memKey, diskKey, service, localAddrs,
                                powRetried, powErr512, hmacMismatchAccepted>>
               ELSE
                 /\ offeredMethods' = methods
                 /\ zombieDetected' = TRUE
                 /\ pendingCmds' = rest
                 /\ lastEv' = TagEv(IF "HASHEDPASSWORD" \in methods THEN "pi_pw_needed" ELSE "pi_no_method")
                 /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                                backoffStuck, authMethod, hasPassword, onionArgSet,
                                onlynetAllowsOnion, cookieState,
                                authenticated, socksProxy,
                                onionReachable, memKey, diskKey, service,
                                localAddrs, powRetried, powErr512, hmacMismatchAccepted>>

HandleAuthChallenge ==
  /\ connState = "connected"
  /\ Len(pendingCmds) > 0
  /\ Head(pendingCmds) = "AUTHCHALLENGE"
  /\ \E outcome \in {"valid", "bad_hash", "bad_nonce_len", "err_code"} :
       LET rest == Tail(pendingCmds)
           accept ==
             \/ outcome = "valid"
             \/ (outcome = "bad_hash" /\ Mut = "skip_server_hash_check")
             \/ (outcome = "bad_nonce_len" /\ Mut = "skip_nonce_len_check")
       IN IF accept THEN
            /\ pendingCmds' = Append(rest, "AUTHENTICATE")
            /\ hmacMismatchAccepted' = (hmacMismatchAccepted \/ (outcome # "valid"))
            /\ lastEv' = TagEv("ac_" \o outcome)
            /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                           backoffStuck, zombieDetected, offeredMethods, authMethod,
                           hasPassword, onionArgSet, onlynetAllowsOnion, cookieState,
                           authenticated, socksProxy, onionReachable, memKey, diskKey,
                           service, localAddrs, powRetried, powErr512>>
          ELSE IF FixDisconnectOnError THEN
            /\ backoff <= MaxBackoff
            /\ connState' = "disconnected"
            /\ pendingCmds' = <<>>
            /\ offeredMethods' = {}
            /\ failStreak' = IncFail(failStreak)
            /\ backoff' = NextBackoff(backoff)
            /\ lastEv' = TagEv("ac_" \o outcome)
            /\ UNCHANGED <<envReady, interrupt, backoffStuck, zombieDetected,
                           authMethod, hasPassword, onionArgSet, onlynetAllowsOnion,
                           cookieState, authenticated, socksProxy, onionReachable,
                           memKey, diskKey, service, localAddrs,
                           powRetried, powErr512, hmacMismatchAccepted>>
          ELSE
            /\ zombieDetected' = TRUE
            /\ pendingCmds' = rest
            /\ lastEv' = TagEv("ac_" \o outcome)
            /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                           backoffStuck, offeredMethods, authMethod, hasPassword,
                           onionArgSet, onlynetAllowsOnion, cookieState,
                           authenticated, socksProxy, onionReachable, memKey, diskKey,
                           service, localAddrs, powRetried,
                           powErr512, hmacMismatchAccepted>>

HandleAuthReply ==
  /\ connState = "connected"
  /\ Len(pendingCmds) > 0
  /\ Head(pendingCmds) = "AUTHENTICATE"
  /\ \E ok \in (IF IsSocksMode \/ IsLinkSocks \/ IsOnionMode \/ IsLinkOnion THEN {TRUE} ELSE {TRUE, FALSE}) :
       LET rest == Tail(pendingCmds)
       IN IF ~ok THEN
            IF FixDisconnectOnError THEN
              /\ backoff <= MaxBackoff
              /\ connState' = "disconnected"
              /\ pendingCmds' = <<>>
              /\ offeredMethods' = {}
              /\ failStreak' = IncFail(failStreak)
              /\ backoff' = NextBackoff(backoff)
              /\ lastEv' = "none"
              /\ UNCHANGED <<envReady, interrupt, backoffStuck, zombieDetected,
                             authMethod, hasPassword, onionArgSet, onlynetAllowsOnion,
                             cookieState, authenticated, socksProxy, onionReachable,
                             memKey, diskKey, service, localAddrs,
                             powRetried, powErr512, hmacMismatchAccepted>>
            ELSE
              /\ zombieDetected' = TRUE
              /\ pendingCmds' = rest
              /\ lastEv' = "none"
              /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                             backoffStuck, offeredMethods, authMethod, hasPassword,
                             onionArgSet, onlynetAllowsOnion, cookieState,
                             authenticated, socksProxy, onionReachable, memKey, diskKey,
                             service, localAddrs, powRetried,
                             powErr512, hmacMismatchAccepted>>
          ELSE
            LET q1 == IF ~onionArgSet THEN Append(rest, "GETINFO_SOCKS") ELSE rest
                keyNext == IF memKey = NoKey THEN SentinelKey ELSE memKey
                keyValid == memKey = NoKey \/ IsWellFormedKey(memKey)
            IN IF ~keyValid /\ Mut # "use_malformed_key" THEN
                 /\ authenticated' = TRUE
                 /\ pendingCmds' = q1
                 /\ zombieDetected' = (zombieDetected \/ (q1 = <<>> /\ ~FixDisconnectOnError))
                 /\ backoff' = IF FixBackoffReset THEN InitBackoff ELSE backoff
                 /\ failStreak' = 0
                 /\ lastEv' = "none"
                 /\ UNCHANGED <<connState, envReady, interrupt, backoffStuck,
                                offeredMethods, authMethod, hasPassword, onionArgSet,
                                onlynetAllowsOnion, cookieState,
                                socksProxy,
                                onionReachable, memKey, diskKey,
                                service, localAddrs, powRetried, powErr512,
                                hmacMismatchAccepted>>
               ELSE
                 /\ authenticated' = TRUE
                 /\ memKey' = keyNext
                 /\ pendingCmds' = Append(q1, "ADD_ONION_POW")
                 /\ backoff' = IF FixBackoffReset THEN InitBackoff ELSE backoff
                 /\ failStreak' = 0
                 /\ lastEv' = "none"
                 /\ UNCHANGED <<connState, envReady, interrupt, backoffStuck, zombieDetected,
                                offeredMethods, authMethod, hasPassword, onionArgSet,
                                onlynetAllowsOnion, cookieState,
                                socksProxy,
                                onionReachable, diskKey, service,
                                localAddrs, powRetried, powErr512,
                                hmacMismatchAccepted>>

HandleGetSocks ==
  /\ ~IsLinkAuth
  /\ ~IsLinkOnion
  /\ ~IsLinkReconnect
  /\ connState = "connected"
  /\ Len(pendingCmds) > 0
  /\ Head(pendingCmds) = "GETINFO_SOCKS"
  /\ \E resp \in (IF IsSocksMode \/ IsLinkSocks THEN {"localhost", "custom", "quoted_lo", "empty", "unrec", "err"} ELSE {"localhost"}) :
       LET rest == Tail(pendingCmds)
           px == IF resp \in {"localhost", "quoted_lo"} THEN "localhost"
                 ELSE IF resp = "custom" THEN "custom"
                 ELSE IF Mut = "no_socks_fallback" THEN "none"
                 ELSE "fallback"
           reach == IF onlynetAllowsOnion \/ Mut = "always_add_reachable" THEN TRUE ELSE onionReachable
       IN /\ pendingCmds' = rest
          /\ socksProxy' = px
          /\ onionReachable' = reach
          /\ lastEv' = TagEv("socks_" \o resp)
          /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                         backoffStuck, zombieDetected, offeredMethods, authMethod,
                         hasPassword, onionArgSet, onlynetAllowsOnion, cookieState,
                         authenticated, memKey, diskKey, service,
                         localAddrs, powRetried, powErr512, hmacMismatchAccepted>>

OnionOutcomes ==
  IF IsOnionMode THEN {"ok_newkey", "ok_nokey", "ok_sentinelkey", "ok_badkey", "ok_badsid", "err_512", "err_510"}
  ELSE IF IsLinkOnion THEN {"ok_newkey", "ok_nokey", "ok_badkey", "ok_badsid", "err_512", "err_510"}
  ELSE {"ok_newkey"}

HandleAddOnion ==
  /\ ~IsLinkAuth
  /\ ~IsLinkReconnect
  /\ connState = "connected"
  /\ Len(pendingCmds) > 0
  /\ Head(pendingCmds) \in {"ADD_ONION_POW", "ADD_ONION_NOPOW"}
  /\ \E outcome \in OnionOutcomes :
       LET cmd == Head(pendingCmds)
           rest == Tail(pendingCmds)
           powOn == (cmd = "ADD_ONION_POW")
       IN IF outcome = "err_512" /\ powOn THEN
            IF Mut = "no_pow_retry" THEN
              /\ pendingCmds' = rest
              /\ powErr512' = TRUE
              /\ lastEv' = TagEv("ao_err_512")
              /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                             backoffStuck, zombieDetected, offeredMethods, authMethod,
                             hasPassword, onionArgSet, onlynetAllowsOnion, cookieState,
                             authenticated, socksProxy, onionReachable, memKey, diskKey,
                             service, localAddrs, powRetried, hmacMismatchAccepted>>
            ELSE
              /\ pendingCmds' = Append(rest, "ADD_ONION_NOPOW")
              /\ powRetried' = TRUE
              /\ powErr512' = TRUE
              /\ lastEv' = TagEv("ao_err_512")
              /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                             backoffStuck, zombieDetected, offeredMethods, authMethod,
                             hasPassword, onionArgSet, onlynetAllowsOnion, cookieState,
                             authenticated, socksProxy, onionReachable, memKey, diskKey,
                             service, localAddrs, hmacMismatchAccepted>>
          ELSE IF outcome \in {"err_512", "err_510", "ok_badsid"} THEN
            /\ pendingCmds' = rest
            /\ powErr512' = FALSE
            /\ lastEv' = TagEv("ao_" \o outcome)
            /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                           backoffStuck, zombieDetected, offeredMethods, authMethod,
                           hasPassword, onionArgSet, onlynetAllowsOnion, cookieState,
                           authenticated, socksProxy, onionReachable, memKey, diskKey,
                           service, localAddrs, powRetried, hmacMismatchAccepted>>
          ELSE IF outcome = "ok_badkey" /\ ~IsWellFormedKey(MalformedKey) /\ Mut # "use_malformed_key" THEN
            /\ pendingCmds' = rest
            /\ powErr512' = FALSE
            /\ lastEv' = TagEv("ao_ok_badkey")
            /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                           backoffStuck, zombieDetected, offeredMethods, authMethod,
                           hasPassword, onionArgSet, onlynetAllowsOnion, cookieState,
                           authenticated, socksProxy, onionReachable, memKey, diskKey,
                           service, localAddrs, powRetried, hmacMismatchAccepted>>
          ELSE
            LET newKey ==
                  IF outcome = "ok_newkey" THEN ValidKey
                  ELSE IF outcome = "ok_sentinelkey" THEN SentinelKey
                  ELSE IF outcome = "ok_badkey" THEN MalformedKey
                  ELSE memKey
                rejectSentinel == FixPersistNewKey /\ (newKey = SentinelKey)
            IN IF rejectSentinel THEN
                 /\ pendingCmds' = rest
                 /\ powErr512' = FALSE
                 /\ lastEv' = TagEv("ao_" \o outcome)
                 /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                                backoffStuck, zombieDetected, offeredMethods, authMethod,
                                hasPassword, onionArgSet, onlynetAllowsOnion, cookieState,
                                authenticated, socksProxy, onionReachable, memKey, diskKey,
                                service, localAddrs, powRetried, hmacMismatchAccepted>>
               ELSE
                 LET svc == IF powOn THEN "valid1" ELSE "valid2"
                 IN /\ pendingCmds' = rest
                    /\ memKey' = newKey
                    /\ diskKey' = newKey
                    /\ service' = svc
                    /\ localAddrs' =
                         IF ~onionReachable THEN localAddrs
                         ELSE IF Mut = "no_remove_local" THEN localAddrs \cup {svc}
                         ELSE {svc}
                    /\ powErr512' = FALSE
                    /\ lastEv' = TagEv("ao_" \o outcome)
                    /\ UNCHANGED <<connState, envReady, interrupt, backoff, failStreak,
                                   backoffStuck, zombieDetected, offeredMethods, authMethod,
                                   hasPassword, onionArgSet, onlynetAllowsOnion, cookieState,
                                   authenticated, socksProxy, onionReachable, powRetried,
                                   hmacMismatchAccepted>>

PeerDisconnect ==
  /\ ~IsLinkAuth
  /\ ~IsLinkSocks
  /\ connState = "connected"
  /\ backoff <= MaxBackoff
  /\ LET hadSvc == service # "none"
         failInc == IF authenticated THEN 0 ELSE failStreak
     IN /\ connState' = "disconnected"
        /\ pendingCmds' = <<>>
        /\ offeredMethods' = {}
        /\ localAddrs' = IF hadSvc /\ Mut # "no_remove_local" THEN localAddrs \ {service} ELSE localAddrs
        /\ service' = "none"
        /\ failStreak' = failInc
        /\ backoff' = IF ~interrupt THEN NextBackoff(backoff) ELSE backoff
        /\ powErr512' = FALSE
        /\ lastEv' = "none"
        /\ UNCHANGED <<envReady, interrupt, backoffStuck, zombieDetected, authMethod,
                       hasPassword, onionArgSet, onlynetAllowsOnion, cookieState,
                       authenticated, socksProxy, onionReachable, memKey, diskKey,
                       powRetried, hmacMismatchAccepted>>

InterruptShutdown ==
  /\ ~IsLinkAuth
  /\ ~IsLinkSocks
  /\ ~interrupt
  /\ interrupt' = TRUE
  /\ connState' = "disconnected"
  /\ pendingCmds' = <<>>
  /\ offeredMethods' = {}
  /\ localAddrs' = IF service # "none" /\ Mut # "no_remove_local" THEN localAddrs \ {service} ELSE localAddrs
  /\ service' = "none"
  /\ powErr512' = FALSE
  /\ lastEv' = "none"
  /\ UNCHANGED <<envReady, backoff, failStreak, backoffStuck, zombieDetected, authMethod,
                 hasPassword, onionArgSet, onlynetAllowsOnion, cookieState,
                 authenticated, socksProxy, onionReachable, memKey, diskKey,
                 powRetried, hmacMismatchAccepted>>

Next ==
  \/ ConfigureAuthEnv
  \/ ConfigureSocksEnv
  \/ ConfigureOnionEnv
  \/ ConnectSuccess
  \/ ConnectFail
  \/ HandleProtocolInfo
  \/ HandleAuthChallenge
  \/ HandleAuthReply
  \/ HandleGetSocks
  \/ HandleAddOnion
  \/ PeerDisconnect
  \/ InterruptShutdown

Spec == Init /\ [][Next]_vars

LiveSpec ==
  /\ Spec
  /\ WF_vars(HandleProtocolInfo)
  /\ WF_vars(HandleAuthChallenge)
  /\ WF_vars(HandleAuthReply)
  /\ WF_vars(HandleGetSocks)
  /\ WF_vars(HandleAddOnion)

TypeOK ==
  /\ connState \in {"disconnected", "connected"}
  /\ envReady \in BOOLEAN
  /\ interrupt \in BOOLEAN
  /\ backoff >= InitBackoff
  /\ failStreak \in 0..2
  /\ backoffStuck \in BOOLEAN
  /\ zombieDetected \in BOOLEAN
  /\ offeredMethods \subseteq {"NULL", "SAFECOOKIE", "HASHEDPASSWORD", "COOKIE"}
  /\ authMethod \in {"none", "HASHEDPASSWORD", "NULL", "SAFECOOKIE"}
  /\ hasPassword \in BOOLEAN
  /\ onionArgSet \in BOOLEAN
  /\ onlynetAllowsOnion \in BOOLEAN
  /\ cookieState \in {"missing", "short", "exact32", "oversized"}
  /\ authenticated \in BOOLEAN
  /\ socksProxy \in {"none", "localhost", "custom", "fallback"}
  /\ onionReachable \in BOOLEAN
  /\ memKey \in KeySet
  /\ diskKey \in KeySet
  /\ service \in {"none", "valid1", "valid2"}
  /\ localAddrs \subseteq {"valid1", "valid2"}
  /\ powRetried \in BOOLEAN
  /\ powErr512 \in BOOLEAN
  /\ hmacMismatchAccepted \in BOOLEAN

AuthPriorityInv ==
  /\ (hasPassword => authMethod \in {"none", "HASHEDPASSWORD"})
  /\ (~hasPassword /\ "NULL" \in offeredMethods => authMethod \in {"none", "NULL"})
  /\ (~hasPassword /\ "NULL" \notin offeredMethods /\ "SAFECOOKIE" \in offeredMethods =>
        authMethod \in {"none", "SAFECOOKIE"})

SafeCookieAuthInv == ~hmacMismatchAccepted

NoOversizedCookieInv == ~(authMethod = "SAFECOOKIE" /\ cookieState = "oversized")

NoPersistNewKeyInv == diskKey # SentinelKey

NoMalformedKeyInv ==
  ((\E i \in 1..Len(pendingCmds) : pendingCmds[i] \in {"ADD_ONION_POW", "ADD_ONION_NOPOW"}) \/ service # "none") =>
    IsWellFormedKey(memKey)

LocalServiceConsistentInv ==
  localAddrs = IF service = "none" \/ ~onionReachable THEN {} ELSE {service}

OnlynetRespectedInv ==
  ~onlynetAllowsOnion => (~onionReachable /\ localAddrs = {})

SocksProxyValidInv ==
  (connState = "connected" /\ authenticated /\ ~onionArgSet /\ ~(\E i \in 1..Len(pendingCmds) : pendingCmds[i] = "GETINFO_SOCKS")) =>
    (socksProxy # "none")

PowRetryInv ==
  (connState = "connected" /\ powErr512) =>
    (powRetried /\ (\E i \in 1..Len(pendingCmds) : pendingCmds[i] = "ADD_ONION_NOPOW"))

BackoffBoundedInv ==
  backoff >= InitBackoff /\ backoff <= MaxBackoff

BackoffGrowsOnAuthFailInv == ~backoffStuck

NoZombieOnErrorInv == ~zombieDetected

WNoSafeCookieAuthed == ~(authMethod = "SAFECOOKIE" /\ authenticated)

WNoPowRetried == ~(powRetried /\ service = "valid2")

WNoServicePersisted == ~(diskKey = ValidKey /\ service # "none")

WNoSocksConfigured == ~(socksProxy \in {"localhost", "custom", "fallback"} /\ onionReachable)

WNoBackoffCapped == ~(backoff = MaxBackoff)

ConnectedResolvesAuth ==
  (connState = "connected" /\ ~authenticated) ~> (authenticated \/ connState = "disconnected")

PendingCmdsEventuallyDrain ==
  (pendingCmds # <<>>) ~> (pendingCmds = <<>> \/ connState = "disconnected")

SocksEventuallyConfigured ==
  (connState = "connected" /\ authenticated /\ ~onionArgSet) ~> (socksProxy # "none" \/ connState = "disconnected")

====
