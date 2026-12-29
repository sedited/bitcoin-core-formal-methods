---- MODULE NetProxy ----
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS
    OnlynetModes,
    ProxyModes,
    OnionModes,
    ListenOnionModes,
    I2PModes,
    CjdnsModes,
    DnsModes,
    DnsseedModes,
    SubnetShapes,
    Mut

VARIABLES
    phase,
    onlynet,
    opts,
    reachable,
    netProxy,
    nameProxy,
    dnsOpt,
    dnsseedOpt,
    configValid,
    directSock,
    proxySock,
    osDns,
    lastTargetNet,
    onlynetOk,
    proxyOk,
    dnsOk,
    dial,
    seedAddrs,
    subnetIn,
    subnetValid

vars == <<
    phase, onlynet, opts, reachable, netProxy, nameProxy, dnsOpt, dnsseedOpt,
    configValid, directSock, proxySock, osDns, lastTargetNet,
    onlynetOk, proxyOk, dnsOk, dial, seedAddrs, subnetIn, subnetValid
>>

Nets == {"ipv4", "ipv6", "onion", "i2p", "cjdns"}
AllNetNames == Nets \union {"unroutable", "name", "none"}
AllShapes == {"bracketed", "bare", "open_only", "close_only"}
OptRec == [proxy : {"none", "all", "ipv4", "ipv6", "onion", "cjdns", "i2p"}, onion : {"default", "custom", "disabled"}, listenonion : BOOLEAN, i2p : BOOLEAN, cjdns : BOOLEAN, dns : BOOLEAN, dnsseed : {"auto", "off", "on"}]

Init ==
    /\ phase = 0
    /\ onlynet = {}
    /\ opts = [proxy |-> "none", onion |-> "default", listenonion |-> FALSE, i2p |-> FALSE, cjdns |-> FALSE, dns |-> TRUE, dnsseed |-> "auto"]
    /\ reachable = Nets
    /\ netProxy = [n \in Nets |-> FALSE]
    /\ nameProxy = FALSE
    /\ dnsOpt = TRUE
    /\ dnsseedOpt = FALSE
    /\ configValid = TRUE
    /\ directSock = FALSE
    /\ proxySock = FALSE
    /\ osDns = FALSE
    /\ lastTargetNet = "none"
    /\ onlynetOk = TRUE
    /\ proxyOk = TRUE
    /\ dnsOk = TRUE
    /\ dial = <<"none", FALSE, FALSE>>
    /\ seedAddrs = FALSE
    /\ subnetIn = "none"
    /\ subnetValid = FALSE

Configure(onets, pmode, onionOpt, lonion, i2p, cjdns, dns, dseed) ==
    /\ phase = 0
    /\ LET baseReach == IF onets = {} THEN Nets ELSE onets
           hasClearnet == ("ipv4" \in baseReach) \/ ("ipv6" \in baseReach)
           effDseed == IF onets # {} /\ ~hasClearnet /\ dseed = "auto" THEN FALSE
                       ELSE IF dseed = "off" THEN FALSE
                       ELSE TRUE
           dseedConflict == (dseed = "on") /\ ~hasClearnet
           cjdnsConflict == (onets # {}) /\ ("cjdns" \in baseReach) /\ ~cjdns
           i2pConflict == (onets # {}) /\ ("i2p" \in baseReach) /\ ~i2p
           badProxyNet == (pmode = "i2p")
           allProxy == (pmode = "all") \/ (Mut = "per_net_proxy_sets_all" /\ pmode \in {"ipv4", "ipv6", "onion", "cjdns"})
           ipv4P == allProxy \/ pmode = "ipv4"
           ipv6P == allProxy \/ pmode = "ipv6"
           cjdnsP == allProxy \/ pmode = "cjdns"
           onionFromP == allProxy \/ pmode = "onion"
           nameP == allProxy \/ pmode \in {"ipv4", "ipv6"}
           onionProxy == IF onionOpt = "disabled" THEN FALSE
                         ELSE IF onionOpt = "custom" THEN TRUE
                         ELSE onionFromP
           effListenOnion == IF Mut = "ignore_listenonion" THEN FALSE ELSE lonion
           onionConflict == (onets # {}) /\ ("onion" \in baseReach) /\ (onionOpt = "disabled" \/ (~onionProxy /\ ~effListenOnion))
           valid == ~(dseedConflict \/ cjdnsConflict \/ i2pConflict \/ onionConflict \/ badProxyNet)
           reach1 == IF ~cjdns THEN baseReach \ {"cjdns"} ELSE baseReach
           reach2 == IF ~onionProxy THEN reach1 \ {"onion"} ELSE reach1
           reach3 == IF ~i2p THEN reach2 \ {"i2p"} ELSE reach2
           np == [n \in Nets |->
                    IF n = "ipv4" THEN ipv4P
                    ELSE IF n = "ipv6" THEN ipv6P
                    ELSE IF n = "cjdns" THEN cjdnsP
                    ELSE IF n = "onion" THEN onionProxy
                    ELSE i2p]
       IN
       /\ phase' = 1
       /\ onlynet' = onets
       /\ opts' = [proxy |-> pmode, onion |-> onionOpt, listenonion |-> lonion, i2p |-> i2p, cjdns |-> cjdns, dns |-> dns, dnsseed |-> dseed]
       /\ configValid' = valid
       /\ IF valid
          THEN /\ reachable' = reach3
               /\ netProxy' = np
               /\ nameProxy' = nameP
               /\ dnsOpt' = dns
               /\ dnsseedOpt' = effDseed
          ELSE UNCHANGED <<reachable, netProxy, nameProxy, dnsOpt, dnsseedOpt>>
       /\ UNCHANGED <<directSock, proxySock, osDns, lastTargetNet,
                      onlynetOk, proxyOk, dnsOk, dial, seedAddrs, subnetIn, subnetValid>>

DialRouted(net, isAuto, isFeeler) ==
    /\ phase = 1
    /\ configValid
    /\ LET bypassOnlynet ==
               (isAuto /\ ~isFeeler /\ Mut = "onlynet_bypass_outbound")
            \/ (isAuto /\ isFeeler /\ Mut = "feeler_ignores_onlynet")
           allowed == IF isAuto THEN (net \in reachable \/ bypassOnlynet) ELSE TRUE
           effNet == IF ~isAuto /\ net = "cjdns" /\ ("cjdns" \notin reachable)
                     THEN "unroutable"
                     ELSE net
           hasProx == IF effNet = "unroutable" THEN FALSE ELSE netProxy[effNet]
           bypassProx ==
               (isAuto /\ Mut = "proxy_bypass_direct")
            \/ (~isAuto /\ Mut = "manual_bypass_proxy")
           useProxy == allowed /\ hasProx /\ ~bypassProx
           canDirect == effNet \in {"ipv4", "ipv6", "cjdns", "unroutable"}
           useDirect == allowed /\ ~useProxy /\ canDirect
       IN
       /\ phase' = 2
       /\ directSock' = useDirect
       /\ proxySock' = useProxy
       /\ osDns' = FALSE
       /\ lastTargetNet' = IF useDirect \/ useProxy THEN effNet ELSE "none"
       /\ onlynetOk' = (onlynetOk /\ ((isAuto /\ onlynet # {} /\ allowed) => (net \in onlynet)))
       /\ proxyOk' = (proxyOk /\ ((useDirect /\ effNet \in Nets) => ~netProxy[effNet]))
       /\ dial' = <<net, isAuto, isFeeler>>
       /\ UNCHANGED <<onlynet, opts, reachable, netProxy, nameProxy, dnsOpt, dnsseedOpt, configValid, dnsOk, seedAddrs, subnetIn, subnetValid>>

ManualAddNodeHost ==
    /\ phase = 1
    /\ configValid
    /\ LET allowLookup ==
            IF Mut = "dns_leak_with_proxy" THEN dnsOpt
            ELSE IF Mut = "dns_leak_with_dns0" THEN ~nameProxy
            ELSE (dnsOpt /\ ~nameProxy)
           didDns == allowLookup
           useProxy == IF didDns THEN netProxy["ipv4"] ELSE nameProxy
           useDirect == didDns /\ ~netProxy["ipv4"]
       IN
       /\ phase' = 2
       /\ directSock' = useDirect
       /\ proxySock' = useProxy
       /\ osDns' = didDns
       /\ lastTargetNet' = IF useDirect \/ useProxy THEN (IF didDns THEN "ipv4" ELSE "name") ELSE "none"
       /\ proxyOk' = (proxyOk /\ (useDirect => ~netProxy["ipv4"]))
       /\ dnsOk' = (dnsOk /\ (didDns => (~nameProxy /\ dnsOpt)))
       /\ UNCHANGED <<onlynet, opts, reachable, netProxy, nameProxy, dnsOpt, dnsseedOpt, configValid, onlynetOk, dial, seedAddrs, subnetIn, subnetValid>>

DNSSeedQuery ==
    /\ phase = 1
    /\ configValid
    /\ dnsseedOpt
    /\ LET bypassProxy == (Mut = "dnsseed_ignores_proxy")
           didDns == ~nameProxy \/ bypassProxy
           useProxy == nameProxy /\ ~bypassProxy
       IN
       /\ phase' = 2
       /\ directSock' = FALSE
       /\ proxySock' = useProxy
       /\ osDns' = didDns
       /\ seedAddrs' = didDns
       /\ lastTargetNet' = IF useProxy THEN "name" ELSE "none"
       /\ dnsOk' = (dnsOk /\ (didDns => ~nameProxy))
       /\ UNCHANGED <<onlynet, opts, reachable, netProxy, nameProxy, dnsOpt, dnsseedOpt, configValid, onlynetOk, proxyOk, dial, subnetIn, subnetValid>>

LookupSubNetCheck ==
    /\ phase = 1
    /\ configValid
    /\ LET didDns == (Mut = "subnet_allows_dns")
       IN
       /\ phase' = 2
       /\ directSock' = FALSE
       /\ proxySock' = FALSE
       /\ osDns' = didDns
       /\ lastTargetNet' = "none"
       /\ subnetIn' = "host"
       /\ subnetValid' = didDns
       /\ dnsOk' = (dnsOk /\ ~didDns)
       /\ UNCHANGED <<onlynet, opts, reachable, netProxy, nameProxy, dnsOpt, dnsseedOpt, configValid, onlynetOk, proxyOk, dial, seedAddrs>>

LookupSubNetShape(shape) ==
    /\ phase = 1
    /\ configValid
    /\ LET stripped == IF Mut = "bracket_either" THEN shape # "bare" ELSE shape = "bracketed"
           literalOk == shape = "bare" \/ (stripped /\ shape # "bare")
       IN
       /\ phase' = 2
       /\ directSock' = FALSE
       /\ proxySock' = FALSE
       /\ osDns' = FALSE
       /\ lastTargetNet' = "none"
       /\ subnetIn' = shape
       /\ subnetValid' = literalOk
       /\ UNCHANGED <<onlynet, opts, reachable, netProxy, nameProxy, dnsOpt, dnsseedOpt, configValid, onlynetOk, proxyOk, dnsOk, dial, seedAddrs>>

Next ==
    \/ \E onets \in OnlynetModes, pm \in ProxyModes, on \in OnionModes, lo \in ListenOnionModes,
          i2p \in I2PModes, cj \in CjdnsModes, d \in DnsModes, ds \in DnsseedModes :
          Configure(onets, pm, on, lo, i2p, cj, d, ds)
    \/ \E n \in Nets : DialRouted(n, TRUE, FALSE)
    \/ \E n \in Nets : DialRouted(n, TRUE, TRUE)
    \/ \E n \in Nets : DialRouted(n, FALSE, FALSE)
    \/ ManualAddNodeHost
    \/ DNSSeedQuery
    \/ LookupSubNetCheck
    \/ \E sh \in SubnetShapes : LookupSubNetShape(sh)

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ phase \in 0..2
    /\ onlynet \subseteq Nets
    /\ opts \in OptRec
    /\ reachable \subseteq Nets
    /\ netProxy \in [Nets -> BOOLEAN]
    /\ nameProxy \in BOOLEAN
    /\ dnsOpt \in BOOLEAN
    /\ dnsseedOpt \in BOOLEAN
    /\ configValid \in BOOLEAN
    /\ directSock \in BOOLEAN
    /\ proxySock \in BOOLEAN
    /\ osDns \in BOOLEAN
    /\ lastTargetNet \in AllNetNames
    /\ onlynetOk \in BOOLEAN
    /\ proxyOk \in BOOLEAN
    /\ dnsOk \in BOOLEAN
    /\ dial \in (Nets \cup {"none"}) \X BOOLEAN \X BOOLEAN
    /\ seedAddrs \in BOOLEAN
    /\ subnetIn \in AllShapes \cup {"host", "none"}
    /\ subnetValid \in BOOLEAN

OnlynetNoEscape ==
    /\ onlynetOk
    /\ (configValid /\ onlynet # {}) => (reachable \subseteq onlynet)

ProxyNoDirectSocketLeak ==
    proxyOk

ProxyNoDirectDNSLeak ==
    dnsOk

PrivacyNetsRequireProxy ==
    (phase >= 1 /\ configValid) => (
        ("onion" \in reachable => netProxy["onion"]) /\
        ("i2p" \in reachable => netProxy["i2p"]) /\
        (directSock => lastTargetNet \notin {"onion", "i2p"}))

InitRejectsImpossibleOnlynet ==
    (phase >= 1 /\ configValid) => (
        ~(opts.proxy = "i2p") /\
        ~("onion" \in onlynet /\ opts.onion = "disabled") /\
        ~("onion" \in onlynet /\ ~netProxy["onion"] /\ ~opts.listenonion) /\
        ~("i2p" \in onlynet /\ ~netProxy["i2p"]) /\
        ~(onlynet = {"cjdns"} /\ "cjdns" \notin reachable) /\
        ~(dnsseedOpt /\ onlynet # {} /\ "ipv4" \notin onlynet /\ "ipv6" \notin onlynet))

InvalidConfigNeverDials ==
    phase = 2 => configValid

PerNetProxyConsistent ==
    (phase >= 1 /\ configValid) => (
        /\ (opts.proxy = "all" => (netProxy["ipv4"] /\ netProxy["ipv6"] /\ netProxy["cjdns"] /\ nameProxy))
        /\ (opts.proxy = "ipv4" => (netProxy["ipv4"] /\ ~netProxy["ipv6"] /\ ~netProxy["cjdns"] /\ nameProxy))
        /\ (opts.proxy = "ipv6" => (~netProxy["ipv4"] /\ netProxy["ipv6"] /\ ~netProxy["cjdns"] /\ nameProxy))
        /\ (opts.proxy = "cjdns" => (~netProxy["ipv4"] /\ ~netProxy["ipv6"] /\ netProxy["cjdns"] /\ ~nameProxy))
        /\ (opts.proxy = "onion" => (~netProxy["ipv4"] /\ ~netProxy["ipv6"] /\ ~netProxy["cjdns"] /\ ~nameProxy))
        /\ (opts.proxy = "none" => (~netProxy["ipv4"] /\ ~netProxy["ipv6"] /\ ~netProxy["cjdns"] /\ ~nameProxy)))

WNoOnionOnlyProxy ==
    ~(phase = 2 /\ onlynet = {"onion"} /\ proxySock /\ ~directSock /\ ~osDns)

WNoGlobalProxyHost ==
    ~(phase = 2 /\ nameProxy /\ proxySock /\ ~directSock /\ ~osDns /\ lastTargetNet = "name")

WNoI2POnly ==
    ~(phase = 2 /\ onlynet = {"i2p"} /\ proxySock /\ ~directSock)

WNoCjdnsFlip ==
    ~(phase = 2 /\ "cjdns" \notin reachable /\ lastTargetNet = "unroutable" /\ directSock)

WNoCjdnsOnlyProxy ==
    ~(phase = 2 /\ onlynet = {"cjdns"} /\ "cjdns" \in reachable /\ lastTargetNet = "cjdns" /\ proxySock /\ ~directSock)

WNoCjdnsPerNetProxy ==
    ~(phase = 2 /\ opts.proxy = "cjdns" /\ netProxy["cjdns"] /\ ~nameProxy /\ lastTargetNet = "cjdns" /\ proxySock)

WNoListenOnionOnlynet ==
    ~(phase = 1 /\ configValid /\ onlynet = {"onion"} /\ opts.listenonion /\ ~netProxy["onion"] /\ "onion" \notin reachable)

====
