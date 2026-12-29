---- MODULE AddrRelayRef ----
EXTENDS AddrRelay

AbsRelay == [e \in E |-> st[e].relay]
AbsGar == [e \in E |-> st[e].gar]
AbsTok == [e \in E |-> st[e].tok]
AbsQ == [e \in E |-> st[e].q]

If == INSTANCE AddrRelay_If WITH
    Nodes <- Nodes,
    Endpoints <- E,
    Addrs <- Addrs,
    V2Only <- V2Only,
    K <- K,
    InitAddrman <- InitAddrman,
    absAddrman <- addrman,
    absRelay <- AbsRelay,
    absGar <- AbsGar,
    absTok <- AbsTok,
    absQ <- AbsQ

RefTypeOK == If!AbsTypeOK
RefQueueCap == If!AbsQueueCap
RefHelpers ==
    /\ \A e \in E, a \in Addrs : If!IsCompat(st[e].v2, a) = Compat(st[e], a)
    /\ \A e \in E : If!CanRelayType(e[2] = "o", Type[e[1]]) = ~NoRelayType(e)
    /\ \A e \in E : If!RateAcceptCount(K, st[e].tok) = Min(K, st[e].tok)
    /\ \A e \in E : If!GetaddrAllowed(e[2] = "i", st[e].gar) = (e[2] = "i" /\ ~st[e].gar)
RefSpec == If!AbsSpec

====
