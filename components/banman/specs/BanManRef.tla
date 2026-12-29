---- MODULE BanManRef ----
EXTENDS BanMan

AbsBanned == {s \in Subnets : bannedSub[s]}
AbsDiscouraged == {a \in Addrs : discGen[a] /= 0}

If == INSTANCE BanMan_If WITH
    Addrs <- Addrs,
    Subnets <- Subnets,
    absBanned <- AbsBanned,
    absDiscouraged <- AbsDiscouraged

RefTypeOK == If!AbsTypeOK
RefHelpers ==
    /\ \A s \in Subnets : If!IsBannedAt(banned[s], now) = IsBannedSubAt(banned, now, s)
    /\ \A s \in Subnets : If!IsExpiredAt(banned[s], now) = (TrueSwept(banned, now)[s] = 0)
    /\ \A a \in Addrs : If!IsBlocked(IsBannedAddr(a), IsDiscouraged(a)) = (IsBannedAddr(a) \/ IsDiscouraged(a))
    /\ \A a \in Addrs : If!ClearKeepsDisc(IsDiscouraged(a), FALSE) = IsDiscouraged(a)
RefSpec == If!AbsSpec

====
