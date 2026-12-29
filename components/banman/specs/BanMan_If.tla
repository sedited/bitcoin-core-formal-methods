---- MODULE BanMan_If ----
EXTENDS Integers, FiniteSets

CONSTANTS Addrs, Subnets

VARIABLES absBanned, absDiscouraged

absVars == <<absBanned, absDiscouraged>>

IsBannedAt(until, t) == until > 0 /\ t < until

IsExpiredAt(until, t) == until = 0 \/ t > until

IsBlocked(isBanned, isDisc) == isBanned \/ isDisc

ClearKeepsDisc(discVal, clearDiscMut) == IF clearDiscMut THEN FALSE ELSE discVal

AbsInit ==
    /\ absBanned = {}
    /\ absDiscouraged = {}

AbsTypeOK ==
    /\ absBanned \subseteq Subnets
    /\ absDiscouraged \subseteq Addrs

AbsBan(s) ==
    /\ s \in Subnets
    /\ absBanned' = absBanned \cup {s}
    /\ UNCHANGED absDiscouraged

AbsUnban(s) ==
    /\ s \in Subnets
    /\ absBanned' = absBanned \ {s}
    /\ UNCHANGED absDiscouraged

AbsClearBanned ==
    /\ absBanned' = {}
    /\ UNCHANGED absDiscouraged

AbsDiscourage(a) ==
    /\ a \in Addrs
    /\ \E ev \in SUBSET (absDiscouraged \ {a}) :
         absDiscouraged' = (absDiscouraged \ ev) \cup {a}
    /\ UNCHANGED absBanned

AbsExpire ==
    /\ \E exp \in SUBSET absBanned :
         absBanned' = absBanned \ exp
    /\ UNCHANGED absDiscouraged

AbsReload ==
    /\ \E exp \in SUBSET absBanned :
         absBanned' = absBanned \ exp
    /\ absDiscouraged' = {}

AbsNext ==
    \/ \E s \in Subnets : AbsBan(s)
    \/ \E s \in Subnets : AbsUnban(s)
    \/ AbsClearBanned
    \/ \E a \in Addrs : AbsDiscourage(a)
    \/ AbsExpire
    \/ AbsReload

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
