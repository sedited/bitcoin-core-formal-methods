---- MODULE BanMan ----
EXTENDS Integers, FiniteSets

CONSTANTS
    N,
    HasSubnet,
    DefaultBan,
    MaxT,
    GenCap,
    BloomOnly,
    Mut

ASSUME N \in Nat /\ N >= 1
ASSUME HasSubnet \in {0, 1}
ASSUME DefaultBan \in Nat /\ DefaultBan >= 1
ASSUME MaxT \in Nat /\ MaxT >= 1
ASSUME GenCap \in Nat
ASSUME BloomOnly \in BOOLEAN

Addrs == 1..N
Subnets == 1..(N + HasSubnet)
MaxUntil == MaxT + DefaultBan + 2

VARIABLES
    now,
    banned,
    disk,
    dirty,
    gen,
    genCnt,
    discGen,
    streakAddr,
    streakCnt,
    singleIpFlushed,
    bannedSub,
    bannedAddr,
    monoOk,
    unbanOk,
    clearOk,
    reloadOk

vars == <<now, banned, disk, dirty, gen, genCnt, discGen, streakAddr, streakCnt, singleIpFlushed, bannedSub, bannedAddr, monoOk, unbanOk, clearOk, reloadOk>>

Covers(s, a) ==
    IF s <= N THEN s = a ELSE TRUE

TrueSwept(b, t) ==
    [s \in Subnets |->
        IF b[s] = 0 \/ t > b[s] THEN 0 ELSE b[s]]

Swept(b, t) ==
    [s \in Subnets |->
        IF b[s] = 0 THEN 0
        ELSE IF (IF Mut = "sweep_ge" THEN t >= b[s] ELSE t > b[s]) THEN 0
        ELSE b[s]]

IsBannedSubAt(b, t, s) ==
    b[s] > 0 /\ (IF Mut = "isbanned_le" THEN t <= b[s] ELSE t < b[s])

IsBannedAddrAt(b, t, a) ==
    \E s \in Subnets : Covers(s, a) /\ IsBannedSubAt(b, t, s)

SubView(b, t) ==
    [s \in Subnets |-> IsBannedSubAt(b, t, s)]

AddrView(b, t) ==
    [a \in Addrs |-> IsBannedAddrAt(b, t, a)]

ZeroDisc ==
    [a \in Addrs |-> 0]

DiscSet ==
    {a \in Addrs : discGen[a] /= 0}

IsBannedSub(s) == bannedSub[s]
IsBannedAddr(a) == bannedAddr[a]
IsDiscouraged(a) == discGen[a] /= 0

Init ==
    /\ now = 1
    /\ banned = [s \in Subnets |-> 0]
    /\ disk = [s \in Subnets |-> 0]
    /\ dirty = FALSE
    /\ gen = 1
    /\ genCnt = 0
    /\ discGen = ZeroDisc
    /\ streakAddr = 0
    /\ streakCnt = 0
    /\ singleIpFlushed = FALSE
    /\ bannedSub = SubView([s \in Subnets |-> 0], 1)
    /\ bannedAddr = AddrView([s \in Subnets |-> 0], 1)
    /\ monoOk = TRUE
    /\ unbanOk = TRUE
    /\ clearOk = TRUE
    /\ reloadOk = TRUE

DoDump(b, d, t) ==
    LET sb == Swept(b, t)
        changed == sb /= b
        need == d \/ changed
    IN IF need THEN [banned |-> sb, disk |-> sb, dirty |-> FALSE]
       ELSE [banned |-> sb, disk |-> disk, dirty |-> FALSE]

BanAction(s, offset, sinceEpoch) ==
    LET normOff == IF offset <= 0 THEN DefaultBan ELSE offset
        normEpoch == IF offset <= 0 THEN FALSE ELSE sinceEpoch
        until == (IF normEpoch THEN 0 ELSE now) + normOff
        doUpdate == IF Mut = "shorten_ban" THEN until > 0 ELSE banned[s] < until
    IN /\ until <= MaxUntil
       /\ IF doUpdate THEN
              LET b1 == [banned EXCEPT ![s] = until]
                  res == DoDump(b1, TRUE, now)
              IN /\ banned' = res.banned
                 /\ disk' = res.disk
                 /\ dirty' = res.dirty
                 /\ bannedSub' = SubView(res.banned, now)
                 /\ bannedAddr' = AddrView(res.banned, now)
                 /\ monoOk' = (monoOk /\ (until >= banned[s]))
          ELSE
              UNCHANGED <<banned, disk, dirty, bannedSub, bannedAddr, monoOk>>
       /\ UNCHANGED <<now, gen, genCnt, discGen, streakAddr, streakCnt, singleIpFlushed, unbanOk, clearOk, reloadOk>>

BanDefault(s) ==
    /\ ~BloomOnly
    /\ s \in Subnets
    /\ BanAction(s, 0, FALSE)

BanRelative(s) ==
    /\ ~BloomOnly
    /\ \E offset \in {1, 2} :
           /\ s \in Subnets
           /\ BanAction(s, offset, FALSE)

BanAbsolute(s) ==
    /\ ~BloomOnly
    /\ \E offset \in {1, 2} :
           /\ s \in Subnets
           /\ BanAction(s, offset, TRUE)

UnbanSub(s) ==
    /\ ~BloomOnly
    /\ IF banned[s] = 0 THEN
           UNCHANGED vars
       ELSE
           LET b1 == IF Mut = "unban_subnet" /\ s <= N /\ HasSubnet = 1
                     THEN [x \in Subnets |-> IF x = s \/ x = N + 1 THEN 0 ELSE banned[x]]
                     ELSE [banned EXCEPT ![s] = 0]
               res == DoDump(b1, TRUE, now)
               exact == res.banned[s] = 0 /\ \A x \in Subnets \ {s} : res.banned[x] = TrueSwept(banned, now)[x]
           IN /\ banned' = res.banned
              /\ disk' = res.disk
              /\ dirty' = res.dirty
              /\ bannedSub' = SubView(res.banned, now)
              /\ bannedAddr' = AddrView(res.banned, now)
              /\ unbanOk' = (unbanOk /\ exact)
              /\ UNCHANGED <<now, gen, genCnt, discGen, streakAddr, streakCnt, singleIpFlushed, monoOk, clearOk, reloadOk>>

ClearBanned ==
    LET b1 == [s \in Subnets |-> 0]
        res == DoDump(b1, TRUE, now)
        clr == Mut = "clear_discouraged"
        nextDisc == IF clr THEN ZeroDisc ELSE discGen
        nextGen == IF clr THEN 1 ELSE gen
        nextCnt == IF clr THEN 0 ELSE genCnt
        nextStreak == IF clr THEN 0 ELSE streakAddr
        nextStreakCnt == IF clr THEN 0 ELSE streakCnt
        ok == (\A s \in Subnets : res.banned[s] = 0 /\ res.disk[s] = 0) /\ nextDisc = discGen
    IN /\ banned' = res.banned
       /\ disk' = res.disk
       /\ dirty' = res.dirty
       /\ gen' = nextGen
       /\ genCnt' = nextCnt
       /\ discGen' = nextDisc
       /\ streakAddr' = nextStreak
       /\ streakCnt' = nextStreakCnt
       /\ bannedSub' = SubView(res.banned, now)
       /\ bannedAddr' = AddrView(res.banned, now)
       /\ clearOk' = (clearOk /\ ok)
       /\ UNCHANGED <<now, singleIpFlushed, monoOk, unbanOk, reloadOk>>

GetBanned ==
    /\ ~BloomOnly
    /\ LET sb == Swept(banned, now)
       IN /\ banned' = sb
          /\ dirty' = (dirty \/ (sb /= banned))
          /\ bannedSub' = SubView(sb, now)
          /\ bannedAddr' = AddrView(sb, now)
          /\ UNCHANGED <<now, disk, gen, genCnt, discGen, streakAddr, streakCnt, singleIpFlushed, monoOk, unbanOk, clearOk, reloadOk>>

DumpBanlist ==
    /\ ~BloomOnly
    /\ LET res == DoDump(banned, dirty, now)
       IN /\ banned' = res.banned
          /\ disk' = res.disk
          /\ dirty' = res.dirty
          /\ bannedSub' = SubView(res.banned, now)
          /\ bannedAddr' = AddrView(res.banned, now)
          /\ UNCHANGED <<now, gen, genCnt, discGen, streakAddr, streakCnt, singleIpFlushed, monoOk, unbanOk, clearOk, reloadOk>>

Discourage(a) ==
    /\ a \in Addrs
    /\ IF GenCap = 0 THEN
           /\ discGen' = [discGen EXCEPT ![a] = 1]
           /\ UNCHANGED <<gen, genCnt, streakAddr, streakCnt, singleIpFlushed>>
       ELSE
           LET maxStreak == 2 * GenCap + 1
               nextSC == IF streakAddr = a THEN (IF streakCnt < maxStreak THEN streakCnt + 1 ELSE streakCnt) ELSE 1
               dedup == Mut = "dedup_discourage" /\ discGen[a] /= 0
               numGen == IF Mut = "two_gen" THEN 2 ELSE 3
               roll == ~dedup /\ genCnt = GenCap
               nextGen == IF roll THEN (IF gen >= numGen THEN 1 ELSE gen + 1) ELSE gen
               nextCnt == IF dedup THEN genCnt ELSE IF roll THEN 1 ELSE genCnt + 1
               nextDisc == IF dedup THEN discGen
                           ELSE IF roll
                           THEN [x \in Addrs |-> IF x = a THEN nextGen ELSE IF discGen[x] = nextGen THEN 0 ELSE discGen[x]]
                           ELSE [discGen EXCEPT ![a] = gen]
               flushed == streakAddr = a /\ discGen[a] /= 0 /\ \E b \in Addrs \ {a} : discGen[b] /= 0 /\ nextDisc[b] = 0
           IN /\ gen' = nextGen
              /\ genCnt' = nextCnt
              /\ discGen' = nextDisc
              /\ streakAddr' = a
              /\ streakCnt' = nextSC
              /\ singleIpFlushed' = (singleIpFlushed \/ flushed)
    /\ UNCHANGED <<now, banned, disk, dirty, bannedSub, bannedAddr, monoOk, unbanOk, clearOk, reloadOk>>

Reload ==
    LET d1 == DoDump(banned, dirty, now)
        keep == Mut = "persist_discouraged"
        nextDisc == IF keep THEN discGen ELSE ZeroDisc
        nextGen == IF keep THEN gen ELSE 1
        nextCnt == IF keep THEN genCnt ELSE 0
        nextStreak == IF keep THEN streakAddr ELSE 0
        nextSC == IF keep THEN streakCnt ELSE 0
        nextFlushed == IF keep THEN singleIpFlushed ELSE FALSE
        ok == nextDisc = ZeroDisc /\ d1.disk = TrueSwept(banned, now) /\ d1.banned = d1.disk
    IN /\ banned' = d1.banned
       /\ disk' = d1.disk
       /\ dirty' = FALSE
       /\ gen' = nextGen
       /\ genCnt' = nextCnt
       /\ discGen' = nextDisc
       /\ streakAddr' = nextStreak
       /\ streakCnt' = nextSC
       /\ singleIpFlushed' = nextFlushed
       /\ bannedSub' = SubView(d1.banned, now)
       /\ bannedAddr' = AddrView(d1.banned, now)
       /\ reloadOk' = (reloadOk /\ ok)
       /\ UNCHANGED <<now, monoOk, unbanOk, clearOk>>

ReloadAfterTick ==
    /\ ~BloomOnly
    /\ now < MaxT
    /\ LET d1 == DoDump(banned, dirty, now)
           t1 == now + 1
           loaded == Swept(d1.disk, t1)
           keep == Mut = "persist_discouraged"
           nextDisc == IF keep THEN discGen ELSE ZeroDisc
           nextGen == IF keep THEN gen ELSE 1
           nextCnt == IF keep THEN genCnt ELSE 0
           nextStreak == IF keep THEN streakAddr ELSE 0
           nextSC == IF keep THEN streakCnt ELSE 0
           nextFlushed == IF keep THEN singleIpFlushed ELSE FALSE
           ok == nextDisc = ZeroDisc /\ loaded = TrueSwept(d1.disk, t1)
       IN /\ now' = t1
          /\ banned' = loaded
          /\ disk' = loaded
          /\ dirty' = FALSE
          /\ gen' = nextGen
          /\ genCnt' = nextCnt
          /\ discGen' = nextDisc
          /\ streakAddr' = nextStreak
          /\ streakCnt' = nextSC
          /\ singleIpFlushed' = nextFlushed
          /\ bannedSub' = SubView(loaded, t1)
          /\ bannedAddr' = AddrView(loaded, t1)
          /\ reloadOk' = (reloadOk /\ ok)
          /\ UNCHANGED <<monoOk, unbanOk, clearOk>>

Tick ==
    /\ ~BloomOnly
    /\ now < MaxT
    /\ now' = now + 1
    /\ bannedSub' = SubView(banned, now + 1)
    /\ bannedAddr' = AddrView(banned, now + 1)
    /\ UNCHANGED <<banned, disk, dirty, gen, genCnt, discGen, streakAddr, streakCnt, singleIpFlushed, monoOk, unbanOk, clearOk, reloadOk>>

Next ==
    \/ \E s \in Subnets : BanDefault(s)
    \/ \E s \in Subnets : BanRelative(s)
    \/ \E s \in Subnets : BanAbsolute(s)
    \/ \E s \in Subnets : UnbanSub(s)
    \/ ClearBanned
    \/ GetBanned
    \/ DumpBanlist
    \/ \E a \in Addrs : Discourage(a)
    \/ Reload
    \/ ReloadAfterTick
    \/ Tick

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ now \in 1..MaxT
    /\ banned \in [Subnets -> 0..MaxUntil]
    /\ disk \in [Subnets -> 0..MaxUntil]
    /\ dirty \in BOOLEAN
    /\ gen \in 1..3
    /\ genCnt \in 0..GenCap
    /\ discGen \in [Addrs -> 0..3]
    /\ streakAddr \in 0..N
    /\ streakCnt \in 0..(2 * GenCap + 1)
    /\ singleIpFlushed \in BOOLEAN
    /\ bannedSub \in [Subnets -> BOOLEAN]
    /\ bannedAddr \in [Addrs -> BOOLEAN]
    /\ monoOk \in BOOLEAN
    /\ unbanOk \in BOOLEAN
    /\ clearOk \in BOOLEAN
    /\ reloadOk \in BOOLEAN

DiskMatchesClean ==
    ~dirty => disk = banned

ActiveBanOnDisk ==
    \A s \in Subnets : banned[s] >= now => disk[s] = banned[s]

DirtyHasExpiredOnDisk ==
    dirty => \E s \in Subnets : disk[s] > 0 /\ disk[s] < now /\ banned[s] = 0

BannedViewConsistent ==
    /\ \A s \in Subnets : bannedSub[s] <=> (banned[s] > now)
    /\ \A a \in Addrs : bannedAddr[a] <=> \E s \in Subnets : Covers(s, a) /\ banned[s] > now

BloomEmptyAtZero ==
    (GenCap > 0 /\ genCnt = 0) => \A a \in Addrs : discGen[a] = 0

ExpiryMonotone == monoOk

UnbanExact == unbanOk

ClearPreservesDisc == clearOk

ReloadResetsDisc == reloadOk

NoSingleIpFlush ==
    ~singleIpFlushed

WNoSubnetOnlyBan ==
    ~(\E a \in Addrs : IsBannedAddr(a) /\ ~IsBannedSub(a))

WNoExpiryBoundary ==
    ~(\E s \in Subnets : banned[s] = now /\ ~IsBannedSub(s))

WNoDiscouraged ==
    DiscSet = {}

====
