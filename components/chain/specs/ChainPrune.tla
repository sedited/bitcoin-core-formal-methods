----------------------------- MODULE ChainPrune -----------------------------
EXTENDS Integers, FiniteSets

CONSTANTS Mode

VARIABLES tipH, hdrAhead, files, lockH, checkPrune, havePruned, excess, flushes, step

vars == <<tipH, hdrAhead, files, lockH, checkPrune, havePruned, excess, flushes, step>>

MinInt(a, b) == IF a <= b THEN a ELSE b
MaxInt(a, b) == IF a >= b THEN a ELSE b

FileLastH == [f \in 0..4 |-> CASE f = 0 -> 7 [] f = 1 -> 8 [] f = 2 -> 9 [] f = 3 -> 10 [] f = 4 -> 299]
FileCost == [f \in 0..4 |-> CASE f = 0 -> 9 [] f = 1 -> 5 [] f = 2 -> 1 [] f = 3 -> 1 [] f = 4 -> 5000]

LockLimit == IF lockH = -1 \/ lockH = 9999 THEN tipH ELSE MaxInt(1, MinInt(tipH, lockH - 11))
MaxPruneH == MaxInt(0, tipH - 288)
LastCanPrune(req) == MinInt(MinInt(LockLimit, req), MaxPruneH)

RECURSIVE AutoPruneLoop(_, _, _, _)
AutoPruneLoop(f, rem, curEx, lastCan) ==
    IF f > 4 \/ curEx < 0 THEN [pruned |-> {}, ex |-> curEx]
    ELSE IF f \in rem /\ FileLastH[f] <= lastCan
         THEN LET r == AutoPruneLoop(f + 1, rem, curEx - FileCost[f], lastCan)
              IN [pruned |-> r.pruned \cup {f}, ex |-> r.ex]
         ELSE AutoPruneLoop(f + 1, rem, curEx, lastCan)

Init ==
    /\ tipH = CASE Mode = "empty" -> -1 [] Mode = "lockdisc" -> 20 [] OTHER -> 300
    /\ hdrAhead = FALSE
    /\ files = CASE Mode = "empty" -> {0} [] Mode = "lockdisc" -> {0, 1, 2, 3} [] OTHER -> {0, 1, 2, 3, 4}
    /\ lockH = -1
    /\ checkPrune = FALSE
    /\ havePruned = FALSE
    /\ excess = IF Mode = "lockdisc" THEN -100 ELSE 4
    /\ flushes = 0
    /\ step = 0

ActPruneAuto_0 ==
    /\ step < 4
    /\ IF Mode = "empty" THEN step = 0 ELSE Mode \in {"auto", "interleave"} /\ ~havePruned
    /\ IF tipH < 0 \/ tipH <= 100 \/ excess < 0
       THEN /\ UNCHANGED <<files, havePruned, excess, flushes>>
       ELSE LET r == AutoPruneLoop(0, files, excess, LastCanPrune(tipH))
            IN /\ files' = files \ r.pruned
               /\ excess' = r.ex
               /\ havePruned' = (havePruned \/ r.pruned # {})
               /\ flushes' = flushes + (IF r.pruned # {} THEN 1 ELSE 0)
    /\ checkPrune' = FALSE
    /\ step' = step + 1
    /\ UNCHANGED <<tipH, hdrAhead, lockH>>

ActSetLockInf_0 ==
    /\ \/ (Mode = "lockdisc" /\ step = 0 /\ lockH = -1)
       \/ (Mode = "interleave" /\ step < 2 /\ lockH = -1)
    /\ lockH' = 9999
    /\ step' = step + 1
    /\ UNCHANGED <<tipH, hdrAhead, files, checkPrune, havePruned, excess, flushes>>

ActDiscTip_0 ==
    /\ \/ (Mode = "lockdisc" /\ step = 1 /\ tipH = 20)
       \/ (Mode = "interleave" /\ step < 3 /\ tipH = 300)
    /\ LET newTip == tipH - 1
       IN /\ tipH' = newTip
          /\ lockH' = MinInt(lockH, newTip)
    /\ step' = step + 1
    /\ UNCHANGED <<hdrAhead, files, checkPrune, havePruned, excess, flushes>>

ActSync300_0 ==
    /\ Mode = "lockdisc" /\ step = 2 /\ tipH = 19
    /\ tipH' = 300
    /\ step' = 3
    /\ UNCHANGED <<hdrAhead, files, lockH, checkPrune, havePruned, excess, flushes>>

ActPruneManual_0 ==
    /\ \/ (Mode = "lockdisc" /\ step = 3 /\ tipH = 300)
       \/ (Mode = "interleave" /\ step < 4 /\ ~havePruned)
    /\ LET lastCan == LastCanPrune(12)
           P == {f \in files : FileLastH[f] <= lastCan}
       IN /\ files' = files \ P
          /\ havePruned' = (havePruned \/ P # {})
          /\ flushes' = flushes + (IF P # {} THEN 1 ELSE 0)
    /\ step' = step + 1
    /\ UNCHANGED <<tipH, hdrAhead, lockH, checkPrune, excess>>

ActHeaderAhead_0 ==
    /\ Mode \in {"auto", "interleave"} /\ ~hdrAhead /\ step < 2 /\ tipH = 300
    /\ hdrAhead' = TRUE
    /\ step' = step + 1
    /\ UNCHANGED <<tipH, files, lockH, checkPrune, havePruned, excess, flushes>>

ActSetLockLow_0 ==
    /\ \/ (Mode = "auto" /\ lockH = -1 /\ step = 0)
       \/ (Mode = "interleave" /\ lockH = -1 /\ step < 2)
    /\ lockH' = 12
    /\ step' = step + 1
    /\ UNCHANGED <<tipH, hdrAhead, files, checkPrune, havePruned, excess, flushes>>

ActClearLock_0 ==
    /\ \/ (Mode = "auto" /\ lockH = 12 /\ step = 2)
       \/ (Mode = "interleave" /\ lockH \in {12, 299, 9999} /\ step < 4)
    /\ lockH' = -1
    /\ step' = step + 1
    /\ UNCHANGED <<tipH, hdrAhead, files, checkPrune, havePruned, excess, flushes>>

ActForceFlush_0 ==
    /\ Mode \in {"auto", "interleave"} /\ ~checkPrune /\ step < 4 /\ flushes < 1
    /\ flushes' = flushes + 1
    /\ step' = step + 1
    /\ UNCHANGED <<tipH, hdrAhead, files, lockH, checkPrune, havePruned, excess>>

NextPrune ==
    \/ ActPruneAuto_0
    \/ ActSetLockInf_0
    \/ ActDiscTip_0
    \/ ActSync300_0
    \/ ActPruneManual_0
    \/ ActHeaderAhead_0
    \/ ActSetLockLow_0
    \/ ActClearLock_0
    \/ ActForceFlush_0

SpecPrune == Init /\ [][NextPrune]_vars

TypeOKPrune ==
    /\ tipH \in {-1, 19, 20, 299, 300}
    /\ hdrAhead \in BOOLEAN
    /\ files \subseteq 0..4
    /\ lockH \in {-1, 12, 19, 299, 9999}
    /\ checkPrune \in BOOLEAN
    /\ havePruned \in BOOLEAN
    /\ excess \in -200..10
    /\ flushes \in 0..4
    /\ step \in 0..4

PruneSafe ==
    /\ (tipH < 0 => 0 \in files)
    /\ (Mode \in {"auto", "interleave"} => 4 \in files)

PruneLockProtected ==
    [][(lockH >= 0 /\ lockH # 9999) =>
        \A f \in files : FileLastH[f] > lockH - 11 => f \in files']_vars

KeepWindowProtected ==
    [][\A f \in files : FileLastH[f] > MaxPruneH => f \in files']_vars

HavePrunedMonotonic == [][havePruned => havePruned']_vars
PruneImpliesHavePruned == [][files' # files => havePruned']_vars
PruneFlushesState == [][files' # files => flushes' = flushes + 1]_vars
=============================================================================
