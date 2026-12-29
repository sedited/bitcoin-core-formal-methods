---- MODULE Pow ----
EXTENDS Integers, Sequences, Util

CONSTANTS
  Interval,
  TargetSpacing,
  PowLimit,
  InitBits,
  AllowMinDiff,
  NoRetarget,
  EnforceBIP94,
  VBPeriod,
  VBThreshold,
  VBStart,
  VBTimeout,
  VBMinAct,
  TimeSteps,
  UseSig,
  MaxH,
  Mut

VARIABLES times, bits, sigs, vbState, vbNext, vbSince, vbStats, depActiveAt, depActiveAfter, depActiveAfterPrev, perm

vars == <<times, bits, sigs, vbState, vbNext, vbSince, vbStats, depActiveAt, depActiveAfter, depActiveAfterPrev, perm>>

TargetTimespan == Interval * TargetSpacing

RECURSIVE CompactRec(_, _)
CompactRec(x, k) ==
  IF x < 8388608 THEN x * k ELSE CompactRec(x \div 256, k * 256)

Compact(x) == CompactRec(x, 1)

PowLimitBits == Compact(PowLimit)

InitVB ==
  IF VBStart = -1 THEN "ACTIVE"
  ELSE IF VBStart = -2 THEN "FAILED"
  ELSE "DEFINED"

RECURSIVE SinceOf(_, _, _)
SinceOf(vs, k, st) ==
  IF k = 0 THEN 0
  ELSE IF vs[k] = st THEN SinceOf(vs, k - 1, st)
  ELSE k

VBParen == [b \in 0..MaxH |-> IF b = 0 THEN -1 ELSE b - 1]

VBAbsKnown == 0..(Len(times) - 1)

VBAbsState == [b \in 0..MaxH |->
  IF b < Len(times) - 1 THEN vbState[b + 2]
  ELSE IF b = Len(times) - 1 THEN vbNext
  ELSE InitVB]

VBAbsSince == [b \in 0..MaxH |->
  IF b < Len(times) - 1 THEN SinceOf(vbState, b, vbState[b + 1])
  ELSE IF b = Len(times) - 1 THEN vbSince
  ELSE 0]

VB == INSTANCE VersionBits_If WITH
  Blocks <- 0..MaxH,
  absKnown <- VBAbsKnown,
  absState <- VBAbsState,
  absSince <- VBAbsSince

RECURSIVE InsertSorted(_, _)
InsertSorted(seq, x) ==
  IF Len(seq) = 0 THEN <<x>>
  ELSE IF x <= Head(seq) THEN <<x>> \o seq
  ELSE <<Head(seq)>> \o InsertSorted(Tail(seq), x)

RECURSIVE SortWindow(_, _, _)
SortWindow(ts, lo, hi) ==
  IF lo > hi THEN <<>>
  ELSE InsertSorted(SortWindow(ts, lo + 1, hi), ts[lo])

MTP(ts, h) ==
  LET lo == Max(1, h - 9)
      hi == h + 1
      sorted == SortWindow(ts, lo, hi)
  IN sorted[(Len(sorted) \div 2) + 1]

RECURSIVE WalkBack(_)
WalkBack(i) ==
  IF i > 0 /\ (i % Interval) /= 0 /\ bits[i + 1] = PowLimitBits
  THEN WalkBack(i - 1)
  ELSE bits[i + 1]

CalcNextWork(h) ==
  IF NoRetarget THEN bits[h + 1]
  ELSE
    LET firstH == h - (Interval - 1)
        actual == times[h + 1] - times[firstH + 1]
        lo == TargetTimespan \div 4
        hi == TargetTimespan * 4
        c1 == IF Mut = "no_clamp_low" THEN actual ELSE Max(lo, actual)
        clamped == IF Mut = "no_clamp_high" THEN c1 ELSE Min(hi, c1)
        base == IF EnforceBIP94 /\ Mut /= "no_bip94" THEN bits[firstH + 1] ELSE bits[h + 1]
        raw == (base * clamped) \div TargetTimespan
    IN Compact(Min(PowLimit, raw))

NextWork(nt) ==
  LET h == Len(times) - 1
      nh == h + 1
  IN IF (nh % Interval) /= 0 THEN
       IF AllowMinDiff THEN
         IF nt > times[h + 1] + 2 * TargetSpacing THEN PowLimitBits
         ELSE IF Mut = "no_mindiff_walkback" THEN bits[h + 1]
         ELSE WalkBack(h)
       ELSE bits[h + 1]
     ELSE CalcNextWork(h)

RECURSIVE CountSig(_, _, _)
CountSig(ss, lo, hi) ==
  IF lo > hi THEN 0
  ELSE (IF ss[lo] THEN 1 ELSE 0) + CountSig(ss, lo + 1, hi)

NextVB(ts, ss, cur) ==
  LET nh == Len(ts) - 1
  IN IF VBStart = -1 THEN "ACTIVE"
     ELSE IF VBStart = -2 THEN "FAILED"
     ELSE IF ((nh + 1) % VBPeriod) /= 0 THEN cur
     ELSE
       LET mtp == MTP(ts, nh)
       IN CASE cur = "DEFINED" ->
                 IF (IF Mut = "vb_strict_gt" THEN mtp > VBStart ELSE mtp >= VBStart)
                 THEN "STARTED" ELSE "DEFINED"
            [] cur = "STARTED" ->
                 LET cnt == CountSig(ss, nh - VBPeriod + 2, nh + 1)
                 IN IF Mut = "vb_timeout_before_lockin" THEN
                      IF mtp >= VBTimeout THEN "FAILED"
                      ELSE IF cnt >= VBThreshold THEN "LOCKED_IN"
                      ELSE "STARTED"
                    ELSE
                      IF cnt >= VBThreshold THEN "LOCKED_IN"
                      ELSE IF mtp >= VBTimeout THEN "FAILED"
                      ELSE "STARTED"
            [] cur = "LOCKED_IN" ->
                 IF Mut = "vb_ignore_minact" \/ (nh + 1) >= VBMinAct
                 THEN "ACTIVE" ELSE "LOCKED_IN"
            [] OTHER -> cur

PermRound(x) == IF Mut = "perm_no_round" THEN x ELSE Compact(x)

Permitted(h, oldB, newB) ==
  IF AllowMinDiff THEN TRUE
  ELSE IF (h % Interval) = 0 THEN
    LET maxT == PermRound(Min(PowLimit, (oldB * (TargetTimespan * 4)) \div TargetTimespan))
        minT == PermRound(Min(PowLimit, (oldB * (TargetTimespan \div 4)) \div TargetTimespan))
    IN IF Mut = "perm_no_upper" THEN newB >= minT
       ELSE IF Mut = "perm_no_lower" THEN newB <= maxT
       ELSE newB <= maxT /\ newB >= minT
  ELSE IF Mut = "perm_allow_nonretarget" THEN TRUE
  ELSE oldB = newB

PermProbes(nh, oldB, nb) ==
  LET p1 == Max(1, oldB \div 8)
      p2 == oldB * 5
      p3 == IF oldB < PowLimit THEN oldB + 1 ELSE Max(1, oldB - 1)
  IN <<Permitted(nh, oldB, nb),
       Permitted(nh, oldB, Compact(p1)),
       Permitted(nh, oldB, Compact(p2)),
       Permitted(nh, oldB, Compact(p3))>>

VBStatsOf(ss) ==
  LET h == Len(ss) - 1
      elapsed == 1 + (h % VBPeriod)
      cnt == CountSig(ss, h - (h % VBPeriod) + 1, h + 1)
      poss == (VBPeriod - VBThreshold) >= (elapsed - cnt)
  IN [period |-> VBPeriod, threshold |-> VBThreshold, elapsed |-> elapsed, count |-> cnt, possible |-> poss]

Init ==
  LET vbn == NextVB(<<0>>, <<FALSE>>, InitVB)
  IN /\ times = <<0>>
     /\ bits = <<Compact(InitBits)>>
     /\ sigs = <<FALSE>>
     /\ vbState = <<InitVB>>
     /\ vbNext = vbn
     /\ vbSince = 0
     /\ vbStats = VBStatsOf(<<FALSE>>)
     /\ depActiveAt = ((IF Mut = "deploy_active_at_self" THEN vbn ELSE InitVB) = "ACTIVE")
     /\ depActiveAfter = (vbn = "ACTIVE")
     /\ depActiveAfterPrev = (InitVB = "ACTIVE")
     /\ perm = <<TRUE, TRUE, TRUE, TRUE>>

Mine(dt, sig) ==
  /\ Len(times) - 1 < MaxH
  /\ LET h == Len(times) - 1
         nh == h + 1
         nt == times[Len(times)] + dt
         nb == NextWork(nt)
         ts == Append(times, nt)
         ss == Append(sigs, sig)
         nvbn == NextVB(ts, ss, vbNext)
     IN /\ times' = ts
        /\ bits' = Append(bits, nb)
        /\ sigs' = ss
        /\ vbState' = Append(vbState, vbNext)
        /\ vbNext' = nvbn
        /\ vbSince' = IF Mut = "vb_wrong_since" THEN nh
                      ELSE IF vbNext = vbState[Len(vbState)] THEN vbSince ELSE nh
        /\ vbStats' = VBStatsOf(ss)
        /\ depActiveAt' = ((IF Mut = "deploy_active_at_self" THEN nvbn ELSE vbNext) = "ACTIVE")
        /\ depActiveAfter' = (nvbn = "ACTIVE")
        /\ depActiveAfterPrev' = depActiveAfter
        /\ perm' = PermProbes(nh, bits[Len(bits)], nb)

Next ==
  \E dt \in TimeSteps :
    \E sig \in (IF UseSig THEN {FALSE, TRUE} ELSE {FALSE}) :
      Mine(dt, sig)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ Len(times) >= 1 /\ Len(times) <= MaxH + 1
  /\ Len(bits) = Len(times)
  /\ Len(sigs) = Len(times)
  /\ Len(vbState) = Len(times)
  /\ \A i \in 1..Len(bits) : bits[i] \in 0..PowLimit
  /\ \A i \in 1..Len(sigs) : sigs[i] \in BOOLEAN
  /\ \A i \in 1..Len(vbState) : vbState[i] \in VB!VBStates
  /\ vbNext \in VB!VBStates
  /\ vbSince \in 0..MaxH
  /\ vbStats.period = VBPeriod
  /\ vbStats.threshold = VBThreshold
  /\ vbStats.elapsed \in 1..VBPeriod
  /\ vbStats.count \in 0..VBPeriod
  /\ vbStats.possible \in BOOLEAN
  /\ depActiveAt \in BOOLEAN
  /\ depActiveAfter \in BOOLEAN
  /\ depActiveAfterPrev \in BOOLEAN
  /\ Len(perm) = 4
  /\ \A i \in 1..4 : perm[i] \in BOOLEAN
  /\ VB!AbsTypeOK

PermittedTransitionInv ==
  \A i \in 1..(Len(bits) - 1) : Permitted(i, bits[i], bits[i + 1])

NonRetargetStable ==
  ~AllowMinDiff =>
    \A i \in 1..(Len(bits) - 1) : (i % Interval) /= 0 => bits[i + 1] = bits[i]

NoRetargetStable ==
  (NoRetarget /\ ~AllowMinDiff) =>
    \A i \in 1..Len(bits) : bits[i] = Compact(InitBits)

MinDiffRule ==
  AllowMinDiff =>
    \A i \in 1..(Len(bits) - 1) :
      (i % Interval) /= 0 =>
        LET p == (i \div Interval) * Interval
        IN IF times[i + 1] > times[i] + 2 * TargetSpacing
           THEN bits[i + 1] = PowLimitBits
           ELSE bits[i + 1] = bits[p + 1]

RetargetBound ==
  ~NoRetarget =>
    \A i \in 1..(Len(bits) - 1) :
      (i % Interval) = 0 =>
        LET base == IF EnforceBIP94 THEN bits[i - Interval + 1] ELSE bits[i]
            maxT == Compact(Min(PowLimit, (base * (TargetTimespan * 4)) \div TargetTimespan))
            minT == Compact(Min(PowLimit, (base * (TargetTimespan \div 4)) \div TargetTimespan))
        IN bits[i + 1] >= minT /\ bits[i + 1] <= maxT

VBMonotonic ==
  /\ \A i \in 1..(Len(vbState) - 1) : VB!ValidVBTransition(vbState[i], vbState[i + 1])
  /\ VB!ValidVBTransition(vbState[Len(vbState)], vbNext)

VBPeriodConstant ==
  /\ \A i \in 1..Len(vbState) :
       \A j \in 1..Len(vbState) :
         ((i - 1) \div VBPeriod) = ((j - 1) \div VBPeriod) => vbState[i] = vbState[j]
  /\ ((Len(vbState) % VBPeriod) /= 0) => vbNext = vbState[Len(vbState)]

VBMinActRespected ==
  VBStart >= 0 =>
    /\ \A i \in 1..Len(vbState) : vbState[i] = "ACTIVE" => (i - 1) >= VBMinAct
    /\ vbNext = "ACTIVE" => Len(vbState) >= VBMinAct

VBAlwaysNever ==
  /\ (VBStart = -1) => (\A i \in 1..Len(vbState) : vbState[i] = "ACTIVE") /\ vbNext = "ACTIVE"
  /\ (VBStart = -2) => (\A i \in 1..Len(vbState) : vbState[i] = "FAILED") /\ vbNext = "FAILED"

VBSinceAligned ==
  (vbSince % VBPeriod) = 0 /\ vbSince <= Len(times) - 1

DeployActiveAtMatchesPrev ==
  /\ (Len(times) > 1) => (depActiveAt = depActiveAfterPrev)
  /\ depActiveAt = VB!AbsActiveAt(VBAbsState, VBParen, -1, InitVB = "ACTIVE", Len(times) - 1)
  /\ depActiveAfter = VB!AbsActiveAfter(VBAbsState, Len(times) - 1)

ComponentSteps == VB!AbsStepSpec

WNoRetargetUp == ~(\E i \in 1..(Len(bits) - 1) : bits[i + 1] > bits[i])
WNoRetargetDown == ~(\E i \in 1..(Len(bits) - 1) : bits[i + 1] < bits[i])
WNoActive == ~(vbState[Len(vbState)] = "ACTIVE")
WNoFailed == ~(vbState[Len(vbState)] = "FAILED")

====
