-------------------------- MODULE HeadersSyncPeer --------------------------
EXTENDS Integers, FiniteSets, Util

CONSTANTS TipH,
          Synced,
          WminH,
          NOut,
          Mut,
          UnconnOn

ASSUME /\ TipH \in 0..WminH
       /\ Synced \in BOOLEAN
       /\ WminH \in Nat /\ WminH >= 4
       /\ NOut \in 1..2
       /\ UnconnOn \in BOOLEAN

VARIABLES time, bestH, outSync, outArmed, outDisc, outProt, nSync, inSync, inArmed, inDisc, inRecentGH,
          inHsPhase, inHsBranch, inHsStart, inHsH, inRedlH, forkStored, ev

pvars == <<time, bestH, outSync, outArmed, outDisc, outProt, nSync, inSync, inArmed, inDisc, inRecentGH,
           inHsPhase, inHsBranch, inHsStart, inHsH, inRedlH, forkStored, ev>>

OutPeers == 1..NOut
LivePref == Cardinality({j \in OutPeers : ~outDisc[j]})
NoEv == [a |-> "init", p |-> 0, b |-> "H", s |-> 0]

PInit ==
    /\ time = 0
    /\ bestH = TipH
    /\ outSync = [i \in OutPeers |-> FALSE]
    /\ outArmed = [i \in OutPeers |-> FALSE]
    /\ outDisc = [i \in OutPeers |-> FALSE]
    /\ outProt = [i \in OutPeers |-> FALSE]
    /\ nSync = 0
    /\ inSync = FALSE
    /\ inArmed = FALSE
    /\ inDisc = FALSE
    /\ inRecentGH = FALSE
    /\ inHsPhase = "NONE"
    /\ inHsBranch = "H"
    /\ inHsStart = 0
    /\ inHsH = -1
    /\ inRedlH = 0
    /\ forkStored = FALSE
    /\ ev = NoEv

SendMsgsOut(i) ==
    /\ i \in OutPeers
    /\ ~outDisc[i]
    /\ IF ~outSync[i] /\ (nSync = 0 \/ Synced) THEN
           /\ outSync' = [outSync EXCEPT ![i] = TRUE]
           /\ outArmed' = [outArmed EXCEPT ![i] = (~Synced /\ time = 0)]
           /\ nSync' = nSync + 1
           /\ UNCHANGED <<outDisc, outProt>>
       ELSE IF outSync[i] /\ outArmed[i] /\ time = 1 /\ ~Synced /\ nSync = 1
               /\ (LivePref - 1 >= 1 \/ Mut = "no_pref_gate") THEN
           /\ outDisc' = [outDisc EXCEPT ![i] = TRUE]
           /\ outSync' = [outSync EXCEPT ![i] = FALSE]
           /\ outArmed' = [outArmed EXCEPT ![i] = FALSE]
           /\ outProt' = [outProt EXCEPT ![i] = FALSE]
           /\ nSync' = nSync - 1
       ELSE
           UNCHANGED <<outSync, outArmed, outDisc, outProt, nSync>>
    /\ ev' = [a |-> "sm_out", p |-> i, b |-> "H", s |-> 0]
    /\ UNCHANGED <<time, bestH, inSync, inArmed, inDisc, inRecentGH, inHsPhase, inHsBranch, inHsStart, inHsH, inRedlH, forkStored>>

OutSendTip(i) ==
    /\ i \in OutPeers
    /\ ~outDisc[i]
    /\ TipH >= 1
    /\ ~outProt[i]
    /\ IF ~Synced /\ TipH < WminH THEN
           IF Mut = "out_lowwork_nodisc" THEN
               UNCHANGED <<outSync, outArmed, outDisc, outProt, nSync>>
           ELSE
               /\ outDisc' = [outDisc EXCEPT ![i] = TRUE]
               /\ outSync' = [outSync EXCEPT ![i] = FALSE]
               /\ outArmed' = [outArmed EXCEPT ![i] = FALSE]
               /\ outProt' = [outProt EXCEPT ![i] = FALSE]
               /\ nSync' = IF outSync[i] THEN nSync - 1 ELSE nSync
       ELSE
           /\ outProt' = IF Mut = "out_protect_off" THEN outProt ELSE [outProt EXCEPT ![i] = TRUE]
           /\ UNCHANGED <<outSync, outArmed, outDisc, nSync>>
    /\ ev' = [a |-> "hdr_out_tip", p |-> i, b |-> "H", s |-> TipH]
    /\ UNCHANGED <<time, bestH, inSync, inArmed, inDisc, inRecentGH, inHsPhase, inHsBranch, inHsStart, inHsH, inRedlH, forkStored>>

SendMsgsIn ==
    /\ ~inDisc
    /\ IF ~inSync /\ (~inRecentGH \/ Mut = "no_gh_throttle") /\ (nSync = 0 \/ Synced) THEN
           /\ inSync' = TRUE
           /\ inArmed' = (~Synced /\ time = 0)
           /\ inRecentGH' = TRUE
           /\ nSync' = nSync + 1
           /\ UNCHANGED <<inDisc, inHsPhase, inHsBranch, inHsStart, inHsH, inRedlH>>
       ELSE IF ((inSync /\ inArmed /\ nSync = 1) \/ Mut = "inbound_timeout") /\ time = 1 /\ ~Synced /\ LivePref >= 1 THEN
           /\ inDisc' = TRUE
           /\ inSync' = FALSE
           /\ inArmed' = FALSE
           /\ nSync' = IF inSync THEN nSync - 1 ELSE nSync
           /\ inHsPhase' = "NONE"
           /\ inHsBranch' = "H"
           /\ inHsStart' = 0
           /\ inHsH' = -1
           /\ inRedlH' = 0
           /\ UNCHANGED inRecentGH
       ELSE
           UNCHANGED <<inSync, inArmed, inDisc, inRecentGH, nSync, inHsPhase, inHsBranch, inHsStart, inHsH, inRedlH>>
    /\ ev' = [a |-> "sm_in", p |-> 0, b |-> "H", s |-> 0]
    /\ UNCHANGED <<time, bestH, outSync, outArmed, outDisc, outProt, forkStored>>

InSendMain(s) ==
    /\ ~inDisc
    /\ s \in {0, 2, 4}
    /\ s + 2 <= WminH
    /\ (s <= bestH \/ (inHsPhase = "PRE" /\ inHsBranch = "H" /\ inHsH = s)
                   \/ (inHsPhase = "RE" /\ inHsBranch = "H" /\ inRedlH = s))
    /\ IF inHsPhase = "PRE" /\ inHsBranch = "H" /\ s = inHsH THEN
           LET nh == s + 2
           IN IF nh >= WminH THEN
                  /\ inHsPhase' = "RE"
                  /\ inHsH' = nh
                  /\ inRedlH' = inHsStart
                  /\ UNCHANGED <<bestH, inHsBranch, inHsStart, forkStored>>
              ELSE
                  /\ inHsH' = nh
                  /\ UNCHANGED <<bestH, inHsPhase, inHsBranch, inHsStart, inRedlH, forkStored>>
       ELSE IF inHsPhase = "RE" /\ inHsBranch = "H" /\ s = inRedlH THEN
           LET nh == s + 2
           IN IF nh >= WminH THEN
                  /\ bestH' = IF Mut = "no_redl_store" THEN bestH ELSE Max(bestH, nh)
                  /\ inHsPhase' = "NONE"
                  /\ inHsBranch' = "H"
                  /\ inHsStart' = 0
                  /\ inHsH' = -1
                  /\ inRedlH' = 0
                  /\ UNCHANGED forkStored
              ELSE
                  /\ inRedlH' = nh
                  /\ UNCHANGED <<bestH, inHsPhase, inHsBranch, inHsStart, inHsH, forkStored>>
       ELSE
           LET isAnc == (s + 2 <= bestH) /\ (Mut # "no_ancestor")
               lowWork == (s + 2 < WminH) /\ (Mut # "zero_antidos")
           IN IF ~isAnc /\ lowWork THEN
                  /\ inHsPhase' = "PRE"
                  /\ inHsBranch' = "H"
                  /\ inHsStart' = s
                  /\ inHsH' = s + 2
                  /\ inRedlH' = 0
                  /\ UNCHANGED <<bestH, forkStored>>
              ELSE
                  /\ bestH' = Max(bestH, s + 2)
                  /\ inHsPhase' = "NONE"
                  /\ inHsBranch' = "H"
                  /\ inHsStart' = 0
                  /\ inHsH' = -1
                  /\ inRedlH' = 0
                  /\ UNCHANGED forkStored
    /\ inRecentGH' = TRUE
    /\ ev' = [a |-> "hdr_h", p |-> 0, b |-> "H", s |-> s]
    /\ UNCHANGED <<time, outSync, outArmed, outDisc, outProt, nSync, inSync, inArmed, inDisc>>

InSendFork(s) ==
    /\ ~inDisc
    /\ inHsPhase # "RE"
    /\ s \in {0, 2}
    /\ (s = 0 \/ (inHsPhase = "PRE" /\ inHsBranch = "F" /\ inHsH = s))
    /\ IF inHsPhase = "PRE" /\ inHsBranch = "F" /\ s = inHsH THEN
           /\ inHsH' = s + 2
           /\ UNCHANGED <<inHsPhase, inHsBranch, inHsStart, inRedlH, forkStored>>
       ELSE IF Mut = "zero_antidos" THEN
           /\ forkStored' = TRUE
           /\ inHsPhase' = "NONE"
           /\ inHsBranch' = "H"
           /\ inHsStart' = 0
           /\ inHsH' = -1
           /\ inRedlH' = 0
       ELSE
           /\ inHsPhase' = "PRE"
           /\ inHsBranch' = "F"
           /\ inHsStart' = 0
           /\ inHsH' = 2
           /\ inRedlH' = 0
           /\ UNCHANGED forkStored
    /\ inRecentGH' = TRUE
    /\ ev' = [a |-> "hdr_f", p |-> 0, b |-> "F", s |-> s]
    /\ UNCHANGED <<time, bestH, outSync, outArmed, outDisc, outProt, nSync, inSync, inArmed, inDisc>>

InSendEmpty ==
    /\ ~inDisc
    /\ inHsPhase # "NONE"
    /\ IF Mut = "no_empty_reset" THEN
           UNCHANGED <<inHsPhase, inHsBranch, inHsStart, inHsH, inRedlH>>
       ELSE
           /\ inHsPhase' = "NONE"
           /\ inHsBranch' = "H"
           /\ inHsStart' = 0
           /\ inHsH' = -1
           /\ inRedlH' = 0
    /\ inRecentGH' = FALSE
    /\ ev' = [a |-> "hdr_empty", p |-> 0, b |-> "H", s |-> 0]
    /\ UNCHANGED <<time, bestH, outSync, outArmed, outDisc, outProt, nSync, inSync, inArmed, inDisc, forkStored>>

InSendUnconn(s) ==
    /\ UnconnOn
    /\ ~inDisc
    /\ inHsPhase = "NONE"
    /\ ~inRecentGH
    /\ s \in {2, 4}
    /\ s > bestH
    /\ s + 2 <= WminH
    /\ inRecentGH' = IF Mut = "unconn_no_gh" THEN inRecentGH ELSE TRUE
    /\ ev' = [a |-> "hdr_h", p |-> 0, b |-> "H", s |-> s]
    /\ UNCHANGED <<time, bestH, outSync, outArmed, outDisc, outProt, nSync, inSync, inArmed, inDisc,
                    inHsPhase, inHsBranch, inHsStart, inHsH, inRedlH, forkStored>>

AdvancePastTimeout ==
    /\ time = 0
    /\ time' = 1
    /\ inRecentGH' = FALSE
    /\ ev' = [a |-> "tick", p |-> 0, b |-> "H", s |-> 0]
    /\ UNCHANGED <<bestH, outSync, outArmed, outDisc, outProt, nSync, inSync, inArmed, inDisc,
                    inHsPhase, inHsBranch, inHsStart, inHsH, inRedlH, forkStored>>

PNext ==
    \/ \E i \in OutPeers : SendMsgsOut(i) \/ OutSendTip(i)
    \/ SendMsgsIn
    \/ \E s \in {0, 2, 4} : InSendMain(s)
    \/ \E s \in {0, 2} : InSendFork(s)
    \/ InSendEmpty
    \/ \E s \in {2, 4} : InSendUnconn(s)
    \/ AdvancePastTimeout

PSpec == PInit /\ [][PNext]_pvars

PTypeOK ==
    /\ time \in 0..1
    /\ bestH \in TipH..WminH
    /\ outSync \in [OutPeers -> BOOLEAN]
    /\ outArmed \in [OutPeers -> BOOLEAN]
    /\ outDisc \in [OutPeers -> BOOLEAN]
    /\ outProt \in [OutPeers -> BOOLEAN]
    /\ nSync \in 0..(NOut + 1)
    /\ inSync \in BOOLEAN
    /\ inArmed \in BOOLEAN
    /\ inDisc \in BOOLEAN
    /\ inRecentGH \in BOOLEAN
    /\ inHsPhase \in {"NONE", "PRE", "RE"}
    /\ inHsBranch \in {"H", "F"}
    /\ inHsStart \in 0..WminH
    /\ inHsH \in -1..WminH
    /\ inRedlH \in 0..WminH
    /\ forkStored \in BOOLEAN

PNoForkStored == ~forkStored
PSyncedNeverRedl == inHsPhase # "RE"
PNoInboundBypassAfterTimeout ==
    ~(time = 1 /\ ~inDisc /\ ~inSync /\ inHsPhase = "RE" /\ inRedlH > inHsStart)
PNoOutTimeout ==
    \A i \in OutPeers : ~outDisc[i]
PNoStaleRedlAfterDisconnect ==
    inDisc => inHsPhase = "NONE"
PSyncCountConsistent ==
    nSync = Cardinality({i \in OutPeers : outSync[i]}) + (IF inSync THEN 1 ELSE 0)
=============================================================================
