------------------------------ MODULE MCReindex ------------------------------
EXTENDS Reindex

ParT == [b \in 0..5 |-> CASE b = 0 -> -1 [] b = 4 -> 1 [] b = 5 -> 0 [] OTHER -> b - 1]
WT == [b \in 0..5 |-> 1]

LIn == << <<Rec(0), Rec(1), Rec(2)>>, <<Rec(3), Rec(4)>> >>
LOoo == << <<Rec(0), Rec(3), Rec(4)>>, <<Rec(2), Rec(1)>> >>
LDup == << <<Rec(0), Mut(2), Junk, Rec(1)>>, <<Rec(2), Rec(3), Rec(2)>> >>
LBad == << <<Rec(0), Rec(1), Rec(3)>>, <<Rec(2), Rec(4)>> >>
LBadDesc == << <<Rec(0), Rec(1), Mut(2)>>, <<Rec(3), Rec(2)>> >>
LGen == << <<Mut(0), Rec(1), Rec(2)>>, <<Rec(3), Rec(4)>> >>
LGen2 == << <<Mut(0), Rec(1), Rec(0)>>, <<Rec(2), Rec(3)>> >>
LQueue == << <<Rec(0), Mut(2), Rec(3), Rec(1)>>, <<Rec(4)>> >>
L3 == << <<Rec(0), Rec(4), Junk>>, <<Rec(2), Mut(1)>>, <<Rec(1), Rec(3)>> >>
LScan == << <<Rec(0), Rec(1), Rec(2)>>, <<Rec(3)>> >>
LOver == << <<Rec(0), Junk, Rec(1), Rec(2)>>, <<Rec(3), Rec(4)>> >>
LNone == << >>
LNoGen == << <<>>, <<Rec(1), Rec(2)>> >>

ENone == << >>
EFrom1 == <<Rec(1), Rec(2)>>
EFrom0 == <<Rec(0), Rec(1), Rec(2)>>

Restart_none == TRUE /\ Restart("none")
Restart_chainstate == TRUE /\ Restart("chainstate")
Restart_reindex == TRUE /\ Restart("reindex")
SubmitBlock_0 == TRUE /\ SubmitBlock(0)
SubmitBlock_1 == TRUE /\ SubmitBlock(1)
SubmitBlock_2 == TRUE /\ SubmitBlock(2)
SubmitBlock_3 == TRUE /\ SubmitBlock(3)
SubmitBlock_4 == TRUE /\ SubmitBlock(4)
SubmitBlock_5 == TRUE /\ SubmitBlock(5)
LinkNext ==
    \/ Scan \/ Post \/ Queue \/ EndScan \/ Load \/ LPost \/ LoadFF \/ Final
    \/ Wake \/ PeerABC \/ Stop \/ Down \/ Crash
    \/ SubmitBlock_0 \/ SubmitBlock_1 \/ SubmitBlock_2 \/ SubmitBlock_3 \/ SubmitBlock_4 \/ SubmitBlock_5
    \/ \E x \in Blocks, k \in Faults : SubmitFail(x, k)
    \/ Restart_none \/ Restart_chainstate \/ Restart_reindex
    \/ \E m \in Restarts, f \in Files : RestartCorrupt(m, f)
LinkSpec == Init /\ [][LinkNext]_vars
=============================================================================
