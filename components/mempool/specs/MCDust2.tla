------------------------------ MODULE MCDust2 ------------------------------
EXTENDS ClusterMempool

TxsMC == 1..4
InMC == [t \in 1..4 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"o1", "u1", "g2"} [] t = 3 -> {"o1"} [] t = 4 -> {"g2"}]
OutMC == [t \in 1..4 |-> CASE t = 1 -> {"o1", "u1"} [] t = 2 -> {"o2"} [] t = 3 -> {"o3"} [] t = 4 -> {"o4"}]
GenesisMC == {"g1", "g2"}
BlocksMC == 0..1
ParMC == [b \in 0..1 |-> IF b = 0 THEN -1 ELSE 0]
BTxMC == [b \in 0..1 |-> IF b = 0 THEN <<>> ELSE <<4>>]
PackagesMC == {<<1, 2>>}
FeeDust2 == [t \in 1..4 |-> CASE t = 1 -> 0 [] t = 4 -> 4 [] OTHER -> 3]
SizeDust2 == [t \in 1..4 |-> 1]
TrucDust2 == {}
DustDust2 == {"u1"}
RankDust2 == [t \in 1..4 |-> t]
=============================================================================
