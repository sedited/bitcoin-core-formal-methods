------------------------------ MODULE MCDust ------------------------------
EXTENDS ClusterMempool

TxsMC == 1..3
InMC == [t \in 1..3 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"o1", "u1", "g2"} [] t = 3 -> {"o1"}]
OutMC == [t \in 1..3 |-> CASE t = 1 -> {"o1", "u1"} [] t = 2 -> {"o2"} [] t = 3 -> {"o3"}]
GenesisMC == {"g1", "g2"}
BlocksMC == 0..2
ParMC == [b \in 0..2 |-> IF b = 0 THEN -1 ELSE 0]
BTxMC == [b \in 0..2 |-> CASE b = 1 -> <<1, 3>> [] OTHER -> <<>>]
PackagesMC == {<<1, 2>>, <<1, 3>>}
FeeDust == [t \in 1..3 |-> CASE t = 1 -> 0 [] OTHER -> 3]
SizeDust == [t \in 1..3 |-> 1]
TrucDust == {}
DustDust == {"u1"}
RankDust == [t \in 1..3 |-> t]
=============================================================================
