------------------------- MODULE MCClusterMempool3 -------------------------
EXTENDS ClusterMempool

TxsMC == 1..4
InMC == [t \in 1..4 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"p1"} [] t = 3 -> {"p2"} [] t = 4 -> {"c1"}]
OutMC == [t \in 1..4 |-> CASE t = 1 -> {"p1", "p2"} [] t = 2 -> {"c1"} [] t = 3 -> {"c2"} [] t = 4 -> {"d1"}]
GenesisMC == {"g1"}
BlocksMC == 0..1
ParMC == [b \in 0..1 |-> IF b = 0 THEN -1 ELSE 0]
BTxMC == [b \in 0..1 |-> IF b = 0 THEN <<>> ELSE <<1, 2, 3>>]
PackagesMC == {}
FeeMC == [t \in 1..4 |-> CASE t = 1 -> 0 [] t = 2 -> 1 [] t = 3 -> 3 [] t = 4 -> 1]
SizeMC == [t \in 1..4 |-> 1]
TrucMC == {1, 2, 3}
DustMC == {}
RankMC == [t \in 1..4 |-> t]
=============================================================================
