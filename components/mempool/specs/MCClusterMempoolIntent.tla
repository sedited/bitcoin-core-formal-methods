---- MODULE MCClusterMempoolIntent ----
EXTENDS ClusterMempool

TxsMC == 1..4
InMC == [t \in 1..4 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"o1", "u1"} [] t = 3 -> {"o1"} [] t = 4 -> {"o1", "u1"}]
OutMC == [t \in 1..4 |-> CASE t = 1 -> {"o1", "u1"} [] t = 2 -> {"o2"} [] t = 3 -> {"o3"} [] t = 4 -> {"o4"}]
GenesisMC == {"g1"}
BlocksMC == 0..2
ParMC == [b \in 0..2 |-> CASE b = 0 -> -1 [] b = 1 -> 0 [] b = 2 -> 0]
BTxMC == [b \in 0..2 |-> CASE b = 0 -> <<>> [] b = 1 -> <<1, 2>> [] b = 2 -> <<>>]
PackagesMC == {<<1, 2>>, <<1, 3>>, <<1, 4>>}
FeeLI == [t \in 1..4 |-> CASE t = 1 -> 0 [] t = 2 -> 3 [] t = 3 -> 4 [] t = 4 -> 2]
SizeLI == [t \in 1..4 |-> 1]
TrucLI == {1, 2, 3, 4}
DustLI == {"u1"}
RankLI == [t \in 1..4 |-> CASE t = 1 -> 2 [] t = 2 -> 1 [] t = 3 -> 4 [] t = 4 -> 3]
====
