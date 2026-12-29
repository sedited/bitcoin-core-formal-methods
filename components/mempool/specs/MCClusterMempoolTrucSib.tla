---- MODULE MCClusterMempoolTrucSib ----
EXTENDS ClusterMempool

TxsMC == 1..4
InMC == [t \in 1..4 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"o1"} [] t = 3 -> {"p1"} [] t = 4 -> {"q1"}]
OutMC == [t \in 1..4 |-> CASE t = 1 -> {"o1", "p1", "q1"} [] t = 2 -> {"o2"} [] t = 3 -> {"o3"} [] t = 4 -> {"o4"}]
GenesisMC == {"g1"}
BlocksMC == 0..1
ParMC == [b \in 0..1 |-> CASE b = 0 -> -1 [] b = 1 -> 0]
BTxMC == [b \in 0..1 |-> CASE b = 0 -> <<>> [] b = 1 -> <<1>>]
PackagesMC == {}
FeeLTS == [t \in 1..4 |-> CASE t = 1 -> 1 [] t = 2 -> 1 [] t = 3 -> 3 [] t = 4 -> 5]
SizeLTS == [t \in 1..4 |-> 1]
TrucLTS == {1, 2, 3, 4}
DustLTS == {}
RankLTS == [t \in 1..4 |-> CASE t = 1 -> 2 [] t = 2 -> 4 [] t = 3 -> 1 [] t = 4 -> 3]
====
