---- MODULE MCClusterMempoolReorgCb ----
EXTENDS ClusterMempool

TxsMC == 1..4
InMC == [t \in 1..4 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"o1"} [] t = 3 -> {"g6"} [] t = 4 -> {"g7"}]
OutMC == [t \in 1..4 |-> {CASE t = 1 -> "o1" [] t = 2 -> "o2" [] t = 3 -> "o3" [] t = 4 -> "o4"}]
GenesisMC == {"g1", "g6", "g7"}
BlocksMC == 0..2
ParMC == [b \in 0..2 |-> CASE b = 0 -> -1 [] b = 1 -> 0 [] b = 2 -> 0]
BTxMC == [b \in 0..2 |-> CASE b = 0 -> <<>> [] b = 1 -> <<1>> [] b = 2 -> <<1>>]
PackagesMC == {}
FeeLRC == [t \in 1..4 |-> 1]
SizeLRC == [t \in 1..4 |-> 1]
TrucLRC == {}
DustLRC == {}
RankLRC == [t \in 1..4 |-> CASE t = 1 -> 4 [] t = 2 -> 1 [] t = 3 -> 2 [] t = 4 -> 3]
====
