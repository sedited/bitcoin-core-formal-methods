---- MODULE MCClusterMempoolTrucMax ----
EXTENDS ClusterMempool

TxsMC == 1..4
InMC == [t \in 1..4 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"o1"} [] t = 3 -> {"g2"} [] t = 4 -> {"g2"}]
OutMC == [t \in 1..4 |-> {CASE t = 1 -> "o1" [] t = 2 -> "o2" [] t = 3 -> "o3" [] t = 4 -> "o4"}]
GenesisMC == {"g1", "g2"}
BlocksMC == 0..1
ParMC == [b \in 0..1 |-> CASE b = 0 -> -1 [] b = 1 -> 0]
BTxMC == [b \in 0..1 |-> CASE b = 0 -> <<>> [] b = 1 -> <<1>>]
PackagesMC == {<<1, 2>>}
FeeLTM == [t \in 1..4 |-> CASE t = 1 -> 1 [] t = 2 -> 1 [] t = 3 -> 17 [] t = 4 -> 17]
SizeLTM == [t \in 1..4 |-> CASE t = 3 -> 17 [] t = 4 -> 17 [] OTHER -> 1]
TrucLTM == {1, 2, 3}
DustLTM == {}

RankLTM == [t \in 1..4 |-> CASE t = 1 -> 2 [] t = 2 -> 1 [] t = 3 -> 3 [] t = 4 -> 4]
====
