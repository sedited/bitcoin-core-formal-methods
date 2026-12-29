---- MODULE MCClusterMempoolDeepInv ----
EXTENDS ClusterMempool

TxsMC == 1..2
InMC == [t \in 1..2 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"o1"}]
OutMC == [t \in 1..2 |-> {CASE t = 1 -> "o1" [] t = 2 -> "o2"}]
GenesisMC == {"g1"}
BlocksMC == 0..1
ParMC == [b \in 0..1 |-> CASE b = 0 -> -1 [] b = 1 -> 0]
BTxMC == [b \in 0..1 |-> CASE b = 0 -> <<>> [] b = 1 -> <<1>>]
PackagesMC == {<<1, 2>>}
FeeLDI == [t \in 1..2 |-> CASE t = 1 -> 0 [] t = 2 -> 1]
SizeLDI == [t \in 1..2 |-> 1]
TrucLDI == {}
DustLDI == {}
RankLDI == [t \in 1..2 |-> CASE t = 1 -> 2 [] t = 2 -> 1]
====
