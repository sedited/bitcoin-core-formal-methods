---- MODULE MCClusterMempoolBip68Drop ----
EXTENDS ClusterMempool

TxsMC == 1..2
InMC == [t \in 1..2 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"o1"}]
OutMC == [t \in 1..2 |-> {CASE t = 1 -> "o1" [] t = 2 -> "o2"}]
GenesisMC == {"g1"}
BlocksMC == 0..3
ParMC == [b \in 0..3 |-> CASE b = 0 -> -1 [] b = 1 -> 0 [] b = 2 -> 1 [] b = 3 -> 0]
BTxMC == [b \in 0..3 |-> CASE b = 0 -> <<>> [] b = 1 -> <<1>> [] b = 2 -> <<>> [] b = 3 -> <<1>>]
PackagesMC == {}
FeeLBD == [t \in 1..2 |-> 1]
SizeLBD == [t \in 1..2 |-> 1]
TrucLBD == {}
DustLBD == {}
RankLBD == [t \in 1..2 |-> CASE t = 1 -> 2 [] t = 2 -> 1]
====
