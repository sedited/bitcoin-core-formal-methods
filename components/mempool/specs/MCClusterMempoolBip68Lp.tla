---- MODULE MCClusterMempoolBip68Lp ----
EXTENDS ClusterMempool

TxsMC == 1..1
InMC == [t \in 1..1 |-> CASE t = 1 -> {"g5"}]
OutMC == [t \in 1..1 |-> {CASE t = 1 -> "o1"}]
GenesisMC == {"g5"}
BlocksMC == 0..1
ParMC == [b \in 0..1 |-> CASE b = 0 -> -1 [] b = 1 -> 0]
BTxMC == [b \in 0..1 |-> CASE b = 0 -> <<>> [] b = 1 -> <<>>]
PackagesMC == {}
FeeLBL == [t \in 1..1 |-> 1]
SizeLBL == [t \in 1..1 |-> 1]
TrucLBL == {}
DustLBL == {}
RankLBL == [t \in 1..1 |-> 1]
====
