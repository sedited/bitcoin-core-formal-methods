------------------------- MODULE MCClusterMempool -------------------------
EXTENDS ClusterMempool

TxsMC == 1..6
InMC == [t \in 1..6 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"o1"} [] t = 3 -> {"g1"}
                          [] t = 4 -> {"o2", "g2"} [] t = 5 -> {"g2"} [] t = 6 -> {"o1"}]
OutMC == [t \in 1..6 |-> {CASE t = 1 -> "o1" [] t = 2 -> "o2" [] t = 3 -> "o3"
                           [] t = 4 -> "o4" [] t = 5 -> "o5" [] t = 6 -> "o6"}]
GenesisMC == {"g1", "g2"}
BlocksMC == 0..4
ParMC == [b \in 0..4 |-> CASE b = 0 -> -1 [] b = 1 -> 0 [] b = 2 -> 1 [] b = 3 -> 0 [] b = 4 -> 3]
BTxMC == [b \in 0..4 |-> CASE b = 0 -> <<>> [] b = 1 -> <<1>> [] b = 2 -> <<2>> [] b = 3 -> <<3>> [] b = 4 -> <<5>>]
PackagesMC == {<<1, 6>>, <<2, 4>>}
FeeMC == [t \in 1..6 |-> 1]
SizeMC == [t \in 1..6 |-> 1]
TrucMC == {}
DustMC == {}
RankMC == [t \in 1..6 |-> t]
FeeLK == [t \in 1..6 |-> CASE t = 1 -> 2 [] t = 2 -> 3 [] t = 3 -> 5 [] t = 4 -> 4 [] t = 5 -> 1 [] t = 6 -> 6]
SizeLK == [t \in 1..6 |-> 1]
TrucLK == {}
DustLK == {}
RankLK == [t \in 1..6 |-> CASE t = 1 -> 5 [] t = 2 -> 3 [] t = 3 -> 6 [] t = 4 -> 2 [] t = 5 -> 4 [] t = 6 -> 1]
=============================================================================
