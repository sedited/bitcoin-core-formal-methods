------------------------- MODULE MCClusterMempoolFee -------------------------
EXTENDS ClusterMempool

TxsMC == 1..6
InMC == [t \in 1..6 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"g1"} [] t = 3 -> {"g1"} [] t = 4 -> {"o1"}
                          [] t = 5 -> {"g2"} [] t = 6 -> {"o5"}]
OutMC == [t \in 1..6 |-> {CASE t = 1 -> "o1" [] t = 2 -> "o2" [] t = 3 -> "o3" [] t = 4 -> "o4" [] t = 5 -> "o5"
                           [] t = 6 -> "o6"}]
GenesisMC == {"g1", "g2"}
BlocksMC == 0..2
ParMC == [b \in 0..2 |-> CASE b = 0 -> -1 [] b = 1 -> 0 [] b = 2 -> 0]
BTxMC == [b \in 0..2 |-> CASE b = 0 -> <<>> [] b = 1 -> <<1>> [] b = 2 -> <<5>>]
PackagesMC == {<<5, 6>>, <<1, 4>>}
FeeLF == [t \in 1..6 |-> CASE t = 1 -> 1 [] t = 2 -> 3 [] t = 3 -> 3 [] t = 4 -> 3 [] t = 5 -> 0 [] t = 6 -> 2]
SizeLF == [t \in 1..6 |-> CASE t = 2 -> 2 [] OTHER -> 1]
TrucLF == {}
DustLF == {}
RankLF == [t \in 1..6 |-> CASE t = 1 -> 6 [] t = 2 -> 5 [] t = 3 -> 1 [] t = 4 -> 4 [] t = 5 -> 3 [] t = 6 -> 2]
=============================================================================
