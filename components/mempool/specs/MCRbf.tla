------------------------------ MODULE MCRbf ------------------------------
EXTENDS ClusterMempool

TxsMC == 1..7
InMC == [t \in 1..7 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"g1"} [] t = 3 -> {"g1"} [] t = 4 -> {"o1"}
                          [] t = 5 -> {"g1"} [] t = 6 -> {"g1", "g2"} [] t = 7 -> {"g2"}]
OutMC == [t \in 1..7 |-> {CASE t = 1 -> "o1" [] t = 2 -> "o2" [] t = 3 -> "o3" [] t = 4 -> "o4" [] t = 5 -> "o5"
                           [] t = 6 -> "o6" [] t = 7 -> "o7"}]
GenesisMC == {"g1", "g2"}
BlocksMC == 0..1
ParMC == [b \in 0..1 |-> IF b = 0 THEN -1 ELSE 0]
BTxMC == [b \in 0..1 |-> IF b = 0 THEN <<>> ELSE <<1>>]
PackagesMC == {<<1, 4>>}
FeeRbf == [t \in 1..7 |-> CASE t = 1 -> 1 [] t = 2 -> 3 [] t = 3 -> 3 [] t = 4 -> 3 [] t = 5 -> 4 [] t = 6 -> 4 [] t = 7 -> 1]
SizeRbf == [t \in 1..7 |-> CASE t = 2 -> 2 [] t = 5 -> 3 [] OTHER -> 1]
TrucRbf == {}
DustRbf == {}
RankRbf == [t \in 1..7 |-> t]
=============================================================================
