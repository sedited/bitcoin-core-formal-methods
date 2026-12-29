------------------------------ MODULE MCTrim ------------------------------
EXTENDS ClusterMempool

TxsMC == 1..6
InMC == [t \in 1..6 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"g2"} [] t = 3 -> {"g3"} [] t = 4 -> {"g3"}
                          [] t = 5 -> {"g4"} [] t = 6 -> {"o5"}]
OutMC == [t \in 1..6 |-> {CASE t = 1 -> "o1" [] t = 2 -> "o2" [] t = 3 -> "o3" [] t = 4 -> "o4" [] t = 5 -> "o5"
                           [] t = 6 -> "o6"}]
GenesisMC == {"g1", "g2", "g3", "g4"}
BlocksMC == 0..1
ParMC == [b \in 0..1 |-> IF b = 0 THEN -1 ELSE 0]
BTxMC == [b \in 0..1 |-> IF b = 0 THEN <<>> ELSE <<1>>]
PackagesMC == {<<5, 6>>}
FeeTrim == [t \in 1..6 |-> CASE t = 1 -> 3 [] t = 2 -> 2 [] t = 3 -> 1 [] t = 4 -> 1 [] t = 5 -> 0 [] t = 6 -> 3]
SizeTrim == [t \in 1..6 |-> IF t = 4 THEN 2 ELSE 1]
TrucTrim == {}
DustTrim == {}
RankTrim == [t \in 1..6 |-> t]
=============================================================================
