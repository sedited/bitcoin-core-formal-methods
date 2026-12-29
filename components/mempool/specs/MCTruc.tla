------------------------------ MODULE MCTruc ------------------------------
EXTENDS ClusterMempool

TxsMC == 1..6
InMC == [t \in 1..6 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"o1"} [] t = 3 -> {"p1"} [] t = 4 -> {"o1"}
                          [] t = 5 -> {"o2"} [] t = 6 -> {"p1"}]
OutMC == [t \in 1..6 |-> CASE t = 1 -> {"o1", "p1"} [] t = 2 -> {"o2"} [] t = 3 -> {"o3"} [] t = 4 -> {"o4"}
                          [] t = 5 -> {"o5"} [] t = 6 -> {"o6"}]
GenesisMC == {"g1"}
BlocksMC == 0..1
ParMC == [b \in 0..1 |-> IF b = 0 THEN -1 ELSE 0]
BTxMC == [b \in 0..1 |-> IF b = 0 THEN <<>> ELSE <<1, 2>>]
PackagesMC == {<<1, 2>>}
FeeTruc == [t \in 1..6 |-> CASE t = 1 -> 1 [] t = 2 -> 1 [] t = 3 -> 3 [] t = 4 -> 3 [] t = 5 -> 2 [] t = 6 -> 3]
SizeTruc == [t \in 1..6 |-> IF t = 4 THEN 2 ELSE 1]
TrucTruc == {1, 2, 3, 4, 5}
DustTruc == {}
RankTruc == [t \in 1..6 |-> t]
=============================================================================
