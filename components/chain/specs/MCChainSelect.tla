--------------------------- MODULE MCChainSelect ---------------------------
EXTENDS ChainSelect

ParA == [b \in 0..5 |-> CASE b = 0 -> -1 [] b = 1 -> 0 [] b = 2 -> 1 [] b = 3 -> 0 [] b = 4 -> 3 [] b = 5 -> 4]
WA == [b \in 0..5 |-> 1]

ParB == [b \in 0..4 |-> CASE b = 0 -> -1 [] b = 4 -> 0 [] OTHER -> b - 1]
WB == [b \in 0..4 |-> IF b = 4 THEN 4 ELSE 1]

ParC == [b \in 0..5 |-> CASE b = 0 -> -1 [] b = 4 -> 0 [] b = 5 -> 4 [] OTHER -> b - 1]
WC == [b \in 0..5 |-> 1]

ParD == [b \in 0..7 |-> CASE b = 0 -> -1 [] b = 4 -> 0 [] b = 7 -> 1 [] OTHER -> b - 1]
WD == [b \in 0..7 |-> 1]

ParE == [b \in 0..5 |-> CASE b = 0 -> -1 [] b = 3 -> 0 [] b = 4 -> 3 [] b = 5 -> 2 [] OTHER -> b - 1]
WE == [b \in 0..5 |-> CASE b = 3 -> 2 [] b = 5 -> 2 [] OTHER -> 1]

ParF == [b \in 0..6 |-> CASE b = 0 -> -1 [] b = 4 -> 0 [] b = 6 -> 1 [] OTHER -> b - 1]
WF == [b \in 0..6 |-> CASE b = 4 -> 2 [] b = 6 -> 2 [] OTHER -> 1]

ParH == [b \in 0..2 |-> CASE b = 0 -> -1 [] b = 1 -> 0 [] b = 2 -> 0]
WH == [b \in 0..2 |-> 1]

ParJ == [b \in 0..2 |-> b - 1]
WJ == [b \in 0..2 |-> 1]

ParS == [b \in 0..6 |-> CASE b = 0 -> -1 [] b = 1 -> 0 [] b = 2 -> 1 [] b = 3 -> 2 [] b = 4 -> 0 [] b = 5 -> 4 [] b = 6 -> 5]
WS == [b \in 0..6 |-> 1]
=============================================================================
