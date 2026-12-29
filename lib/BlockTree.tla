----------------------------- MODULE BlockTree -----------------------------
EXTENDS Integers

CONSTANTS N, Par, W

NoBlock == -1

RECURSIVE AncR(_)
AncR(b) == IF b = 0 THEN {0} ELSE {b} \cup AncR(Par[b])

RECURSIVE HR(_)
HR(b) == IF b = 0 THEN 0 ELSE 1 + HR(Par[b])

RECURSIVE CWR(_)
CWR(b) == IF b = 0 THEN W[0] ELSE W[b] + CWR(Par[b])

AOS == [b \in 0..(N - 1) |-> AncR(b)]
Height == [b \in 0..(N - 1) |-> HR(b)]
CW == [b \in 0..(N - 1) |-> CWR(b)]

Desc(S, b) == {c \in S : b \in AOS[c] /\ c # b}

Fork(t, m) == CHOOSE f \in AOS[t] \cap AOS[m] : \A g \in AOS[t] \cap AOS[m] : Height[g] <= Height[f]

=============================================================================
