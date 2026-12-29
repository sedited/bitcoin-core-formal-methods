-------------------------------- MODULE Util --------------------------------
EXTENDS Integers, Sequences

Min(a, b) == IF a <= b THEN a ELSE b

Max(a, b) == IF a >= b THEN a ELSE b

Range(s) == {s[i] : i \in DOMAIN s}

B2I(b) == IF b THEN 1 ELSE 0

Flag(b, e) == IF b THEN {e} ELSE {}

Remove(s, x) == SelectSeq(s, LAMBDA y : y /= x)

RemoveAt(s, i) == SubSeq(s, 1, i - 1) \o SubSeq(s, i + 1, Len(s))

RECURSIVE SumOf(_, _)
SumOf(S, f) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE y \in S : TRUE
         IN f[x] + SumOf(S \ {x}, f)

MaxOf(S) == CHOOSE x \in S : \A y \in S : y <= x

MaxOr0(S) == IF S = {} THEN 0 ELSE MaxOf(S)

=============================================================================
