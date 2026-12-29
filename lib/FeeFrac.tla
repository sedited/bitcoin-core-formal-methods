------------------------------ MODULE FeeFrac ------------------------------
EXTENDS Integers

FRGt(f1, s1, f2, s2) == f1 * s2 > f2 * s1
FRLt(f1, s1, f2, s2) == f1 * s2 < f2 * s1
FREq(f1, s1, f2, s2) == f1 * s2 = f2 * s1
FRGe(f1, s1, f2, s2) == f1 * s2 >= f2 * s1

RECURSIVE FRCmp(_, _, _, _)
FRCmp(f1, s1, f2, s2) ==
    LET q1 == f1 \div s1
        q2 == f2 \div s2
        r1 == f1 % s1
        r2 == f2 % s2
    IN IF q1 # q2 THEN (IF q1 > q2 THEN 1 ELSE -1)
       ELSE IF r1 = 0 \/ r2 = 0 THEN (IF r1 = r2 THEN 0 ELSE IF r1 = 0 THEN -1 ELSE 1)
       ELSE FRCmp(s2, r2, s1, r1)

=============================================================================
