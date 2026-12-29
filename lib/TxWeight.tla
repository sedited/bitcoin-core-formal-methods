------------------------------ MODULE TxWeight ------------------------------
EXTENDS Naturals

CompactSizeLen(n) == IF n < 253 THEN 1 ELSE IF n <= 65535 THEN 3 ELSE 5

TxBaseBytes(nin, nout, spk) ==
    8 + CompactSizeLen(nin) + 41 * nin + CompactSizeLen(nout) + (8 + CompactSizeLen(spk) + spk) * nout

TxWeightOf(nin, nout, spk, wit) ==
    4 * TxBaseBytes(nin, nout, spk) + (IF wit = 0 THEN 0 ELSE 2 + wit)

OrphanLatScore(nin) == 1 + nin \div 10

=============================================================================
