-------------------------- MODULE CoinsCacheFlags --------------------------

FreshOnAdd(present, dirty, fresh, po) ==
  IF po THEN present /\ fresh
  ELSE ~present \/ ~dirty \/ fresh

Spend(fresh) ==
  IF fresh THEN [erase |-> TRUE, d |-> FALSE, f |-> FALSE]
  ELSE [erase |-> FALSE, d |-> TRUE, f |-> FALSE]

Merge(cIn, cD, cF, cSpent, pIn, pF, pSpent) ==
  IF ~cIn \/ ~cD THEN [act |-> "noop", d |-> FALSE, f |-> FALSE]
  ELSE IF ~pIn THEN
         IF cF /\ cSpent THEN [act |-> "noop", d |-> FALSE, f |-> FALSE]
         ELSE [act |-> "insert", d |-> TRUE, f |-> cF]
  ELSE IF cF /\ ~pSpent THEN [act |-> "err_fresh", d |-> FALSE, f |-> FALSE]
  ELSE IF pF /\ cSpent THEN [act |-> "erase", d |-> FALSE, f |-> FALSE]
  ELSE [act |-> "overwrite", d |-> TRUE, f |-> pF]

SyncClean(present, spent) ==
  IF ~present \/ spent THEN [erase |-> TRUE, d |-> FALSE, f |-> FALSE]
  ELSE [erase |-> FALSE, d |-> FALSE, f |-> FALSE]

UncacheOk(present, dirty, fresh) == present /\ ~dirty /\ ~fresh

=============================================================================
