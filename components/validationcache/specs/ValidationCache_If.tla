---- MODULE ValidationCache_If ----
EXTENDS Naturals, FiniteSets

CONSTANTS Txs, Sigs, Epochs

VARIABLES absScriptCache, absSigCache, absEpoch

absVars == <<absScriptCache, absSigCache, absEpoch>>

CacheStates == {"absent", "kept", "disc"}

CacheStore(cur, refresh) ==
  IF cur = "absent" THEN "kept"
  ELSE IF refresh THEN "kept"
  ELSE cur

CacheConsume(cur, doErase) ==
  IF cur = "absent" THEN "absent"
  ELSE IF doErase THEN "disc"
  ELSE cur

CachePresent(cur) == cur # "absent"

AbsInit ==
  /\ absScriptCache = [k \in Txs \X Epochs |-> "absent"]
  /\ absSigCache = [s \in Sigs |-> "absent"]
  /\ absEpoch \in Epochs

AbsTypeOK ==
  /\ absScriptCache \in [Txs \X Epochs -> CacheStates]
  /\ absSigCache \in [Sigs -> CacheStates]
  /\ absEpoch \in Epochs

AbsPopulate ==
  /\ \A k \in Txs \X Epochs :
       absScriptCache'[k] = absScriptCache[k] \/ absScriptCache'[k] = "kept"
  /\ \A s \in Sigs :
       absSigCache'[s] = absSigCache[s] \/ absSigCache'[s] = "kept"
  /\ UNCHANGED absEpoch

AbsConsume ==
  /\ \A k \in Txs \X Epochs :
       absScriptCache'[k] = absScriptCache[k] \/
       (absScriptCache[k] # "absent" /\ absScriptCache'[k] = "disc")
  /\ \A s \in Sigs :
       absSigCache'[s] = absSigCache[s] \/
       (absSigCache[s] # "absent" /\ absSigCache'[s] = "disc")
  /\ UNCHANGED absEpoch

AbsEvictSigs ==
  /\ \A s \in Sigs : absSigCache'[s] \in {absSigCache[s], "absent"}
  /\ UNCHANGED <<absScriptCache, absEpoch>>

AbsAdvanceEpoch ==
  /\ absEpoch' \in Epochs
  /\ UNCHANGED <<absScriptCache, absSigCache>>

AbsNext ==
  \/ AbsPopulate
  \/ AbsConsume
  \/ AbsEvictSigs
  \/ AbsAdvanceEpoch

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
