---- MODULE ValidationCacheRef ----
EXTENDS ValidationCache

AbsSc ==
  [k \in TXS \X EPOCHS |->
    LET t == k[1]
        e == k[2]
        inSc == t \in scriptCache /\
                (IF IsUnion /\ t = "honest" THEN honestEpoch = e ELSE e = "post")
    IN IF ~inSc THEN "absent"
       ELSE IF t \in scriptDisc THEN "disc"
       ELSE "kept"]

AbsSig ==
  [s \in SIGS |->
    IF s \notin sigCache THEN "absent"
    ELSE IF s \in sigDisc THEN "disc"
    ELSE "kept"]

If == INSTANCE ValidationCache_If WITH
  Txs <- TXS,
  Sigs <- SIGS,
  Epochs <- EPOCHS,
  absScriptCache <- AbsSc,
  absSigCache <- AbsSig,
  absEpoch <- flagEpoch

RefTypeOK == If!AbsTypeOK
RefHelpers ==
  /\ \A t \in TXS : If!CachePresent(AbsSc[<<t, IF IsUnion /\ t = "honest" /\ honestEpoch # "none" THEN honestEpoch ELSE "post">>]) = (t \in scriptCache)
  /\ \A s \in SIGS : If!CachePresent(AbsSig[s]) = (s \in sigCache)
  /\ If!CacheStore("absent", FALSE) = "kept"
  /\ If!CacheConsume("kept", TRUE) = "disc"
RefSpec == If!AbsSpec

====
