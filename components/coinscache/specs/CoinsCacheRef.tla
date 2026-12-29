---- MODULE CoinsCacheRef ----
EXTENDS CoinsCache

If == INSTANCE CoinsCache_If WITH
  Outs <- Outs,
  Vals <- Vals,
  EmptyCoin <- 0,
  absView <- TopView,
  absBase <- [o \in Outs |-> View(NC - 1, o)],
  absErr <- err

RefTypeOK == If!AbsTypeOK
RefNoFatal == If!AbsNoFatal

RefHelpers ==
  /\ \A o \in Outs :
       If!ViewAt(ent[NC][o].in, ent[NC][o].coin, View(NC - 1, o)) = TopView[o]
  /\ \A o \in Outs, v \in Vals, ow \in BOOLEAN :
       If!AddOverwriteErr(ent[NC][o].in, ent[NC][o].coin = 0, ow) = (AddW(W, o, v, ow).err = "overwrite")

RefActionMatch ==
  /\ (((\E o \in Outs : Get(o) \/ Have(o) \/ Access(o) \/ Peek(o) \/ InCache(o))
       \/ (\E l \in Levels, o \in Outs : Uncache(l, o))) => If!AbsRead)
  /\ (\A o \in Outs, v \in Vals, ow \in BOOLEAN : Add(o, v, ow) => If!AbsAdd(o, v, ow))
  /\ (\A o \in Outs, ow \in BOOLEAN : AddUnsp(o, ow) => UNCHANGED If!absVars)
  /\ (\A o \in Outs : Spend(o) => If!AbsSpend(o))
  /\ (\A o \in Outs, v \in Vals : Emplace(o, v) => If!AbsEmplace(o, v))
  /\ (Reset => If!AbsReset)
  /\ (((\E k \in Levels : Flush(k) \/ Sync(k)) \/ FlushFail \/ SyncFail) => If!AbsFlushOrSync)

RefSpec == If!AbsSpec /\ [][RefActionMatch]_vars

====
