---- MODULE CoinsCache_If ----
EXTENDS Naturals, FiniteSets, CoinsCacheFlags

CONSTANTS Outs, Vals, EmptyCoin

VARIABLES absView, absBase, absErr

absVars == <<absView, absBase, absErr>>

Errors == {"none", "overwrite", "fresh", "sync", "assert", "read", "write"}

AddOverwriteErr(in, spent, ow) == ~ow /\ in /\ ~spent
ViewAt(topIn, topCoin, parentCoin) == IF topIn THEN topCoin ELSE parentCoin

AbsInit ==
  /\ absView \in [Outs -> Vals \cup {EmptyCoin}]
  /\ absBase \in [Outs -> Vals \cup {EmptyCoin}]
  /\ absErr = "none"

AbsTypeOK ==
  /\ absView \in [Outs -> Vals \cup {EmptyCoin}]
  /\ absBase \in [Outs -> Vals \cup {EmptyCoin}]
  /\ absErr \in Errors

AbsNoFatal == absErr \notin {"fresh", "sync", "assert"}

AbsCanStep == AbsNoFatal /\ absErr # "read"

AbsRead ==
  /\ AbsCanStep
  /\ \/ (/\ absView' = absView
         /\ absErr' = "none")
     \/ (/\ \E o \in Outs : absView' \in {absView, [absView EXCEPT ![o] = EmptyCoin]}
         /\ absErr' = "read")
  /\ UNCHANGED absBase

AbsAdd(o, v, ow) ==
  /\ AbsCanStep
  /\ o \in Outs /\ v \in Vals /\ ow \in BOOLEAN
  /\ \/ (/\ (ow \/ absView[o] = EmptyCoin)
         /\ absView' = [absView EXCEPT ![o] = v]
         /\ absErr' = "none")
     \/ (/\ AddOverwriteErr(TRUE, absView[o] = EmptyCoin, ow)
         /\ absView' = absView
         /\ absErr' = "overwrite")
  /\ UNCHANGED absBase

AbsSpend(o) ==
  /\ AbsCanStep
  /\ o \in Outs
  /\ \/ (/\ absView[o] # EmptyCoin
         /\ absView' = [absView EXCEPT ![o] = EmptyCoin]
         /\ absErr' = "none")
     \/ (/\ absView[o] = EmptyCoin
         /\ absView' = absView
         /\ absErr' = "none")
     \/ (/\ absView' \in {absView, [absView EXCEPT ![o] = EmptyCoin]}
         /\ absErr' = "read")
  /\ UNCHANGED absBase

AbsEmplace(o, v) ==
  /\ AbsCanStep
  /\ o \in Outs /\ v \in Vals
  /\ (absView' = [absView EXCEPT ![o] = v] \/ absView' = absView)
  /\ absErr' = "none"
  /\ UNCHANGED absBase

AbsReset ==
  /\ AbsCanStep
  /\ absView' = absBase
  /\ absErr' = "none"
  /\ UNCHANGED absBase

AbsFlushOrSync ==
  /\ AbsCanStep
  /\ absErr' \in {"none", "fresh", "sync", "assert", "write"}
  /\ (absErr' = "none" => absView' = absView /\ (absBase' = absBase \/ absBase' = absView))
  /\ absView' \in [Outs -> Vals \cup {EmptyCoin}]
  /\ absBase' \in [Outs -> Vals \cup {EmptyCoin}]

AbsNext ==
  \/ AbsRead
  \/ \E o \in Outs, v \in Vals, ow \in BOOLEAN : AbsAdd(o, v, ow)
  \/ \E o \in Outs : AbsSpend(o)
  \/ \E o \in Outs, v \in Vals : AbsEmplace(o, v)
  \/ AbsReset
  \/ AbsFlushOrSync

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
