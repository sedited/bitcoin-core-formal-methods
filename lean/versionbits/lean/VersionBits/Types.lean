namespace VersionBits

inductive ThresholdState where
  | defined
  | started
  | lockedIn
  | active
  | failed
  deriving DecidableEq, Repr

def ALWAYS_ACTIVE : Int := -1
def NEVER_ACTIVE : Int := -2

structure DeploymentParams where
  period : Nat
  threshold : Nat
  startTime : Int
  timeout : Int
  minActivationHeight : Nat
  deriving DecidableEq, Repr

structure BlockNode where
  id : Nat
  height : Nat
  mtp : Int
  signals : Bool
  parent : Option Nat
  deriving DecidableEq, Repr

structure BIP9Stats where
  period : Nat
  threshold : Nat
  elapsed : Nat
  count : Nat
  possible : Bool
  deriving DecidableEq, Repr

inductive DeploymentKind where
  | buried (activationHeight : Int)
  | bip9 (params : DeploymentParams)
  deriving DecidableEq, Repr

end VersionBits
