---- MODULE WalletReorg_If ----
EXTENDS Integers, FiniteSets, Util

CONSTANTS N

VARIABLES
    absTip,
    absTrustedBal,
    absUntrustedBal,
    absTxnActive,
    absDurableKv

absVars == <<absTip, absTrustedBal, absUntrustedBal, absTxnActive, absDurableKv>>

KEYS == {0, 1}
VALS == {0, 1, 2}

CanMutateWallet(tActive) == ~tActive

TotalWalletBal(tb, ub) == tb + ub

AbsBalanceBounds ==
    /\ TotalWalletBal(absTrustedBal, absUntrustedBal) <= 10
    /\ absTip = 0 => absTrustedBal = 0

AbsInit ==
    /\ absTip = 0
    /\ absTrustedBal = 0
    /\ absUntrustedBal = 0
    /\ absTxnActive = FALSE
    /\ absDurableKv = [k \in KEYS |-> 0]

AbsTypeOK ==
    /\ absTip \in 0..(N - 1)
    /\ absTrustedBal \in 0..10
    /\ absUntrustedBal \in 0..10
    /\ absTxnActive \in BOOLEAN
    /\ DOMAIN absDurableKv = KEYS
    /\ \A k \in KEYS : absDurableKv[k] \in VALS

AbsWalletStep ==
    /\ CanMutateWallet(absTxnActive)
    /\ absTip' \in 0..(N - 1)
    /\ absTrustedBal' \in 0..10
    /\ absUntrustedBal' \in 0..10
    /\ TotalWalletBal(absTrustedBal', absUntrustedBal') <= 10
    /\ (absTip' = 0 => absTrustedBal' = 0)
    /\ UNCHANGED <<absTxnActive, absDurableKv>>

AbsTxnStep ==
    /\ \/ (/\ ~absTxnActive
           /\ absTxnActive' = TRUE
           /\ absDurableKv' = absDurableKv)
       \/ (/\ absTxnActive
           /\ absTxnActive' = TRUE
           /\ absDurableKv' = absDurableKv)
       \/ (/\ ~absTxnActive
           /\ absTxnActive' = FALSE
           /\ \E k \in KEYS, v \in VALS \ {0} :
                absDurableKv' = [absDurableKv EXCEPT ![k] = v])
       \/ (/\ absTxnActive
           /\ absTxnActive' = FALSE
           /\ absDurableKv' \in [KEYS -> VALS]
           /\ \A k \in KEYS : absDurableKv[k] # 0 => absDurableKv'[k] # 0)
    /\ UNCHANGED <<absTip, absTrustedBal, absUntrustedBal>>

AbsNext ==
    \/ AbsWalletStep
    \/ AbsTxnStep

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
