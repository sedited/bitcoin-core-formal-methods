---- MODULE WalletReorgRef ----
EXTENDS WalletReorg

AbsTrusted == TrustedBal(txState)
AbsUntrusted == UntrustedBal(txState)

If == INSTANCE WalletReorg_If WITH
    N <- N,
    absTip <- tip,
    absTrustedBal <- AbsTrusted,
    absUntrustedBal <- AbsUntrusted,
    absTxnActive <- txnActive,
    absDurableKv <- durableKv

RefTypeOK == If!AbsTypeOK /\ If!AbsBalanceBounds

RefHelpers ==
    /\ (lastOp.kind \in {"add_mempool", "evict_mempool", "connect", "disconnect", "abandon"} =>
          If!CanMutateWallet(txnActive))
    /\ If!TotalWalletBal(obs.tb, obs.ub) = If!TotalWalletBal(AbsTrusted, AbsUntrusted)
    /\ If!TotalWalletBal(AbsTrusted, AbsUntrusted) <= 10
    /\ (tip = 0 => AbsTrusted = 0)
    /\ durableKv = expectKv
    /\ (~txnActive => obs.kv = durableKv /\ stagedKv = durableKv)
    /\ (txnActive => obs.kv = stagedKv)

RefActionMatch ==
    /\ ((AddMempool \/ EvictMempool \/ ConnectBlock \/ DisconnectBlock \/ AbandonTx) => If!AbsWalletStep)
    /\ ((TxnBegin \/ BatchWrite \/ TxnCommit \/ TxnAbort) => If!AbsTxnStep)
    /\ (ReloadWallet => (If!AbsTxnStep \/ UNCHANGED If!absVars))
    /\ (TxnCommit => durableKv' = stagedKv)
    /\ ((TxnAbort \/ ReloadWallet) => durableKv' = durableKv)

RefSpec == If!AbsSpec /\ [][RefActionMatch]_vars

====
