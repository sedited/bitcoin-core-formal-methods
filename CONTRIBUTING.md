# Contributing

Models are continuously reworked against current Bitcoin Core (`tools/core-rev`). Everything is open to change.

## Direction of Influence

- **Mechanics / transitions: Core → Model.** Never invent transitions Core forbids. Verify model transitions against real Bitcoin Core via differential link checks (`just differential-check`).
- **Properties / intent: Model → Core.** Never weaken safety/liveness invariants or `*_If.tla` contracts into mirrors of Core's current C++ behavior.

## Discipline

- Mutants (`cal` / `mutate.py`) catch dead harness code and broken observation wiring. Never treat mutant kill rate as a target for mirroring C++ conditionals in `.tla` specs.
- Keep pure models unbounded: no `steps < MaxSteps`, no `AdvBudget`, no monotonic `clk`.
- Isolate harness action/observation tags (`act`, `lastOp`, `obs`) in thin `*Link.tla` wrappers and keep `fuzz_tlac.cpp` stateless.
- Never reimplement TLA+ transition logic in C++.
- No state-space stunting: shrink state spaces only via exact bisimulation quotients (`SYMMETRY`, tie-only canonicalization, or certified `VIEW`).
- Zero comments and zero docstrings in every `.tla` and `.py` file.
- Never edit the Bitcoin Core checkout (`BITCOIN_CORE`).
- Do not let sunk cost guide you. Delete dead, speculative, or half-working code and tools.
- `tools/tlac` is a squashed git subtree of [sedited/tlac](https://github.com/sedited/tlac). Commit and push changes upstream to `sedited/tlac` first, then pull them in with `git subtree pull --prefix=tools/tlac https://github.com/sedited/tlac master --squash`.
