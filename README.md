# Formal methods for Bitcoin Core

The goal of this repo is to apply formal methods for the betterment of Bitcoin Core's code. Formally verifying the entirety
of Bitcoin Core is not the primary goal. The repo is split between a lean part for verifying mostly algorithmic code,
and a TLA+ part for verifying code involving more complicated state machines.

TLA+ models are under `components/` and `models/`, Lean 4 models under `lean/`. Each model of Core code lists the symbols it covers
in a `scope` file. Model closeness to Bitcoin Core is established with the time-bounded differential-check, the open ended differential-fuzz, and mutation tests.

    nix develop
    just core
    just check [name]
    just differential-check <name>

Run `just` for the rest. Model checking uses [tlac](https://github.com/sedited/tlac) (`tools/tlac`), with TLC as a fallback.

## Rules

- Nothing here is fixed. The models are re-verified against current Bitcoin Core again and again. Everything is open
  to change: the scope, the simplifications, the properties, the layout and the tools. Continuous re-review, rework
  and re-writing of the models is expected and encouraged!
- No comments and as little meta commentary as possible.
- `tools/tlac` is a git subtree of [sedited/tlac](https://github.com/sedited/tlac). Commit and push `tlac` changes
  there first, then subtree-merge them into `tools/tlac`.
- No CI.

