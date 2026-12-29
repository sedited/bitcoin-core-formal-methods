set export

BITCOIN_CORE := env("BITCOIN_CORE", justfile_directory() / ".." / "bitcoin")
BITCOIN_SRC := BITCOIN_CORE / "src"
BITCOIN_BUILD := env("BITCOIN_BUILD", BITCOIN_CORE / "build-links")

[private]
default:
    @just --list --unsorted

[group('build')]
[doc('Build Bitcoin Core into $BITCOIN_BUILD')]
core:
    cmake -S "$BITCOIN_CORE" -B "$BITCOIN_BUILD" -G Ninja -DCMAKE_BUILD_TYPE=RelWithDebInfo \
      -DCMAKE_C_COMPILER_LAUNCHER=ccache -DCMAKE_CXX_COMPILER_LAUNCHER=ccache \
      -DBUILD_TESTS=ON -DENABLE_WALLET=OFF -DENABLE_IPC=ON -DWITH_ZMQ=OFF -DBUILD_GUI=OFF
    cmake --build "$BITCOIN_BUILD"
    git -C "$BITCOIN_CORE" log -1 --format='%H %s'

[group('check')]
[doc('Check TLA+ models and build Lean proofs (omit name for all)')]
check name="" *configs:
    python3 -I tools/check/check.py {{trim_end_match(name, '/')}} {{configs}}

[group('check')]
[doc('Run TLA+ configs for a model and record their verdicts in expected.tsv')]
expect name *configs:
    python3 -I tools/check/check.py --record {{trim_end_match(name, '/')}} {{configs}}

[group('check')]
[doc('Lint TLA+ and Lean specs for structural and purity issues')]
spec-lint *args:
    python3 -I tools/spec_lint.py {{args}}

[group('check')]
[doc('List all TLA+ and Lean models')]
models:
    @python3 -I tools/check/check.py --list

[group('check')]
[doc('Run tools/check unit tests (extra args go to unittest)')]
test *args:
    python3 -m unittest discover -s tools/check -p 'test_*.py' {{args}}

[private]
_configs *args:
    @python3 -I tools/check/check.py --list-configs {{args}}

[group('fidelity')]
[doc('Bounded pass/fail check vs Core + calibration mutants (exhaustive BFS for TLA+, 10s seeded run for Lean)')]
differential-check name *configs:
    #!/usr/bin/env bash
    set -euo pipefail
    pairs=$(python3 -I tools/check/check.py --dirs "{{trim_end_match(name, '/')}}")
    req=({{configs}})
    declare -A seen=()
    rc=0; ran=0
    while read -r arg d; do
      [ -f "$d/link/configs.txt" ] || continue
      ran=1
      if [ ${#req[@]} -eq 0 ]; then
        tools/link.sh "$arg" || rc=1
      else
        matched=()
        for c in "${req[@]}"; do
          if awk -v c="$c" 'NF > 0 && $1 == c {f = 1} END {exit !f}' "$d/link/configs.txt"; then
            matched+=("$c")
            seen["$c"]=1
          fi
        done
        if [ ${#matched[@]} -gt 0 ]; then
          tools/link.sh "$arg" "${matched[@]}" || rc=1
        fi
      fi
    done <<< "$pairs"
    [ $ran = 1 ] || { echo "{{trim_end_match(name, '/')}} has no link" >&2; exit 2; }
    for c in "${req[@]}"; do
      if [ -z "${seen[$c]+x}" ]; then
        echo "FAIL $c | not in {{trim_end_match(name, '/')}} link/configs.txt" >&2
        rc=1
      fi
    done
    exit $rc

[group('fidelity')]
[doc('Open-ended coverage-guided differential fuzzing vs Core with ASan/UBSan (secs=0 for continuous)')]
differential-fuzz name secs="60" jobs="1" *args:
    #!/usr/bin/env bash
    set -euo pipefail
    pairs=$(python3 -I tools/check/check.py --dirs "{{trim_end_match(name, '/')}}")
    rc=0; ran=0
    while read -r arg d; do
      if [ -f "$d/link/fuzz_build.sh" ]; then
        out=$(bash "$d/link/fuzz_build.sh")
        printf '%s\n' "$out" >&2
        par=(); [ {{jobs}} -gt 1 ] && par=(-jobs={{jobs}} -workers={{jobs}})
        ran=1; ASAN_OPTIONS=detect_leaks=0 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 "$(tail -n 1 <<< "$out")" -max_total_time={{secs}} "${par[@]}" {{args}} || rc=1
      elif [ -f "$d/link/fuzz_tlac_build.sh" ]; then
        ran=1; tools/fuzz_tlac.sh fuzz "$arg" {{secs}} {{jobs}} {{args}} || rc=1
      fi
    done <<< "$pairs"
    [ $ran = 1 ] || { echo "{{trim_end_match(name, '/')}} has no fuzz harness" >&2; exit 2; }
    exit $rc

[group('fidelity')]
[doc('Measure LLVM branch coverage of Core code exercised by differential checks (default: all)')]
coverage *names:
    #!/usr/bin/env bash
    set -euo pipefail
    names=()
    for n in {{names}}; do
      pairs=$(python3 -I tools/check/check.py --dirs "${n%/}")
      ran=0
      while read -r arg d; do
        [ -f "$d/link/configs.txt" ] || continue
        ran=1; names+=("$arg")
      done <<< "$pairs"
      [ $ran = 1 ] || { echo "${n%/} has no link" >&2; exit 2; }
    done
    if [ ${#names[@]} -eq 0 ]; then names=(--all); fi
    python3 -I tools/coverage.py "${names[@]}"

[group('fidelity')]
[doc('Mutation-test Bitcoin Core code scoped by a model')]
mutate name *args:
    #!/usr/bin/env bash
    set -euo pipefail
    pairs=$(python3 -I tools/check/check.py --dirs "{{trim_end_match(name, '/')}}")
    rc=0
    while read -r arg d; do python3 -I tools/mutate.py "$arg" {{args}} || rc=1; done <<< "$pairs"
    exit $rc

[group('pr')]
[doc('List models affected by changed Bitcoin Core files, symbols, or commits')]
affected *args:
    python3 -I tools/dep_graph.py {{args}}

[group('pr')]
[doc('Mutation-test only the Core functions touched by a git commit range')]
mutate-pr range *args:
    python3 -I tools/mutate.py --affected {{range}} --core-repo "$BITCOIN_CORE" {{args}}
