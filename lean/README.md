# Lean library for Wily Coyote

Core Lean 4 only (no Mathlib), so it builds in under a minute.

| File | What it holds |
|---|---|
| `WilyCoyote/Machine.lean` | The machines #531 and #532, configurations, `step`, `run`, `Halts` |
| `WilyCoyote/Statement.lean` | The agreed goal: `WilyCoyote.Goal := ¬ Halts coyote` |
| `WilyCoyote/Targets.lean` | Fixed statements whose proofs are accepted automatically |
| `WilyCoyote/Basic.lean` | First lemmas (the halting step and the step before it) |
| `WilyCoyote/Lemmas.lean` | Small proved lemmas for contributors (one-step facts, shift-rule base cases) |
| `WilyCoyote/Compute.lean` | Facts checked by kernel computation (the first 10⁴ steps) |
| `WilyCoyote/Proofs/` | Proofs of targets, one file per target, plus helpers |
| `targets.json` | Which board tasks each target settles |
| `guard.sha256` | Hashes of the files nobody may change in a proof |

## Install and build

```
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
cd lean
lake build
```

## Check a proof the way CI does

From the repository root:

```
python3 tools/lean_verify.py
```

It checks the guarded files, screens `Proofs/` for anything that is not a plain proof, builds, and confirms each `WilyCoyote.Solved.<Target>` has exactly the type `WilyCoyote.Targets.<Target>` and uses only `propext`, `Classical.choice` and `Quot.sound`.

## The tape model

A `Config` holds the state, the symbol under the head, and two lists: `left` (cells to the left, nearest first) and `right` (cells to the right, nearest first). The lists hold exactly the cells visited so far; cells beyond them are 0. `tools/check_targets.c` uses the same model to test targets on the real machine.
