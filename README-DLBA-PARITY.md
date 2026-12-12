# DLBA parity project

A BB-project-style board for one question: **can ONE DLBA, with a
fixed number of states but arbitrary starting tape length, decide the parity of
`BB_DLBA(n,2)` by halting?** This is NOT a claim that the parity is constant and
NOT a claim about which particular value it takes.

The board and its Lean targets live alongside the Wily Coyote project; no
hash-guarded files are modified.

## Main targets (DP-023 and DP-024)

State count `q` is fixed for the whole machine; tape length `k` is a separate
parameter and grows with the input. For each `n`, write `n` in unary on `n+2`
work cells, head on the first work cell, state 0. Ask for ONE DLBA `M` with
`q` states such that, for every `n`:

```
VarLen.halts M (VarLen.input q n hq) ↔ BB_DLBA(n,2) % 2 = 1
```

The Lean target is `DLBAParity.Targets.UniformParityHalting` (DP-023). DP-024 is
the even-polarity dual. Neither asserts a parity value:

- Both hold for **every** `n`, so they work whether or not the parity is
  constant.
- There is no per-`n` family, no code function and no decoder: a single finite
  machine must handle every tape length.
- DP-020 asks that DLBA computability be closed under negation, which would make
  the odd and even targets equivalent.
- DP-021 proves that constant oddness suffices; DP-022 asks whether eventual
  constancy suffices. Both are routes, not parity assertions.

The Boolean computability notion is `DLBAParity.DLBAComputableBool f`: one
fixed-state variable-tape DLBA halts on unary input `n` exactly when `f n = true`.
DP-010 proves this for both constant functions.

The variable-tape semantics live in `lean/DLBAParity/VarLen.lean`: `VarConfig q k m`
has `k` work cells independent of `q`, `VarDLBA q m` is the fixed-state machine,
and `step`/`halts` mirror the bundled `DLBA` core with `k` in place of the state count.

## Ladder (easy → hard)

| Task | Target | Tier | Status | What it needs |
|---|---|---|---|---|
| DP-001 | `Step_deterministic` | 1 | checked | at most one successor per step |
| DP-002 | `Config_card` | 1 | checked | `q·(k+2)·m^k` configurations |
| DP-003 | `Halts_decidable` | 1 | checked | finite configuration space |
| DP-004 | `Run_deterministic` | 1 | checked | unique configuration after t steps |
| DP-005 | `Runtime_unique` | 1 | checked | unique halting configuration |
| DP-006 | `Input_head_first_cell` | 1 | checked | unary input head position |
| DP-007 | `Input_tape_unary` | 1 | checked | unary input tape shape |
| DP-008 | `Endmarker_write_preserved` | 1 | checked | endmarker write invariant |
| DP-009 | `Work_write_updates_tape` | 1 | checked | work-cell write invariant |
| DP-010 | `Const_bool_computable` | 1 | checked | constant Boolean functions computable |
| DP-011 | `BB_1_2_exact` | 1 | open | unconditional exact 3 (external trust) |
| DP-012 | `BB_2_2_exact` | 1 | open | unconditional exact 19 (external trust) |
| DP-013 | `BB_3_2_exact` | 1 | open | unconditional exact **81** (external trust) |
| DP-014 | `BB_4_2_odd` | 2 | open | pin `(4,2)`: currently 267 ≤ BB ≤ 383 |
| DP-015 | `BB_5_2_odd` | 2 | open | pin `(5,2)`: lower bound 831 |
| DP-016 | `BB_6_2_odd` | 2 | open | pin `(6,2)`: lower bound 2045 |
| DP-017 | `BB_7_2_odd` | 2 | open | pin `(7,2)`: lower bound 5115 |
| DP-018 | `BB_8_2_odd` | 2 | open | pin `(8,2)`: lower bound 13841 |
| DP-019 | `Eventually_constant_parity` | 3 | open | eventual constancy, either polarity |
| DP-020 | `Bool_not_computable` | 3 | open | closure under Boolean negation |
| DP-021 | `Uniform_constant_odd_route` | 4 | checked | implication only, not an assertion |
| DP-022 | `Eventually_constant_parity_route` | 4 | open | eventual constancy suffices |
| DP-023 | `UniformParityHalting` | 4 | open | **main, odd polarity** |
| DP-024 | `UniformEvenParityHalting` | 4 | open | even-polarity dual |
| DP-025 | `Eventually_constant_bool_computable` | 4 | open | eventual constancy ⇒ computable |

Full bodies, deps and checker text are in `data/tasks.json` under project
`dlba-parity`. DP-001…DP-010 and DP-021 are proved facts about the variable-tape
DLBA model — not Lean-level computability or arithmetic tautologies. DP-011…DP-013
are unconditional exact-value targets; their values are external-trust anchors
and the Lean tasks stay open.

## Champion compact notations

Legend: states are joined by `_`. A slot is `[written symbol][L|R][next state]`,
with symbol codes `0=⟨L⟩, 1=w0, 2=w1, 3=⟨R⟩` and next states `A=q0, B=q1, …`.
`---` is a null transition (the machine halts if that entry is reached).
Strings without a leading `#` are legacy-expressible: each state lists only its
two work slots and reading an endmarker halts. Strings with `#` are full mode:
each state lists all `n+2` slots in order `⟨L⟩, w0, …, ⟨R⟩`, retaining endmarker
transitions. One representative per `(n,m)`:

| id | (n,2) | runtime | compact δ-string |
|---|---|---|---|
| lad12 | (1,2) | 3 | `0RA2LA1RA---` |
| lad22 | (2,2) | 19 | `0RA1RA2RA3LB_---2LA1LB---` |
| lad32 | (3,2) | 81 | `0RA1RA2LB3LB_0RC2RA1LB---_---2LA1RC---` |
| slc267 | (4,2) | 267 | `---1RA2LD3LB_0RC2RA1LB---_---2LB2RC3LD_---1LD1RC---` |
| n5m2_ns | (5,2) | 831 | `#0RB1LA1LD3LA_---2LA1RB3LC_---2RA1LC---_0RE2RB2LD---_---2RE1RE3LD` |
| n6m2_ns | (6,2) | 2045 | `#3RD2RA1LF3LB_0RF1RD1LB2LC_3LD1LC1RA0LA_0RA2LB2RD3LC_0RD1LE1RF2RF_2LF2RF2LE3LE` |
| n7m2_ns | (7,2) | 5115 | `#0LE2RA2LC3LB_0RF1RD1LB2LC_0RG1LC1RA0RC_3RB2LB2RD3LC_0RD1LE1RF1RG_2RE2RF2LE3LE_2LA2RG1LA3LA` |
| n8m2_obs | (8,2) | 13841 | `#3RH2RA2LC3LB_0RF1RD1LB2RB_0RH1LC1RA2LG_3LD2LB2RD3LC_0RD1LE1RF0LH_0RD2RF2LE3LE_3RB2LF2LG3RD_0LF2LC2RH3LG` |

Every string is a lower-bound witness, not a proof of optimality; the `(8,2)`
entry is observation-only. Each full-mode string roundtrips to its machine's
δ-table and simulates to the listed runtime under the no-stay model. No parity
value is implied by a champion's runtime.

## Lean layout and verification

`lean/DLBAParity/{VarLen,Statements,Targets}.lean` hold fixed definitions only;
proofs live in `lean/DLBAParity/Proofs/`, with names
`DLBAParity.Solved.<Target> : DLBAParity.Targets.<Target>`. No `sorry`, `axiom`,
`native_decide`, macros or `unsafe`; standard axioms only.

The core model module (`DLBA`) and the project facade
(`DLBAParityCore`) are included under `lean/`; every Lean file the project uses
is inside this repository. Run:

```sh
python3 tools/check_dlba_parity.py
```

This checks the board, screens the proof files, rebuilds every new Lean module
in dependency order and prints `#print axioms` for the proved targets. It is a
local checker for this project; it does not alter the Wily Coyote CI path.

## Lean encoding notes

Targets use `abbrev`. With a `def`, checking a theorem against a BB target makes
the kernel unfold the noncomputable `BB_DLBA` term (deep recursion / 4 GB RSS cap
in Lean 4.33.1). Exact-anchor targets state `BB_DLBA 2 2 = 19` directly.
