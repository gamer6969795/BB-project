# Reference run of Wily Coyote

`checkpoints.txt`: the machine `1RB2LA1LA_2LA0RA2RC_---0LC2RA` from a blank tape, at t = 10¹, 10², …, 10¹⁰ steps.
Each line is `t state head lo hi sha256(tape digits lo..hi)`. Positions are relative to the start cell.

`snapshots/t<t>.txt.gz`: the full tape at each checkpoint (first line `t state head lo hi`, second line the digits).

Produced by `tools/sim.c` (plain step-by-step) via `tools/checkpoints.py`:

```
gcc -O3 -o sim tools/sim.c
./sim 10000000000 | python3 tools/checkpoints.py --snapshots data/reference/snapshots > data/reference/checkpoints.txt
```

Cross-checks made when it was created (December 2026):
- `tools/sim_check.py` (independent pure-Python simulator) agrees on every checkpoint up to 10⁶.
- The Lean theorem `WilyCoyote.coyote_config_10000` proves the exact configuration at 10⁴ by kernel computation; its tape hashes to the 10⁴ line here.

CI re-checks the first six lines with the Python simulator on every change.
