# Simulation results

Hand in simulation results here as `results/WC-xxx-<short-name>.txt`, one checkpoint per line:

```
t state head lo hi sha256
```

`t` is the step count, `head`, `lo` and `hi` are cell positions relative to the start cell,
and `sha256` is the SHA-256 of the tape digits from `lo` to `hi`. `tools/checkpoints.py`
turns raw output into this format.

CI checks every line with a `t` that is in `data/reference/checkpoints.txt` (t = 10, 100, …, 10¹⁰).
A faster simulator must match all of them; lines beyond 10¹⁰ are listed as unverified
until a second independent run reproduces them.
