#!/usr/bin/env python3
"""Turn raw simulator output (t state head lo hi tape) into hashed checkpoint lines:
    t state head lo hi sha256(tape)
Usage: ./sim 10000000000 | python3 tools/checkpoints.py > results.txt
Optionally save the raw tapes: --snapshots DIR writes DIR/t<t>.txt.gz"""
import sys, hashlib, gzip, os
snap = sys.argv[sys.argv.index("--snapshots") + 1] if "--snapshots" in sys.argv else None
for line in sys.stdin:
    parts = line.split()
    if len(parts) != 6:
        print(line.strip()); continue
    t, s, head, lo, hi, tape = parts
    print(t, s, head, lo, hi, hashlib.sha256(tape.encode()).hexdigest(), flush=True)
    if snap:
        os.makedirs(snap, exist_ok=True)
        with gzip.open(os.path.join(snap, f"t{t}.txt.gz"), "wt") as f:
            f.write(f"{t} {s} {head} {lo} {hi}\n{tape}\n")
