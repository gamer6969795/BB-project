#!/usr/bin/env python3
"""Independent pure-Python simulator, used to cross-check tools/sim.c up to 10^6 steps.
Prints checkpoint lines in the same hashed format as tools/checkpoints.py."""
import sys, hashlib
code = sys.argv[2] if len(sys.argv) > 2 else "1RB2LA1LA_2LA0RA2RC_---0LC2RA"
lim = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6
rules = {}
for s, block in enumerate(code.split("_")):
    for k in range(3):
        t = block[3 * k:3 * k + 3]
        rules[(s, k)] = None if t[0] == "-" else (int(t[0]), 1 if t[1] == "R" else -1, "ABC".index(t[2]))
tape, p, st, lo, hi, nxt = {}, 0, 0, 0, 0, 10
for i in range(1, lim + 1):
    r = rules[(st, tape.get(p, 0))]
    if r is None: print("HALT", i); break
    tape[p], d, st = r[0], r[1], r[2]; p += d
    lo, hi = min(lo, p), max(hi, p)
    if i == nxt:
        s = "".join(str(tape.get(q, 0)) for q in range(lo, hi + 1))
        print(i, "ABC"[st], p, lo, hi, hashlib.sha256(s.encode()).hexdigest()); nxt *= 10
