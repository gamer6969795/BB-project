#!/usr/bin/env python3
"""Check simulation results against the reference checkpoints.

A results file has one line per checkpoint:  t state head lo hi sha256
(the format tools/checkpoints.py produces). Every line whose t is in
data/reference/checkpoints.txt must match it exactly. Lines beyond the reference
are reported as unverified, not as errors.

Usage: python3 tools/verify_results.py results/*.txt     (exit code 1 on any mismatch)"""
import sys, pathlib
ref = {}
for line in pathlib.Path(__file__).resolve().parent.parent.joinpath("data/reference/checkpoints.txt").read_text().split("\n"):
    if line.strip():
        ref[line.split()[0]] = line.split()
bad = 0
for path in sys.argv[1:]:
    ok = beyond = 0
    for n, line in enumerate(open(path), 1):
        f = line.split()
        if not f or f[0].startswith("#"): continue
        if f[0] == "HALT":
            print(f"{path}:{n}: claims a halt at step {f[1]}, which contradicts the reference run"); bad += 1; continue
        if len(f) != 6:
            print(f"{path}:{n}: expected 6 fields (t state head lo hi sha256), got {len(f)}"); bad += 1; continue
        if f[0] in ref:
            if f != ref[f[0]]:
                print(f"{path}:{n}: MISMATCH at t={f[0]}\n  got      {' '.join(f)}\n  expected {' '.join(ref[f[0]])}"); bad += 1
            else: ok += 1
        else: beyond += 1
    print(f"{path}: {ok} checkpoints match the reference, {beyond} beyond it (unverified)")
sys.exit(1 if bad else 0)
