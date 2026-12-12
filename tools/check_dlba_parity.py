#!/usr/bin/env python3
"""Local checker for the DLBA-parity ladder.

  python3 tools/check_dlba_parity.py

1. Board: unique DP ids, valid deps, each checked task names a proof + theorem.
2. Screen proof files for the BB-project forbidden command list.
3. Rebuild every Lean module from files bundled under lean/ with Lean 4.33.
4. Compile lean/_dlba_parity_axcheck.lean and fail if any theorem has sorryAx.
"""
import json
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
PROOT = ROOT.parent
CAP = ROOT / "tools" / "lean_capped.sh"
ENV_SH = PROOT / "lean_env.sh"   # toolchain paths only; no external Lean files

FORBIDDEN = [r"#eval", r"#exit", r"#guard_msgs", r"\brun_cmd\b", r"\brun_tac\b",
             r"\belab\b", r"\bmacro\b", r"\bsyntax\b", r"\bunsafe\b",
             r"native_decide", r"\baxiom\b", r"\bsorry\b", r"\badmit\b",
             r"ofReduceBool", r"\bpartial\b"]


def strip_comments(src):
    src = re.sub(r"/-.*?-/", " ", src, flags=re.S)
    src = re.sub(r"--[^\n]*", " ", src)
    return re.sub(r'"(?:\\.|[^"\\])*"', '""', src)


def main():
    bad = []
    board = json.loads((ROOT / "data" / "tasks.json").read_text())
    dp = [t for t in board["tasks"] if t.get("project") == "dlba-parity"]
    ids = {t["id"] for t in board["tasks"]}
    if len(dp) != 25:
        bad.append(f"expected 25 DP tasks, found {len(dp)}")
    if len({t["id"] for t in dp}) != len(dp):
        bad.append("duplicate DP task ids")
    for t in dp:
        for dep in t.get("deps", []):
            if dep not in ids:
                bad.append(f"{t['id']}: unknown dep {dep}")
        if t["status"] == "checked":
            for field in ("deliver", "target", "verdict"):
                if field not in t:
                    bad.append(f"{t['id']}: checked task missing {field}")
            proof = ROOT / t.get("deliver", "")
            if not proof.is_file():
                bad.append(f"{t['id']}: proof file absent: {proof}")
            else:
                code = strip_comments(proof.read_text())
                thm = t.get("verdict", {}).get("theorem", "")
                if f"theorem {thm}" not in code:
                    bad.append(f"{t['id']}: theorem {thm} not in {proof}")
                for pat in FORBIDDEN:
                    if re.search(pat, code):
                        bad.append(f"{t['id']}: forbidden '{pat}' in {proof}")

    sh = f'source "{ENV_SH}" >/dev/null 2>&1; printf "%s\\n%s" "$LEAN_PATH" "$LEAN433"'
    got = subprocess.run(["bash", "-c", sh], capture_output=True, text=True)
    if got.returncode != 0:
        bad.append("could not source the workspace toolchain env: " + got.stderr.strip())
        print("\n".join(bad)); return 1
    le_path, lean_bin = got.stdout.splitlines()[:2]
    env = os.environ.copy()
    env["LEAN_PATH"] = str(ROOT / "lean") + ":" + le_path

    base = ROOT / "lean" / "DLBAParity"
    proof_order = ["Step_deterministic", "Config_card", "Halts_decidable",
                   "Run_deterministic", "Runtime_unique", "Input_head_first_cell",
                   "Input_tape_unary", "Endmarker_write_preserved",
                   "Work_write_updates_tape", "Const_bool_computable",
                   "Constant_odd_route"]
    mods = ([ROOT / "lean" / "DLBA.lean",
             ROOT / "lean" / "DLBAParityCore.lean",
             base / "VarLen.lean", base / "Statements.lean", base / "Targets.lean"] +
            [base / "Proofs" / (name + ".lean") for name in proof_order])
    for f in mods:
        olean = f.with_suffix(".olean")
        cmd = ["bash", str(CAP), "170", lean_bin, "-o", str(olean), str(f)]
        r = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
        if r.returncode != 0:
            bad.append(f"lean {f.relative_to(ROOT)}: exit {r.returncode}\n{r.stdout[-1200:]}")
            print("\n".join(bad)); return 1

    probe = ROOT / "lean" / "_dlba_parity_axcheck.lean"
    # No -o: the probe only prints axioms, so it must leave no build artifact in the repo.
    r = subprocess.run(["bash", str(CAP), "170", lean_bin, str(probe)],
                       cwd=ROOT, env=env, capture_output=True, text=True)
    ax = r.stdout + r.stderr
    if r.returncode != 0:
        bad.append("axcheck compile failed:\n" + ax[-1200:])
    elif "sorryAx" in ax:
        bad.append("sorryAx present in a proved target:\n" + ax[-1200:])

    if bad:
        print("\n".join(bad)); return 1
    print(f"PASS: {len(dp)} DP tasks ({sum(t['status'] == 'checked' for t in dp)} checked), "
          f"{len(mods)} Lean modules built, no sorryAx in proved targets")
    return 0


if __name__ == "__main__":
    sys.exit(main())
