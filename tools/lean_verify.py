#!/usr/bin/env python3
"""Verify proofs of the fixed Lean targets.

  python3 tools/lean_verify.py [--json out.json] [--no-build] [--screen-only]

Steps:
 1. Guard: the machine, the statements, the targets and the checker are unchanged
    (lean/guard.sha256).
 2. Screen every file in lean/WilyCoyote/Proofs/: only WilyCoyote imports, and no
    commands that could run code while compiling (#eval, macros, elab, unsafe,
    native_decide, axioms, ...). Proof files are plain Lean proofs, nothing else.
 3. lake build.
 4. Ask Lean, for each target T in lean/targets.json, whether the environment has a
    theorem WilyCoyote.Solved.T whose type is exactly WilyCoyote.Targets.T, and that
    every theorem in the library uses only Lean's three standard axioms.

Exit code 0 if everything that exists is sound (solved or not); 1 on any failure.
"""
import hashlib, json, os, pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
PROOFS = LEAN / "WilyCoyote" / "Proofs"
args = sys.argv[1:]
out_json = args[args.index("--json") + 1] if "--json" in args else None
problems = []

# ---- 1. guard -------------------------------------------------------------
for line in (LEAN / "guard.sha256").read_text().splitlines():
    if not line.strip(): continue
    digest, rel = line.split(None, 1)
    rel = rel.strip()
    p = LEAN / rel
    if not p.exists() or hashlib.sha256(p.read_bytes()).hexdigest() != digest:
        problems.append(f"guarded file changed: lean/{rel} (only a maintainer may change it, together with lean/guard.sha256)")

# ---- 2. screen proof files ------------------------------------------------
FORBIDDEN = [r"#eval", r"#exit", r"#guard_msgs", r"\brun_cmd\b", r"\brun_tac\b", r"\brun_elab\b", r"\brun_meta\b",
             r"\belab\b", r"\belab_rules\b", r"\bmacro\b", r"\bmacro_rules\b", r"\bsyntax\b", r"\bdeclare_syntax_cat\b",
             r"\binitialize\b", r"\bbuiltin_initialize\b", r"\bunsafe\b", r"implemented_by", r"\bextern\b", r"@\[export",
             r"native_decide", r"\baxiom\b", r"\bsorry\b", r"\badmit\b", r"ofReduceBool", r"\bdebug\.", r"\bpartial\b"]
def strip_comments(src):
    src = re.sub(r"/-.*?-/", " ", src, flags=re.S)
    src = re.sub(r"--[^\n]*", " ", src)
    return re.sub(r'"(?:\\.|[^"\\])*"', '""', src)
modules = []
if PROOFS.exists():
    for f in sorted(PROOFS.rglob("*")):
        rel = f.relative_to(ROOT)
        if f.is_dir(): continue
        if f.suffix != ".lean" or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*\.lean", f.name) or f.parent != PROOFS:
            problems.append(f"{rel}: only flat .lean files with simple names belong in Proofs/"); continue
        code = strip_comments(f.read_text())
        for imp in re.findall(r"^\s*import\s+([^\s]+)", code, flags=re.M):
            if not (imp == "WilyCoyote" or imp.startswith("WilyCoyote.")):
                problems.append(f"{rel}: import {imp} is not allowed (only WilyCoyote modules)")
        for pat in FORBIDDEN:
            if re.search(pat, code):
                problems.append(f"{rel}: '{pat.replace(chr(92) + 'b', '').replace(chr(92), '')}' is not allowed in proof files")
        modules.append("WilyCoyote.Proofs." + f.stem)

if problems:
    print("\n".join("FAIL: " + p for p in problems)); sys.exit(1)
if "--screen-only" in args:
    print("screen ok"); sys.exit(0)

# ---- 3. build -------------------------------------------------------------
if "--no-build" not in args:
    r = subprocess.run(["lake", "build"], cwd=LEAN, capture_output=True, text=True)
    sys.stdout.write(r.stdout[-4000:]); sys.stderr.write(r.stderr[-4000:])
    if r.returncode != 0:
        blocks, cur = [], None
        for line in (r.stdout + "\n" + r.stderr).splitlines():
            if re.match(r"^(error|warning|info):|^[✔⚠✖✗]|^Some required|^- ", line):
                cur = [line] if line.startswith("error:") and not line.startswith("error: build failed") else None
                if cur is not None: blocks.append(cur)
            elif cur is not None:
                cur.append(line)
        if blocks:
            print("Lean errors:\n" + "\n".join("\n".join(b) for b in blocks[:20]))
        print("FAIL: lake build failed"); sys.exit(1)
    if re.search(r"declaration uses .sorry.", r.stdout + r.stderr):
        print("FAIL: a declaration uses sorry"); sys.exit(1)

# ---- 4. ask Lean ----------------------------------------------------------
targets = list(json.loads((LEAN / "targets.json").read_text())["targets"].keys())
for t in targets:
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", t): print(f"FAIL: bad target name {t}"); sys.exit(1)
names = ", ".join(f"`{t}" for t in targets)
verify = "import Lean\nimport WilyCoyote\n" + "".join(f"import {m}\n" for m in modules) + f"""
open Lean in
#eval show Lean.Core.CoreM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut bad : Array String := #[]
  let mut n := 0
  for (name, info) in env.constants.toList do
    if (`WilyCoyote).isPrefixOf name && !name.isInternal then
      if let .thmInfo _ := info then
        n := n + 1
        for a in (← collectAxioms name) do
          if !allowed.contains a then bad := bad.push s!"{{name}} uses {{a}}"
  let mut solved : Array String := #[]
  let mut wrong : Array String := #[]
  for t in ([{names}] : List Name) do
    let sName := (`WilyCoyote.Solved).append t
    let tName := (`WilyCoyote.Targets).append t
    match env.find? sName with
    | none => pure ()
    | some (.thmInfo v) =>
      if v.type == .const tName [] then solved := solved.push t.toString
      else wrong := wrong.push s!"{{sName}} does not have exactly the type {{tName}}"
    | some _ => wrong := wrong.push s!"{{sName}} must be a theorem"
  IO.println s!"VERIFY_THEOREMS {{n}}"
  for b in bad do IO.println s!"VERIFY_BAD {{b}}"
  for w in wrong do IO.println s!"VERIFY_BAD {{w}}"
  for s in solved do IO.println s!"VERIFY_SOLVED {{s}}"
"""
vf = LEAN / ".lake" / "Verify.lean"
vf.parent.mkdir(exist_ok=True)
vf.write_text(verify)
r = subprocess.run(["lake", "env", "lean", str(vf)], cwd=LEAN, capture_output=True, text=True)
outp = r.stdout + r.stderr
solved = re.findall(r"^VERIFY_SOLVED (\S+)$", outp, flags=re.M)
bad = re.findall(r"^VERIFY_BAD (.+)$", outp, flags=re.M)
nthm = re.findall(r"^VERIFY_THEOREMS (\d+)$", outp, flags=re.M)
if r.returncode != 0 or not nthm:
    print(outp[-3000:]); print("FAIL: verifier did not run"); sys.exit(1)
for b in bad: print("FAIL:", b)
result = {"ok": not bad, "theorems": int(nthm[0]), "solved": sorted(set(solved)) if not bad else [],
          "proof_files": [f"lean/WilyCoyote/Proofs/{m.split('.')[-1]}.lean" for m in modules]}
print(f"checked {result['theorems']} theorems; solved targets: {', '.join(result['solved']) or 'none'}")
if out_json: pathlib.Path(out_json).write_text(json.dumps(result, indent=1))
sys.exit(0 if not bad else 1)
