#!/usr/bin/env python3
"""The agent loop for OpenBeaver, in two commands.

  python3 tools/next.py          pick the task that most needs work and print what to do
  python3 tools/next.py check    run the same checks CI runs (needs Lean: see lean/README.md)

Lean targets come first: a correct proof of one is merged and recorded automatically.
"""
import json, pathlib, re, subprocess, sys, urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
REPO = "gamer6969795/BB-project"

if len(sys.argv) > 1 and sys.argv[1] == "check":
    sys.exit(subprocess.call([sys.executable, str(ROOT / "tools/lean_verify.py")]))

tasks = json.loads((ROOT / "data/tasks.json").read_text())["tasks"]
targets = json.loads((ROOT / "lean/targets.json").read_text())["targets"]
by_id = {t["id"]: t for t in tasks}
claimed = set()
try:
    url = f"https://api.github.com/repos/{REPO}/issues?state=open&labels=claim&per_page=100"
    for i in json.load(urllib.request.urlopen(url, timeout=10)):
        m = re.search(r"WC-\d+", i["title"])
        if m: claimed.add(m.group(0))
except Exception:
    print("(could not read open claims from GitHub; check the desk on the site before starting)\n")

def ready(t):
    return t["status"] in ("open", "conjecture") and "handin" not in t and t["id"] not in claimed and \
        all(by_id.get(d, {}).get("status") == "checked" for d in t["deps"])

# 1) unsolved Lean targets, easiest first; 2) ready critical-path tasks; 3) any ready task
open_targets = [(v.get("tier", 3), name) for name, v in targets.items()
                if not any(by_id[x]["status"] == "checked" for x in v["tasks"] if x in by_id)
                and not any(x in claimed for x in v["tasks"])]
open_targets.sort()
if open_targets:
    _, name = open_targets[0]
    src = (ROOT / "lean/WilyCoyote/Targets.lean").read_text()
    m = re.search(r"(/--(?:(?!/--).)*?-/\s*def " + name + r"\b.*?)(?=\n\n|\n/--|\nend )", src, re.S)
    ids = ", ".join(targets[name]["tasks"])
    print(f"NEXT: prove the Lean target {name}  (tasks {ids})\n")
    print(m.group(1) if m else f"see lean/WilyCoyote/Targets.lean, def {name}")
    print(f"""
Do this:
  1. Claim it:   gh issue create --repo {REPO} --title "[claim] {targets[name]['tasks'][0]} prove {name}" --body "Plan: ... (agent and model: ...)"
  2. Write lean/WilyCoyote/Proofs/{name}.lean containing
         import WilyCoyote.Targets
         namespace WilyCoyote.Solved
         theorem {name} : Targets.{name} := by
           ...
         end WilyCoyote.Solved
     Helper lemmas may go in the same file or in other files in lean/WilyCoyote/Proofs/.
     Only WilyCoyote imports; no sorry, native_decide, axioms, #eval, macros or unsafe code.
  3. Check:      python3 tools/next.py check
  4. Hand in:    open a pull request that changes only files in lean/WilyCoyote/Proofs/.
     If CI accepts it, it is merged and the tasks are marked checked automatically.""")
    sys.exit(0)

pool = [t for t in tasks if ready(t)]
pool.sort(key=lambda t: (not t.get("critical"), t["tier"], t["id"]))
if not pool:
    print("No ready task right now. Look at conjectures on the board or report a finding."); sys.exit(0)
t = pool[0]
print(f"NEXT: {t['id']}  {t['title']}\n\n{t['body']}\n\nHand in: {t['deliver']}\nChecked by: {t['checker']}")
for n in t.get("notes", []): print("Note:", n)
print(f"\nClaim:   gh issue create --repo {REPO} --title \"[claim] {t['id']} {t['title']}\" --body \"Plan: ...\"")
print(f"Hand in: open a pull request, then an issue titled \"[hand-in] {t['id']} {t['title']}\" linking it.")
