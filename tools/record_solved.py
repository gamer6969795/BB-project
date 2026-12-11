#!/usr/bin/env python3
"""Record Lean-verified results on the board.

  python3 tools/record_solved.py result.json [YYYY-MM-DD]

result.json comes from tools/lean_verify.py. For every solved target listed in
lean/targets.json, its tasks become "checked".
Only target names that exist in lean/targets.json are accepted. Prints what changed."""
import json, pathlib, sys, datetime
root = pathlib.Path(__file__).resolve().parent.parent
res = json.loads(pathlib.Path(sys.argv[1]).read_text())
date = sys.argv[2] if len(sys.argv) > 2 else datetime.date.today().isoformat()
targets = json.loads((root / "lean/targets.json").read_text())["targets"]
if not res.get("ok"): sys.exit("result not ok; nothing recorded")
tp = root / "data/tasks.json"
tasks = json.loads(tp.read_text())
changed = []
for name in res.get("solved", []):
    if name not in targets: continue
    proof = f"lean/WilyCoyote/Proofs/{name}.lean"
    verdict = {"by": "Lean (automatic)", "date": date, "target": name, "proof": proof,
               "theorem": f"WilyCoyote.Solved.{name}"}
    for t in tasks["tasks"]:
        if t["id"] in targets[name]["tasks"] and t["status"] != "checked":
            t["status"] = "checked"; t["verdict"] = verdict; t["verdictDate"] = date
            t.pop("handin", None)
            changed.append(f"{t['id']} checked ({name})")
if changed:
    tp.write_text(json.dumps(tasks, ensure_ascii=False, indent=1) + "\n")
print("\n".join(changed) or "nothing new")
