#!/usr/bin/env python3
"""Record Lean-verified results on the board.

  python3 tools/record_solved.py result.json [YYYY-MM-DD]

result.json comes from tools/lean_verify.py. For every solved target listed in
lean/targets.json, its tasks become "checked" and its finding becomes "proved".
Only target names that exist in lean/targets.json are accepted. Prints what changed."""
import json, pathlib, sys, datetime
root = pathlib.Path(__file__).resolve().parent.parent
res = json.loads(pathlib.Path(sys.argv[1]).read_text())
date = sys.argv[2] if len(sys.argv) > 2 else datetime.date.today().isoformat()
targets = json.loads((root / "lean/targets.json").read_text())["targets"]
if not res.get("ok"): sys.exit("result not ok; nothing recorded")
tp, fp = root / "data/tasks.json", root / "data/findings.json"
tasks, finds = json.loads(tp.read_text()), json.loads(fp.read_text())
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
    fid = targets[name].get("finding")
    for f in finds["findings"]:
        if f["id"] == fid and f["status"] != "proved":
            f["status"] = "proved"; f["provedDate"] = date
            f["evidence"] = f"Proved in Lean: WilyCoyote.Solved.{name} ({proof}), verified automatically. " + f.get("evidence", "")
            f.setdefault("files", []).append(proof)
            changed.append(f"{fid} proved ({name})")
if changed:
    tp.write_text(json.dumps(tasks, ensure_ascii=False, indent=1) + "\n")
    fp.write_text(json.dumps(finds, ensure_ascii=False, indent=1) + "\n")
print("\n".join(changed) or "nothing new")
