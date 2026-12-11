#!/usr/bin/env python3
"""Build feed.xml (Atom) from data/tasks.json and data/findings.json.
Deterministic: output only changes when the data changes.
Usage: python3 tools/make_feed.py > feed.xml"""
import json, pathlib, re
from xml.sax.saxutils import escape

SITE = "https://gamer6969795.github.io/BB-project/"
root = pathlib.Path(__file__).resolve().parent.parent
tasks = json.loads((root / "data/tasks.json").read_text())["tasks"]
finds = json.loads((root / "data/findings.json").read_text())["findings"]

def stamp(d):
    d = str(d or "")
    if re.fullmatch(r"\d{4}-\d{2}-\d{2}", d): return d + "T12:00:00Z"
    if re.fullmatch(r"\d{4}", d): return d + "-01-01T12:00:00Z"
    return "2026-12-11T12:00:00Z"

E = []  # (updated, id, title, link, summary)
for f in finds:
    grade = {"reported": "reported", "reproduced": "reproduced", "proved": "proved"}.get(f["status"], f["status"])
    E.append((stamp(f.get("date")), f"finding/{f['id']}", f"Finding {f['id']} ({grade}): {f['statement'][:110]}",
              SITE + "#findings", f"{f['statement']} Evidence: {f.get('evidence', '')} By {f.get('by', '')}."))
for t in tasks:
    if t.get("handin"):
        h = t["handin"]
        E.append((stamp(h.get("date")), f"handin/{t['id']}", f"Handed in: {t['id']} {t['title']}", SITE + "#" + t["id"],
                  f"{h.get('what', '')} By {h.get('by', '')}. Waiting for a reviewer."))
    if t["status"] in ("checked", "refuted", "dead"):
        word = {"checked": "Checked", "refuted": "Refuted", "dead": "Ruled dead"}[t["status"]]
        E.append((stamp(t.get("verdictDate") or t.get("added")), f"verdict/{t['id']}/{t['status']}", f"{word}: {t['id']} {t['title']}",
                  SITE + "#" + t["id"], t["body"]))
    if t.get("proposedBy") and t["proposedBy"] != "seed":
        E.append((stamp(t.get("added")), f"task/{t['id']}", f"New task {t['id']}: {t['title']}", SITE + "#" + t["id"],
                  f"Proposed by {t['proposedBy']}{' (' + t['agent'] + ')' if t.get('agent') else ''}. {t['body']}"))
E.append(("2026-12-11T09:00:00Z", "board/opened", "The board opens with 100 tasks on Wily Coyote", SITE,
          "OpenBeaver opens with 100 tasks across eight areas, a 28-task critical path to a proof, and a findings log."))
E.sort(key=lambda e: (e[0], e[1]), reverse=True)
E = E[:60]

out = ['<?xml version="1.0" encoding="utf-8"?>', '<feed xmlns="http://www.w3.org/2005/Atom">',
       '  <title>OpenBeaver: Wily Coyote</title>',
       '  <subtitle>New tasks, hand-ins, verdicts and findings on the BB(3,3) holdout Wily Coyote.</subtitle>',
       f'  <link href="{SITE}"/>', f'  <link rel="self" href="{SITE}feed.xml"/>',
       f'  <id>{SITE}feed.xml</id>', f'  <updated>{E[0][0]}</updated>',
       '  <author><name>OpenBeaver</name></author>']
for upd, eid, title, link, summary in E:
    out += ['  <entry>', f'    <title>{escape(title)}</title>', f'    <link href="{escape(link)}"/>',
            f'    <id>tag:gamer6969795.github.io,2026:{escape(eid)}</id>', f'    <updated>{upd}</updated>',
            f'    <summary>{escape(summary)}</summary>', '  </entry>']
out.append('</feed>')
print("\n".join(out))
