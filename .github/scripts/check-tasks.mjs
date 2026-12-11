// Validates data/tasks.json. Exits non-zero with a list of problems.
import fs from "node:fs";
const d = JSON.parse(fs.readFileSync("data/tasks.json", "utf8"));
const P = [], ids = new Map();
const STATUS = ["open", "conjecture", "checked", "refuted", "dead"];
for (const t of d.tasks) {
  if (ids.has(t.id)) P.push(`duplicate id ${t.id}`);
  ids.set(t.id, t);
  if (!STATUS.includes(t.status)) P.push(`${t.id}: bad status ${t.status}`);
  if (!d.areas.includes(t.area)) P.push(`${t.id}: unknown area ${t.area}`);
  if (!d.projects.some(p => p.id === t.project)) P.push(`${t.id}: unknown project ${t.project}`);
  if (![1, 2, 3, 4].includes(t.tier)) P.push(`${t.id}: tier must be 1-4`);
  for (const k of ["title", "body", "deliver", "checker"]) if (!t[k]) P.push(`${t.id}: missing ${k}`);
}
for (const t of d.tasks) for (const x of t.deps || []) if (!ids.has(x)) P.push(`${t.id}: unknown prerequisite ${x}`);
const st = {};
const visit = (id, path) => { if (st[id] === 2) return; if (st[id] === 1) { P.push(`cycle: ${[...path, id].join(" -> ")}`); return; }
  st[id] = 1; for (const x of ids.get(id)?.deps || []) visit(x, [...path, id]); st[id] = 2; };
for (const id of ids.keys()) visit(id, []);
if (P.length) { console.error(P.join("\n")); process.exit(1); }
console.log(`ok: ${d.tasks.length} tasks`);
