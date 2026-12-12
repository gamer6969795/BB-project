#!/usr/bin/env bash
# Hard 4 GB cap for every Lean invocation in this project (RSS-accurate, anonymous heap).
#
# Measured knobs (2026-12-07, Lean 4.33.1, Mathlib rev 0df444a3):
#   * `ulimit -v 4194304`: FALSE FAIL. A trivial `import Mathlib` dies instantly with
#     "failed to create thread" — VmPeak is ~12 GB because every .olean is mmap'd and
#     thread stacks are reserved.  Even 8 GiB AS fails, 16 GiB aborts.
#   * cgroup v2: mounted `ro`; no writable memory.max / cgroup.procs.  `systemd --user`
#     bus is absent, so `systemd-run -p MemoryMax=4G` fails ("Failed to connect to bus").
#   * `ulimit -m` (RLIMIT_RSS): silently ignored by Linux.
#   * Raw VmRSS watchdog: FALSE FAIL. Trivial `import Mathlib` peaks at 6.76 GB RSS of
#     which 6.05 GB is RssFile (clean, reclaimable mmap'd oleans) and only 0.24 GB is
#     RssAnon. Capping VmRSS at 4 GB kills every legitimate compile.
#   * `cgroup memory.max` would charge those same file pages but RECLAIM them under
#     pressure, so it behaves like an anonymous-heap cap, not a VmRSS cap.
# Therefore we cap **RssAnon** (unreclaimable anonymous heap, the thing that actually
# grew to ~13 GB and OOM-killed K=200), polling /proc/<pid>/status.  All lean threads
# share one process, so the main pid's counters cover the whole decide.
#
# Usage:  bash lean_capped.sh <timeout_seconds> <command...>
# Environment: DSH_LEAN_RSS_CAP_KB (default 4194304), DSH_CAP_POLL (default 0.1 s),
#              DSH_CAP_FIELD (default RssAnon; set VmRSS for a raw-RSS experiment).
# Emits `CAP_RESULT anon_peak_kb=... rss_peak_kb=... verdict=ok|rss|timeout|other exit=...`
set -u
CAP_KB="${DSH_LEAN_RSS_CAP_KB:-4194304}"
POLL="${DSH_CAP_POLL:-0.1}"
FIELD="${DSH_CAP_FIELD:-RssAnon}"
TO="$1"; shift
"$@" & pid=$!
apeak=0
rpeak=0
verdict=ok
while kill -0 "$pid" 2>/dev/null; do
  vals=$(awk -v f="$FIELD" '
    /^RssAnon:/{a=$2} /^VmRSS:/{r=$2} END{print a+0, r+0}' "/proc/$pid/status" 2>/dev/null || true)
  if [ -n "$vals" ]; then
    set -- $vals
    a=$1; r=$2
    [ "$a" -gt "$apeak" ] && apeak=$a
    [ "$r" -gt "$rpeak" ] && rpeak=$r
    case "$FIELD" in
      RssAnon) cur=$a ;; VmRSS) cur=$r ;; *) cur=0 ;;
    esac
    if [ "$cur" -gt "$CAP_KB" ]; then
      verdict=rss; kill -9 "$pid" 2>/dev/null || true; break
    fi
  fi
  sleep "$POLL"
done
wait "$pid"; ec=$?
if [ "$verdict" = ok ] && { [ "$ec" -eq 124 ] || [ "$ec" -eq 137 ] || [ "$ec" -eq 143 ]; }; then
  verdict=timeout
fi
echo "CAP_RESULT field=$FIELD anon_peak_kb=$apeak rss_peak_kb=$rpeak verdict=$verdict exit=$ec" >&2
exit "$ec"
