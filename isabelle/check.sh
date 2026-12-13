#!/usr/bin/env bash
# check.sh — SAFE Isabelle theory checker. Cannot leave runaway poly processes,
# EVEN IF THE RUNNER ITSELF IS KILLED FROM OUTSIDE (e.g. an outer tool timeout).
#
# Problem: `isabelle process -T <Theory>` spawns a `poly` backend that does NOT exit
# after printing, and it SURVIVES if its parent is killed. Repeated/interrupted runs
# accumulate orphans burning CPU (load hit 31 on 2026-07-19; reflection 84194139).
#
# Defenses (layered so any one failing still cleans up):
#   1. `isabelle process` runs under `timeout -k` (hard cap, default 90s — kept BELOW
#      a typical 120s outer tool cap so our timeout fires first).
#   2. A `trap` on EXIT/INT/TERM sweeps poly orphans — fires if WE get killed.
#   3. A final unconditional sweep of any `poly ... use_thy` process.
#   4. `--sweep` mode for manual emergency cleanup.
#
# Usage:
#   ./check.sh Theory1 [Theory2 ...]
#   ./check.sh --sweep
#   TIMEOUT=300 ./check.sh Thy      # override (also raise the outer tool timeout!)

set -uo pipefail
TIMEOUT="${TIMEOUT:-90}"

# Match ONLY the real poly backend running a theory (not grep, not echo text).
POLY_RE='polyml-for-isabelle[^ ]*/bin/poly'

poly_pids() { ps -eo pid,args | grep -E "$POLY_RE" | grep -v ' grep ' | awk '{print $1}'; }

kill_pids() {
  local pids="$1"; [ -z "$pids" ] && return 0
  for p in $pids; do kill "$p" 2>/dev/null; done
  sleep 1
  for p in $pids; do kill -9 "$p" 2>/dev/null; done
}

sweep_all() {
  local pids; pids=$(poly_pids)
  if [ -n "$pids" ]; then
    [ "${1:-}" = "-q" ] || echo "sweeping poly PIDs: $(echo $pids | tr '\n' ' ')"
    kill_pids "$pids"
    [ "${1:-}" = "-q" ] || echo "swept."
  else
    [ "${1:-}" = "-q" ] || echo "no stray poly processes."
  fi
}

clean_heaps() {
  # STALE-HEAP TRAP (Bocher, 2026-07-19): Isabelle Draft sessions cache imports; after
  # editing an import chain, `-T` runs can report errors from CACHED versions at phantom
  # line numbers, or appear to hang. Clearing Draft heaps forces a fresh load.
  rm -rf ~/.isabelle/Isabelle2025/heaps/*/Draft* 2>/dev/null
  echo "cleared Draft heaps."
}

if [ "${1:-}" = "--sweep" ]; then sweep_all; exit 0; fi
if [ "${1:-}" = "--clean" ]; then clean_heaps; shift; fi
if [ "$#" -lt 1 ]; then echo "usage: $0 [--clean] Theory [...] | $0 --sweep"; exit 2; fi

# STARTUP SWEEP: kill any orphan left by a previous (possibly SIGKILLed) run. This is
# the self-healing net — even if a prior run leaked, the next one cleans it, so leaks
# never accumulate across runs (the accumulation is what drove load to 31).
sweep_all -q

# If we get killed (outer timeout, Ctrl-C), STILL try to sweep on the way out.
trap 'sweep_all -q' EXIT INT TERM

check_one() {
  local thy="$1"
  echo "=== checking $thy (timeout ${TIMEOUT}s) ==="
  local before; before=$(poly_pids | sort -u)

  local out rc
  # timeout -k → SIGKILL follow-up. (No setsid: keep poly in our tree so trap can reach it.)
  out=$(timeout -k 5 "$TIMEOUT" isabelle process -T "$thy" 2>&1); rc=$?

  # Kill any poly that appeared during this run (settle first — poly can linger post-return).
  sleep 1
  local after; after=$(poly_pids | sort -u)
  local new; new=$(comm -13 <(printf '%s\n' "$before") <(printf '%s\n' "$after"))
  kill_pids "$new"

  local errs; errs=$(printf '%s\n' "$out" | grep -c '\*\*\*')
  if [ "$rc" -eq 124 ]; then
    echo "FAIL: $thy (TIMEOUT ${TIMEOUT}s)"; return 1
  elif [ "$errs" -eq 0 ] && printf '%s\n' "$out" | grep -q 'val it = (): unit'; then
    echo "PASS: $thy"; return 0
  else
    echo "FAIL: $thy ($errs error markers)"
    printf '%s\n' "$out" | grep -E '\*\*\*|Failed|error:' | head -5; return 1
  fi
}

fail=0
for thy in "$@"; do check_one "$thy" || fail=1; done
sweep_all -q   # final safety net
exit "$fail"
