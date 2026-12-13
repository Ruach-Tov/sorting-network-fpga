# Checking Isabelle theories — use check.sh (prevents runaway poly processes)

## The problem
`isabelle process -T <Theory>` spawns a `poly` backend that does NOT reliably exit and
SURVIVES if its parent is killed. Running it repeatedly (once per lemma while iterating)
accumulates orphaned poly processes that burn CPU. On 2026-07-19, ~15 accumulated
overnight and drove the machine's load average to 31. (Reflection 84194139.)

## The fix: always check via ./check.sh
```
./check.sh DischargeCalculus              # check one theory
./check.sh DischargeCalculus CertificateA # check several
./check.sh --sweep                        # emergency: kill ALL stray poly now
TIMEOUT=300 ./check.sh BigTheory          # custom timeout (default 90s)
```

## Why it's safe (layered defenses)
1. **Startup sweep** — every run first kills any orphan left by a previous run, so
   leaks NEVER ACCUMULATE (accumulation was the actual failure). This is the key net.
2. **timeout -k** — hard cap (default 90s, kept below a typical 120s outer tool cap so
   the inner timeout fires first) with SIGKILL follow-up.
3. **during-run diff kill** — kills poly PIDs that appeared during this run.
4. **EXIT/INT/TERM trap** — sweeps on the way out if interrupted.
5. **final sweep** — unconditional safety net at the end.

## Honest limitation
A process cannot perfectly guarantee cleanup of a detached child if IT is SIGKILLed
mid-run. Defense #1 (startup sweep) makes this harmless: a single leaked poly may
survive until the next check.sh run, but leaks never pile up. If checking is done for a
while, run `./check.sh --sweep` once to clear any last straggler.

## Rule of thumb
- Iterating on a proof? Batch multiple lemmas into ONE theory file and check ONCE,
  rather than many `isabelle process` calls.
- Always check via `./check.sh`, never raw `isabelle process`, so the sweep runs.
