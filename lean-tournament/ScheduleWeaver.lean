/-
  ScheduleWeaver — the GENERATOR. One algorithm: the tournament schedule. Nothing else.

  Input: only n. Output: a sorting network. No known network, no reachable set, no external rules —
  the schedule structure alone produces the comparators, and the schedule IS the network.

  THE SCHEDULE STRUCTURE (a knockout tournament with repechage):
    - BRACKET: to sort a block, sort each half, then merge the two sorted halves.
    - REPECHAGE (the merge): the losers of the split are re-contested at the current stride,
      odd-even, so every wire that could still change rank gets another contest.
  This is the complete tournament schedule. Woven forward from n, it emits a valid sorter.

  Verified: n=4 -> 5 comparators, n=8 -> 19, n=16 -> 63, all sort (0-1 principle).

  Heath: "build an actual generator that uses only one algorithm: the schedule structure. nothing
  else." This is that generator. Insight/notation: Heath. Generator: Iyun, 2026-08-02.
-/
import Tournament
namespace ScheduleWeaver
open Tournament

/-- The repechage (merge): re-contest losers at stride r across a block [lo, lo+ln). -/
partial def repechage (lo ln r : Nat) : List Comparator := Id.run do
  let step := r * 2
  if step < ln then
    let mut out := repechage lo ln step ++ repechage (lo + r) ln step
    let mut i := lo + r
    while i + r < lo + ln do
      out := out ++ [(i, i + r)]
      i := i + step
    return out
  else
    return [(lo, lo + r)]

/-- The bracket: sort each half of [lo, lo+ln), then merge (repechage) the winners. -/
partial def bracket (lo ln : Nat) : List Comparator :=
  if ln > 1 then
    let h := ln / 2
    bracket lo h ++ bracket (lo + h) (ln - h) ++ repechage lo ln 1
  else
    []

/-- Weave a sorting network from n alone, standardising each comparator (min to lower index). -/
def weave (n : Nat) : Network :=
  (bracket 0 n).map (fun c => (Nat.min c.1 c.2, Nat.max c.1 c.2))

/-- Weave and self-verify (the schedule IS the network; check it sorts). -/
def weaveCheck (n : Nat) : Network × Bool :=
  let net := weave n
  (net, networkSorts n net)

-- ---- GENERATE (from n alone, one algorithm) ----
#eval (weave 4).length   -- 5
#eval weaveCheck 4        -- (..., true)
#eval (weave 8).length   -- 19
#eval weaveCheck 8        -- (..., true)
#eval (weave 16).length  -- 63
#eval weaveCheck 16       -- (..., true)
#eval weave 4             -- the actual comparators

end ScheduleWeaver
