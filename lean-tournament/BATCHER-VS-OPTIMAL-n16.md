# Batcher (our ScheduleWeaver) vs catalog optimal-60, n=16 (2026-08-02)

Our ScheduleWeaver generates the canonical tournament schedule = Batcher, 63/10.
16 of the catalog's 60/10 networks share Batcher's EXACT prefix (L1, L2 identical, 16 comparators).
They diverge at L3 and the optimal saves 3 comparators (63 -> 60) in the "optimal parts".

## WHERE THEY DIVERGE: span profile (b-a per comparator = reach)
  L   batcher spans              optimal spans
  1   1 1 1 1 1 1 1 1            1 1 1 1 1 1 1 1     (SAME -- adjacent pairs)
  2   2 2 2 2 2 2 2 2            2 2 2 2 2 2 2 2     (SAME -- stride 2)
  3   1 1 1 1 4 4 4 4            4 4 4 4 4 4 12 12   <- DIVERGE
  4   4 4 4 4 8 8               4 4 4 4 8 8 8 8
  5   2 2 2 2                   1 1 3 4 4 5 9
  6   1 1 1 1 1 1               3 3 3 3 6 6
  7   8 8 8 8 8 8               2 2 3 3
  8   4 4 4 4                   2 2 2 2
  9   2 2 2 2 2 2               1 1 1 1 1
  10  1 1 1 1 1 1 1             1 1                 <- optimal finishes with only 2

## THE DIFFERENCE (the mechanism)
Batcher stays LOCAL: after the shared L1/L2, it merges small blocks first (L3 max-span 4), expanding
gradually, only reaching full-width span-8 compares at L7. It's a bottom-up recursive merge --
resolve locally, combine outward.

The optimal reaches GLOBALLY EARLY: L3 already has span-12 compares ((0,12),(3,15)) -- it compares
wires 12 apart on the third layer, resolving cross-width relationships immediately. By doing the wide
compares EARLY (L3-L4 span up to 12), it needs FEWER clean-up compares later: its finish is flat
(L10 = just 2 comparators (6,7)(8,9), the median) where Batcher's L10 still has 7.

## THE READING
Batcher = gradual outward merge (local-first, wide-late). Optimal = wide-early, flat-finish. The
3-comparator saving comes from resolving long-range order early so the tail collapses -- the same
"pack the finish, few bypasses" property the depth-optimal analysis found. Batcher spreads its wide
compares across L3-L9; the optimal front-loads them (L3-L6) and coasts to a 2-comparator finish.
Both share the tournament PREFIX; they differ in the MERGE STRATEGY -- Batcher's canonical repechage
vs the optimal's front-loaded wide resolution.
