import Tournament
open Tournament

/-- Native entry point: run the tournament search at n=8 and n=16, report size + verified-sort.
    Compiled (not interpreted) so the n=16 reachable-set search runs fast. -/
def runOne (n width maxLayers : Nat) (pre : Network) : IO Unit := do
  match search n width maxLayers pre with
  | some net =>
      IO.println s!"n={n}: {net.length} comparators, sorts={networkSorts n net}"
  | none =>
      IO.println s!"n={n}: no network found within budget"

def main : IO Unit := do
  IO.println "Tournament-scheduler generator (Lean 4, native) — searching..."
  -- n=8: canonical prefix (adjacent + stride-2)
  runOne 8 12 12 (adjacentLayer 8 ++ [(0,2),(1,3),(4,6),(5,7)])
  -- n=16: Knuth canonical L1 + stride-2 L2, then search
  runOne 16 150 20 (adjacentLayer 16 ++ stride2Layer16)
