import Tournament
open Tournament
def main : IO Unit := do
  IO.println "n=16 search starting..."
  match search 16 150 20 (adjacentLayer 16 ++ stride2Layer16) with
  | some net => IO.println s!"n=16: {net.length} comparators, sorts={networkSorts 16 net}"
  | none => IO.println "n=16: no network found in budget"
