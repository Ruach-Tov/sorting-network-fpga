import Tournament
open Tournament
def main : IO Unit := do
  match search 8 12 12 (adjacentLayer 8 ++ [(0,2),(1,3),(4,6),(5,7)]) with
  | some net => IO.println s!"n=8: {net.length} comparators, sorts={networkSorts 8 net}"
  | none => IO.println "n=8: none"
