import Tournament
open Tournament
#eval match search 8 12 12 (adjacentLayer 8 ++ [(0,2),(1,3),(4,6),(5,7)]) with
      | some net => s!"n=8: {net.length} comparators, sorts={networkSorts 8 net}"
      | none => "no network found in budget"
