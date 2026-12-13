import Tournament
open Tournament
-- state after L1 (stride-1 adjacent) then L2 (stride-2):
def stateAfterL2 : List Vec :=
  stepReach stride2Layer16 (stepReach (adjacentLayer 16) (initReach 16))
-- the classes at this point
#eval s!"classes = {classesOf stateAfterL2 16}"
-- how many candidate L3 layers does my search consider?
#eval s!"within-class candidates (wellFormed): {((withinClassLayers (classesOf stateAfterL2 16)).filter wellFormed).length}"
#eval s!"braid candidates (wellFormed, nonempty): {((braidLayers (classesOf stateAfterL2 16)).filter (fun L => L != [] && wellFormed L)).length}"
#eval s!"TOTAL allCandidates (deduped): {(allCandidates 16 stateAfterL2).length}"
-- per-class option counts (where the freedom lives)
#eval s!"per-class stride options: {(classesOf stateAfterL2 16).map (fun c => (c.length, (classStrideOptions c).length))}"
