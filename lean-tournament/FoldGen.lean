/-
  FoldGen.lean — the all-Lean generator (Heath, 2026-08-03: "all-lean toolchain, no FFI").

  Ports the WORKING fold-first generator (runs/emit_t0fold_atlas.py + suffixgen.py) to pure Lean --
  NOT ScheduleWeaver (which is Batcher, caps at 63). The fold-first method reaches 60/10.

  State: the pure-Lean discharge ledger (DischargeState) -- provable-order transitive closure. No BDD,
  no 2^n, no FFI. "Sorted" = every pair settled = settledPairs = C(n,2).

  Fixed fold-first prefix (Heath's):
    L1  F      (i, n-1-i)
    L2  F.F    fold each half
    L3  HEAD (0,2)(1,3)(12,14)(13,15) + a tiling stride on the middle eight (S1/S2/S4)
  Then a search over candidate layers completes to size-optimal.

  BUILD RUNG BY RUNG, cross-checked vs the Python generator:
    R1  the fixed prefix + "does a layer make progress / is it sorted" on the discharge state.  (here)
    R2  candidate-layer enumeration (the move alphabet) from the discharge state.
    R3  the search (walk) that completes the prefix to a sorter.
    R4  reproduce a known fold-first 60/10; then census all completions.
-/
import DischargeState
namespace FoldGen
open DischargeState Tournament

/-- C(n,2): the number of ordered pairs a complete sorter must settle. -/
def targetPairs (n : Nat) : Nat := n * (n - 1) / 2

/-- Fully sorted iff the discharge ledger has settled every pair. -/
def isSorted (n : Nat) (s : State) : Bool :=
  (settledPairs n s).length == targetPairs n

/-- The fold-first prefix for n=16 (Heath's), with the S1 tiling stride on the middle eight. -/
def prefix16_S1 : List Network :=
  [ [(0,15),(1,14),(2,13),(3,12),(4,11),(5,10),(6,9),(7,8)]          -- L1  F
  , [(0,7),(1,6),(2,5),(3,4),(8,15),(9,14),(10,13),(11,12)]          -- L2  F.F
  , [(0,2),(1,3),(12,14),(13,15),(4,5),(6,7),(8,9),(10,11)]          -- L3  HEAD + S1
  ]

/-- Apply a list of layers to a fresh discharge state. -/
def runLayers (n : Nat) (layers : List Network) : State :=
  layers.foldl (fun s lay => lay.foldl (fun s' c => applyComp n c s') s) (init n)

/-- Does applying `lay` to state `s` settle at least one NEW pair (make progress)? -/
def makesProgress (n : Nat) (s : State) (lay : Network) : Bool :=
  let before := (settledPairs n s).length
  let after := (settledPairs n (lay.foldl (fun s' c => applyComp n c s') s)).length
  after > before

-- R1 smoke tests.
#eval targetPairs 16                                   -- 120
#eval (settledPairs 16 (runLayers 16 prefix16_S1)).length   -- pairs settled after the fold-first prefix
#eval isSorted 16 (runLayers 16 prefix16_S1)          -- false (prefix alone is not a full sorter)

end FoldGen
