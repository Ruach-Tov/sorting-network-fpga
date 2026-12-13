/-
  TourneySchedule — stream Heath's tournament-schedule notation from a network.

  Per wire, at each layer, a TOKEN records which tournament it contested and which side it took:
      1: 0.max -> 0.min -> 1.min -> 1.min -> Z.min
  where <tier>.<side>:  tier = tournament DEPTH (how many contests won at this level),
                        side = min / max (which half it fell into).
  Marks between tokens:
      ->   a normal advance (contested this layer, moved on)
      ~    BYPASS  — the wire was LIVE but IDLE this layer (a contest it could have had,
                    not advanced; Heath's word: bypass, the competitor goes BY the round).
      =    SETTLED — the wire's rank is fixed; nothing remains to contest.
  With bypasses recorded, every wire's history has length = depth, and the columns align:
  column k is layer k for every wire. Bypasses track depth (Heath: DEPTH IS DRIVEN BY BYPASSES).

  Grammar/insight: Heath Hunnicutt (hypnogogic, 2026-08-02). Lean generator: Iyun.
-/
import Tournament
namespace TourneySchedule
open Tournament

/-- A wire's status at a layer boundary. -/
inductive Mark where
  | advance   -- -> contested and moved
  | bypass    -- ~  live but idle this layer
  | settled   -- =  rank fixed, nothing to contest
  deriving Repr, BEq

def Mark.glyph : Mark → String
  | .advance => "->"
  | .bypass  => "~"
  | .settled => "="

/-- One wire's token this layer: (tier, side). side true = min, false = max. -/
structure Token where
  tier : Nat
  isMin : Bool
  deriving Repr, BEq

def Token.render (t : Token) (maxTier : Nat) : String :=
  let tierStr := if t.tier ≥ maxTier then "Z" else toString t.tier
  s!"{tierStr}.{if t.isMin then "min" else "max"}"

/-- The rank-window of each wire given the reachable set: (below, n-1-above). -/
def windowOf (S : List Vec) (n w : Nat) : Nat × Nat :=
  let forcedLE := fun (a b : Nat) =>
    S.all (fun v => match v[a]?, v[b]? with | some x, some y => (!x) || y | _,_ => true)
  let below := (List.range n).countP (fun u => u ≠ w && forcedLE u w && !(forcedLE w u))
  let above := (List.range n).countP (fun u => u ≠ w && forcedLE w u && !(forcedLE u w))
  (below, n - 1 - above)

/-- Is wire w settled (window closed to a point)? -/
def isSettled (S : List Vec) (n w : Nat) : Bool :=
  let (lo, hi) := windowOf S n w
  lo == hi

/-- Which wires does a layer (list of comparators) actively touch? -/
def touched (layer : List Comparator) : List Nat :=
  layer.foldl (fun acc (c : Comparator) => c.1 :: c.2 :: acc) []

/-- Greedily split a flat network into disjoint parallel layers. -/
def toLayers (net : Network) : List (List Comparator) := Id.run do
  let mut layers : List (List Comparator) := []
  let mut cur : List Comparator := []
  let mut used : List Nat := []
  for c in net do
    if used.contains c.1 || used.contains c.2 then
      layers := layers ++ [cur]; cur := [c]; used := [c.1, c.2]
    else
      cur := cur ++ [c]; used := c.1 :: c.2 :: used
  if !cur.isEmpty then layers := layers ++ [cur]
  return layers

/-- Integer log2 (floor), fuel-bounded (structural on fuel). -/
def ilog2Fuel : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | _, 1 => 0
  | fuel+1, n => 1 + ilog2Fuel fuel (n / 2)
def ilog2 (n : Nat) : Nat := ilog2Fuel n n

/-- Compute the tier/side token for a wire from its window: tier grows as the window narrows toward
    an extreme; side = which half of its remaining range the wire sits in. A simple, monotone reading:
    tier = number of rank-halvings the window has undergone (⌈lg n⌉ - ⌈lg(width+1)⌉); side = whether
    the window's center is in the lower (min) or upper (max) half of the full range. -/
def tokenOf (S : List Vec) (n w : Nat) : Token :=
  let (lo, hi) := windowOf S n w
  let width := hi - lo + 1
  -- tier: how many times the class has split (0 = full, up to lg n). Approx via width.
  let tier := (ilog2 (max 1 n)) - (ilog2 (max 1 width))
  -- side: is the window's midpoint in the lower half of [0, n-1]?
  let isMin := (lo + hi) < (n - 1)
  { tier := tier, isMin := isMin }

/-- Stream the schedule: for each layer, the per-wire (token, mark). Returns rows aligned by wire. -/
def schedule (n : Nat) (net : Network) : List (List (Token × Mark)) := Id.run do
  let layers := toLayers net           -- assume Tournament groups net into disjoint layers
  let mut rows : List (List (Token × Mark)) := []
  let mut pre : Network := []
  for layer in layers do
    let Sbefore := (initReach n).map (fun v => pre.foldl (fun a c => applyComp c a) v)
    pre := pre ++ layer
    let Safter := (initReach n).map (fun v => pre.foldl (fun a c => applyComp c a) v)
    let touch := touched layer
    let row := (List.range n).map (fun w =>
      let tok := tokenOf Safter n w
      let mark :=
        if isSettled Safter n w then Mark.settled
        else if touch.contains w then Mark.advance
        else Mark.bypass
      (tok, mark))
    rows := rows ++ [row]
  return rows

/-- Render one wire's full history line: "w: t0 m0 t1 m1 ... " (columns aligned by layer). -/
def renderWire (n w : Nat) (rows : List (List (Token × Mark))) : String := Id.run do
  let mt := ilog2 (max 1 n)
  let mut parts : List String := [s!"{w}:"]
  for row in rows do
    match row[w]? with
    | some (tok, mark) => parts := parts ++ [tok.render mt, mark.glyph]
    | none => pure ()
  return String.intercalate " " parts

/-- Render the whole schedule, one line per wire. -/
def render (n : Nat) (net : Network) : String := Id.run do
  let rows := schedule n net
  let mut out : List String := []
  for w in List.range n do
    out := out ++ [renderWire n w rows]
  return String.intercalate "\n" out

-- ---- STREAM for n=4, n=8, n=16 ----
-- n=4 optimal (s2/s1/s1): (0,2)(1,3)(0,1)(2,3)(1,2)
#eval IO.println "=== n=4  s2/s1/s1 ==="
#eval IO.println (render 4 [(0,2),(1,3),(0,1),(2,3),(1,2)])
#eval IO.println "=== n=8  Heath 19/6 ==="
#eval IO.println (render 8 [(0,1),(2,3),(4,5),(6,7),(0,2),(1,3),(4,6),(5,7),(0,4),(1,5),(2,6),(3,7),(1,4),(3,6),(2,4),(3,5),(1,2),(3,4),(5,6)])
-- #eval IO.println "=== n=16 60/10 (catalog) ===" (works but O(2^16); needs per-layer-reach cache)
-- n=16 render disabled pending per-layer-reach optimization (see note)

end TourneySchedule
