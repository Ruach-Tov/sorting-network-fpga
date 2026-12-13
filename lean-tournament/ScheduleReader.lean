/-
  ScheduleReader — transcribes a network's tournament schedule (a VERIFIER) for Heath's tournament-schedule notation.

  ROLE: this READS a finished network and TRANSCRIBES its tournament schedule -- it is a VERIFIER
  (transcribing the transcript, Heath), NOT a generator. It takes a network as input and reads back
  the per-wire tier/side/skip record. The GENERATOR direction (n -> schedule = network, no input)
  is the separate ScheduleWeaver, to be built. Reader(Weaver(n)) confirming the weave sorts is the
  verifier/generator duality of the discharge project.

  Pure accumulator (no reachable set, no windowOf): each wire carries a running tier; each layer
  writes ONE token per wire so columns align at depth; a layer not taking a wire writes SKIP.

      0: 0.min ->- 1.min ->- 2.min ->- 3.skip ->- 3.skip ->- 3.skip

  Token <tier>.<side>:
    tier  = number of contests this wire has entered so far (its tournament depth).
    side  = FORWARD-LOOKING: min = "after the next sortop this wire will hold a min-result"; max resp.
            Read directly from the comparator: for (a,b) with a<b, min->a, max->b.
    skip  = this layer does not take this wire (it goes by the round). Distinct from an advance.

  O(comparators), not O(2^n): the comparator itself declares min/max by index; the tier is a running
  count. Scales to any n. This accumulator can also DRIVE placement (pair complementary next-roles),
  making record and generate one state — the bridge to the discharge-calculus project.

  Notation & insight: Heath Hunnicutt. Generator: Iyun, 2026-08-02.
-/
import Tournament
namespace ScheduleReader
open Tournament

/-- A per-wire, per-layer token. -/
inductive Tok where
  | contest (tier : Nat) (isMin : Bool)   -- tier.min / tier.max (forward-looking side)
  | skip    (tier : Nat)                  -- tier.skip
  deriving Repr, BEq

/-- Render a token; the terminal tier renders as "Z". -/
def Tok.render (t : Tok) (maxTier : Nat) : String :=
  let tierStr := fun (k : Nat) => if k ≥ maxTier then "Z" else toString k
  match t with
  | .contest tier isMin => s!"{tierStr tier}.{if isMin then "min" else "max"}"
  | .skip tier          => s!"{tierStr tier}.skip"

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

/-- Weave the schedule: pure accumulator. rows[layer] : wire → Tok. One token per wire per layer. -/
def weave (n : Nat) (net : Network) : List (List Tok) := Id.run do
  let layers := toLayers net
  let mut tier : Array Nat := Array.replicate n 0
  let mut rows : List (List Tok) := []
  for layer in layers do
    -- which wires this layer touches, and their forward side (min=lower index, max=higher)
    let mut sideOf : Array (Option Bool) := Array.replicate n none
    for c in layer do
      let lo := Nat.min c.1 c.2
      let hi := Nat.max c.1 c.2
      sideOf := (sideOf.set! lo (some true)).set! hi (some false)
    -- write one token per wire at its CURRENT tier
    let row := (List.range n).map (fun w =>
      match sideOf[w]! with
      | some isMin => Tok.contest (tier[w]!) isMin
      | none       => Tok.skip (tier[w]!))
    rows := rows ++ [row]
    -- advance tiers for touched wires
    for w in List.range n do
      if (sideOf[w]!).isSome then tier := tier.set! w (tier[w]! + 1)
  return rows

/-- Max tier reached (for rendering the terminal as Z). -/
def maxTierOf (rows : List (List Tok)) : Nat :=
  rows.foldl (fun m row => row.foldl (fun m2 t =>
    match t with | .contest k _ => Nat.max m2 k | .skip k => Nat.max m2 k) m) 0

/-- Render one wire's line, columns aligned (one token per layer). -/
def renderWire (w : Nat) (rows : List (List Tok)) (mt : Nat) : String := Id.run do
  let mut toks : List String := []
  for row in rows do
    match row[w]? with
    | some t => toks := toks ++ [t.render mt]
    | none => pure ()
  return s!"{w}: " ++ String.intercalate " ->- " toks

/-- Render the whole woven schedule. -/
def render (n : Nat) (net : Network) : String := Id.run do
  let rows := weave n net
  let mt := maxTierOf rows
  let mut out : List String := []
  for w in List.range n do
    out := out ++ [renderWire w rows mt]
  return String.intercalate "\n" out

-- ---- STREAM (accumulator: fast at every n) ----
#eval IO.println "=== n=4  s2/s1/s1 ==="
#eval IO.println (render 4 [(0,2),(1,3),(0,1),(2,3),(1,2)])
#eval IO.println "=== n=8  Heath 19/6 ==="
#eval IO.println (render 8 [(0,1),(2,3),(4,5),(6,7),(0,2),(1,3),(4,6),(5,7),(0,4),(1,5),(2,6),(3,7),(1,4),(3,6),(2,4),(3,5),(1,2),(3,4),(5,6)])
#eval IO.println "=== n=16  60/10 (catalog) -- accumulator, instant ==="
#eval IO.println (render 16 [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(0,2),(1,3),(4,6),(5,7),(8,10),(9,11),(12,14),(13,15),(0,12),(1,5),(2,6),(3,15),(4,8),(7,11),(9,13),(10,14),(0,4),(1,9),(2,10),(3,7),(5,13),(6,14),(8,12),(11,15),(1,2),(3,12),(4,8),(5,10),(6,9),(7,11),(13,14),(1,4),(2,8),(3,6),(7,13),(9,12),(11,14),(2,4),(5,8),(7,10),(11,13),(3,5),(6,8),(7,9),(10,12),(3,4),(5,6),(7,8),(9,10),(11,12),(6,7),(8,9)])

#eval IO.println "=== n=32  best-known 185 -- accumulator ==="
#eval IO.println (render 32 [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(26,27),(28,29),(30,31),(0,2),(1,3),(4,6),(5,7),(8,10),(9,11),(12,14),(13,15),(16,18),(17,19),(20,22),(21,23),(24,26),(25,27),(28,30),(29,31),(0,4),(1,5),(2,6),(3,7),(8,12),(9,13),(10,14),(11,15),(16,20),(17,21),(18,22),(19,23),(24,28),(25,29),(26,30),(27,31),(0,8),(1,9),(2,10),(3,11),(4,12),(5,13),(6,14),(7,15),(16,24),(17,25),(18,26),(19,27),(20,28),(21,29),(22,30),(23,31),(0,16),(1,8),(2,4),(3,12),(5,10),(6,9),(7,14),(11,13),(15,31),(17,24),(18,20),(19,28),(21,26),(22,25),(23,30),(27,29),(1,2),(3,5),(4,8),(6,22),(7,11),(9,25),(10,12),(13,14),(17,18),(19,21),(20,24),(23,27),(26,28),(29,30),(1,17),(2,18),(3,19),(4,20),(5,10),(7,23),(8,24),(11,27),(12,28),(13,29),(14,30),(21,26),(3,17),(4,16),(5,21),(6,18),(7,9),(8,20),(10,26),(11,23),(13,25),(14,28),(15,27),(22,24),(1,4),(3,8),(5,16),(7,17),(9,21),(10,22),(11,19),(12,20),(14,24),(15,26),(23,28),(27,30),(2,5),(7,8),(9,18),(11,17),(12,16),(13,22),(14,20),(15,19),(23,24),(26,29),(2,4),(6,12),(9,16),(10,11),(13,17),(14,18),(15,22),(19,25),(20,21),(27,29),(5,6),(8,12),(9,10),(11,13),(14,16),(15,17),(18,20),(19,23),(21,22),(25,26),(3,5),(6,7),(8,9),(10,12),(11,14),(13,16),(15,18),(17,20),(19,21),(22,23),(24,25),(26,28),(3,4),(5,6),(7,8),(9,10),(11,12),(13,14),(15,16),(17,18),(19,20),(21,22),(23,24),(25,26),(27,28)])

end ScheduleReader
