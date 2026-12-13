/-
  The Tournament-Scheduler Sorting-Network Generator — in Lean 4.
  Execution-first: real runnable code (#eval-able), built incrementally, verified-to-run
  at each step. On Heath Hunnicutt's structural account (tournament-generator.pdf, Mavdil);
  the shed=settled bridge rests on the Bishop Theorem (settled_conserved, dual-formalized).

  STEP 1: state + core operations. Core Lean 4 only (no Mathlib), so it compiles anywhere.
  Iyun, 2026-07-30.

  0-1 vectors are `List Bool` (length n). The reachable set is a de-duplicated `List (List Bool)`.
  (Explicit set — fine to n≈16; the ROBDD-backed state, STEP 6, is the scaling prerequisite.)
-/

namespace Tournament

abbrev Vec := List Bool          -- a 0-1 vector (length n)
abbrev Comparator := Nat × Nat   -- (i, j) with i < j: min→i, max→j
abbrev Layer := List Comparator  -- a parallel layer (disjoint wires)
abbrev Network := List Comparator

/-- Apply one comparator to a vector: put min on wire i, max on wire j.
    For Bool, min = and, max = or. Out-of-range indices leave the vector unchanged. -/
def applyComp (c : Comparator) (v : Vec) : Vec :=
  let (i, j) := c
  match v[i]?, v[j]? with
  | some a, some b =>
      let lo := a && b        -- min
      let hi := a || b        -- max
      (v.set i lo).set j hi
  | _, _ => v

/-- Apply a whole layer (left to right; for a well-formed layer the order is irrelevant). -/
def applyLayer (L : Layer) (v : Vec) : Vec :=
  L.foldl (fun acc c => applyComp c acc) v

/-- All 2^n zero-one vectors of length n. -/
def allVecs : Nat → List Vec
  | 0 => [[]]
  | n+1 => (allVecs n).flatMap (fun v => [false :: v, true :: v])

/-- The initial reachable set: all 2^n vectors. -/
def initReach (n : Nat) : List Vec := allVecs n

/-- Apply a layer to a whole reachable set, de-duplicating.
    (dedup keeps the set a set; explicit representation.) -/
def stepReach (L : Layer) (S : List Vec) : List Vec :=
  (S.map (applyLayer L)).eraseDups

/-- Is a vector sorted (all falses then all trues, i.e. non-decreasing as 0≤1)? -/
def isSortedVec (v : Vec) : Bool :=
  -- non-decreasing: never a true immediately before a false
  match v with
  | [] => true
  | _ =>
    (List.range (v.length - 1)).all (fun k =>
      match v[k]?, v[k+1]? with
      | some a, some b => (!a) || b   -- a ≤ b  (a→b false only when a=true,b=false)
      | _, _ => true)

/-- A reachable set is fully sorted iff every vector in it is sorted. -/
def allSorted (S : List Vec) : Bool := S.all isSortedVec

/-- Does a network sort all 2^n inputs? (0-1 principle: this ⟺ sorts everything.) -/
def networkSorts (n : Nat) (net : Network) : Bool :=
  allSorted ((initReach n).map (fun v => net.foldl (fun acc c => applyComp c acc) v))

-- ---- STEP 1 smoke tests (these #eval to confirm the code RUNS) ----

/-- The adjacent-pairs layer on n wires: (0,1),(2,3),... -/
def adjacentLayer (n : Nat) : Layer :=
  (List.range (n/2)).map (fun k => (2*k, 2*k+1))



-- ============================================================================
-- STEP 2: the tournament reading — rank-candidate sets, classes, tiers.
-- From tournament-generator.pdf Proposition (rank-candidate sets): wire w can hold
-- output rank r iff there exist v,u in S with popcount(v)=n-r-1, v_w=0 AND
-- popcount(u)=n-r, u_w=1. Computed directly from the 0-1 set, no simulation.
-- ============================================================================

/-- popcount = number of trues. -/
def popcount (v : Vec) : Nat := (v.filter id).length

/-- Can wire w hold output rank r, given reachable set S on n wires?
    (rank r = the r-th smallest; among n wires ranks 0..n-1.) -/
def canHoldRank (S : List Vec) (n w r : Nat) : Bool :=
  (S.any (fun v => popcount v == n - r - 1 && (v[w]? == some false))) &&
  (S.any (fun u => popcount u == n - r     && (u[w]? == some true)))

/-- R_r : the set of wires that can still hold rank r. -/
def rankCandidates (S : List Vec) (n r : Nat) : List Nat :=
  (List.range n).filter (fun w => canHoldRank S n w r)

/-- The CLASS signature of wire w: the sorted list of ranks it can occupy. -/
def wireClass (S : List Vec) (n w : Nat) : List Nat :=
  (List.range n).filter (fun r => canHoldRank S n w r)

/-- The TIER of wire w: distance from the nearer end of its rank range.
    tier 0 = can still hold the global min or max. -/
def wireTier (S : List Vec) (n w : Nat) : Nat :=
  let ranks := wireClass S n w
  match ranks with
  | [] => 0
  | _ =>
    let lo := ranks.foldl Nat.min (n-1)
    let hi := ranks.foldl Nat.max 0
    Nat.min lo (n - 1 - hi)

/-- Group wires into classes: wires with identical class-signatures. -/
def classesOf (S : List Vec) (n : Nat) : List (List Nat) :=
  let sigs := (List.range n).map (fun w => (w, wireClass S n w))
  let distinctSigs := (sigs.map Prod.snd).eraseDups
  distinctSigs.map (fun sig => (sigs.filter (fun p => p.2 == sig)).map Prod.fst)

-- ---- STEP 2 smoke tests ----
-- After the Knuth prefix (adjacent then stride-2) at n=16, the paper predicts 3 classes:
-- min-set {0,4,8,12}, middles {1,2,5,6,9,10,13,14}, max-set {3,7,11,15}.

/-- stride-2 layer within the standard grouping (paper L2). -/
def stride2Layer16 : Layer := [(0,2),(1,3),(4,6),(5,7),(8,10),(9,11),(12,14),(13,15)]




-- ============================================================================
-- STEP 3: the move vocabulary (paper §3). Per-class pairings from a small
-- structured family: STRIDE (Knuth/Floyd within a class), FOLD, and BRAID
-- (cross-class cyclic rotation — LITERAL, not a block offset; the loose reading
-- "could not generate the required layers at all", only the literal rotation does).
-- ============================================================================

/-- Re-index a class (a list of absolute wire indices) and produce STRIDE-s pairings:
    within blocks of 2s, pair local (k, k+s). Returns absolute-index comparators. -/
def stridePairs (cls : List Nat) (s : Nat) : List Comparator :=
  let m := cls.length
  let idxPairs := (List.range m).filterMap (fun k =>
    -- local k pairs with k+s when (k mod 2s) < s and k+s < m
    if (k % (2*s)) < s && k + s < m then some (k, k+s) else none)
  idxPairs.filterMap (fun (a, b) =>
    match cls[a]?, cls[b]? with
    | some wa, some wb => some (Nat.min wa wb, Nat.max wa wb)
    | _, _ => none)

/-- FOLD: pair local k with (m-1-k), the whole-class reversal fold. -/
def foldPairs (cls : List Nat) : List Comparator :=
  let m := cls.length
  (List.range (m/2)).filterMap (fun k =>
    match cls[k]?, cls[m-1-k]? with
    | some wa, some wb => some (Nat.min wa wb, Nat.max wa wb)
    | _, _ => none)

/-- BLOCKWISE FOLD: fold each contiguous block of size d (d ∣ m) independently. -/
def blockFoldPairs (cls : List Nat) (d : Nat) : List Comparator :=
  let m := cls.length
  (List.range (m/d)).flatMap (fun blk =>
    (List.range (d/2)).filterMap (fun k =>
      let a := blk*d + k
      let b := blk*d + (d-1-k)
      match cls[a]?, cls[b]? with
      | some wa, some wb => some (Nat.min wa wb, Nat.max wa wb)
      | _, _ => none))

/-- BRAID move (paper Definition, §3.3): for classes A,B of common size k and rotation r,
    pair a_i with b_{(i+r) mod k}. LITERAL cyclic rotation. Orientation: min/max normalized.
    Returned only if every pair uses distinct wires (liveness checked by caller). -/
def braidPairs (A B : List Nat) (r : Nat) : List Comparator :=
  let k := A.length
  if B.length != k then [] else
  (List.range k).filterMap (fun i =>
    match A[i]?, B[(i + r) % k]? with
    | some wa, some wb =>
        if wa == wb then none else some (Nat.min wa wb, Nat.max wa wb)
    | _, _ => none)

-- ---- STEP 3 smoke tests ----
-- The paper's layer-6 braid: classes [3,6,9] and [5,10,12], rotation 1, gives
-- (3,10),(5,9),(6,12) — index pairs (0,1),(2,0),(1,2) = b=(a+1) mod 3.
-- stride-2 on the middle class {1,2,5,6,9,10,13,14} (paper layer 3 middle):
-- fold on a 6-element class (paper layer 5 uses [3,5,6,9,10,12]:fold):



-- ============================================================================
-- STEP 4: candidate-layer enumeration + beam search (paper §4-5).
-- Per class, offer stride pairings (all s <= m/2) + fold. Take the disjoint union
-- across classes = a candidate layer. Plus braid moves between equal-size classes.
-- Beam search ranked by (|S|, size) — the crude objective, deliberately unchanged;
-- the VOCABULARY carries the knowledge, not the score (the paper's central thesis).
-- ============================================================================

/-- Divisor-indexed strides for a class of size m: all s with 1 <= s <= m/2.
    (Paper: "generate every s <= m/2, which includes all divisors".) -/
def classStrideOptions (cls : List Nat) : List (List Comparator) :=
  let m := cls.length
  let strides := (List.range (m/2)).map (fun k => k+1)   -- 1..m/2
  (strides.map (stridePairs cls)) ++ [foldPairs cls]

/-- Cartesian product of per-class pairing choices: one pairing per class, disjoint-unioned.
    Returns all candidate WITHIN-CLASS layers. -/
def withinClassLayers (classes : List (List Nat)) : List Layer :=
  let perClass := classes.map classStrideOptions
  -- cartesian product of the option-lists, unioning the chosen pairing from each class
  perClass.foldl (fun acc opts =>
    acc.flatMap (fun part => opts.map (fun choice => part ++ choice)))
    [([] : Layer)]

/-- A layer is well-formed if no wire is reused. -/
def wellFormed (L : Layer) : Bool :=
  let wires := L.flatMap (fun (a,b) => [a, b])
  wires.eraseDups.length == wires.length

/-- Score a candidate layer applied to state S: (|resulting reach|, layer size).
    Lower is better on both (fewer reachable vectors, then fewer comparators). -/
def scoreLayer (S : List Vec) (L : Layer) : Nat × Nat :=
  ((stepReach L S).length, L.length)

/-- One beam step: from a beam of (state, network) pairs, expand each by all well-formed
    within-class candidate layers, score, keep the best . -/
def beamStep (n width : Nat) (beam : List (List Vec × Network)) : List (List Vec × Network) :=
  let expanded := beam.flatMap (fun (S, net) =>
    let cands := (withinClassLayers (classesOf S n)).filter wellFormed
    cands.map (fun L => (stepReach L S, net ++ L)))
  -- sort by (|S|, size) ascending, keep width
  let sorted := expanded.toArray.qsort (fun a b =>
    let (sa, na) := (a.1.length, a.2.length)
    let (sb, nb) := (b.1.length, b.2.length)
    sa < sb || (sa == sb && na < nb))
  (sorted.toList).take width

-- ---- STEP 4 smoke tests ----
-- candidate within-class layers after the n=16 Knuth prefix (paper says 54 stride-uniform):
-- one beam step from that state (width 4): shows it produces scored successors:



-- ============================================================================
-- STEP 5: full search driver + braid expansion + verified-to-sort.
-- Within-class moves carry early layers; braid (cross-class) moves are ADDED to the
-- candidate set (needed from ~layer 7 when classes shrink, per the paper). We add braid
-- candidates between equal-size classes at all rotations, keeping only well-formed layers.
-- ============================================================================

/-- Braid candidate layers: for each pair of equal-size classes and each rotation,
    the braid pairing (as a standalone layer — combined with within-class in the beam). -/
def braidLayers (classes : List (List Nat)) : List Layer :=
  let pairs := classes.flatMap (fun A =>
    classes.filterMap (fun B =>
      if A.length == B.length && A != B && A.headD 0 < B.headD 0
      then some (A, B) else none))
  pairs.flatMap (fun (A, B) =>
    (List.range A.length).map (fun r => braidPairs A B r))

/-- Full candidate set: within-class layers, plus within-class combined with one braid. -/
def allCandidates (n : Nat) (S : List Vec) : List Layer :=
  let cls := classesOf S n
  let within := (withinClassLayers cls).filter wellFormed
  let braids := (braidLayers cls).filter (fun L => L != [] && wellFormed L)
  (within ++ braids).filter wellFormed |>.eraseDups

/-- Beam step using the FULL candidate set (within + braid). -/
def beamStepFull (n width : Nat) (beam : List (List Vec × Network)) : List (List Vec × Network) :=
  let expanded := beam.flatMap (fun (S, net) =>
    (allCandidates n S).map (fun L => (stepReach L S, net ++ L)))
  let sorted := expanded.toArray.qsort (fun a b =>
    a.1.length < b.1.length || (a.1.length == b.1.length && a.2.length < b.2.length))
  (sorted.toList).take width

/-- Run the beam search to completion (or step budget). Returns the best network found. -/
partial def search (n width maxLayers : Nat) (pre : Network) : Option Network :=
  let S0 := (initReach n).map (fun v => pre.foldl (fun acc c => applyComp c acc) v) |>.eraseDups
  let rec loop (beam : List (List Vec × Network)) (fuel : Nat) : Option Network :=
    match fuel with
    | 0 => none
    | fuel'+1 =>
      -- if any beam member is fully sorted, return it
      match beam.find? (fun (S, _) => allSorted S) with
      | some (_, net) => some net
      | none =>
        let beam' := beamStepFull n width beam
        if beam'.isEmpty then none else loop beam' fuel'
  loop [(S0, pre)] maxLayers

-- ---- STEP 5 smoke tests ----
-- n=8: search from the canonical prefix, verify the result sorts.
def prefix8 : Network := adjacentLayer 8 ++ [(0,2),(1,3),(4,6),(5,7)]


end Tournament
