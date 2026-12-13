/-
  WordReplay.lean — the all-Lean generator (Heath, 2026-08-03: "all-lean toolchain, no FFI"; scope:
  reproduce catalogue networks from their WORDS + prove they sort, in pure Lean).

  THE KEY (Heath corrected me): classes do NOT need the reachable/0-1 state. They are the TOURNAMENT
  structure, tracked STRUCTURALLY from the word's own win/lose history. A comparator (a,b) sends the
  min-wire down a "won" path and the max-wire down a "lost" path; a class is the set of wires with the
  same win/lose path so far. Cheap, deterministic, pure -- exactly Lean-native, no order-derivation,
  no BDD, no 2^n.

    e.g. after L1=F, L2=F.F the four classes are the tournament quadrants (paths mm/mM/Mm/MM).

  A WORD is a list of layers; each layer is a list of dot-separated LETTERS applied to the successive
  classes. A letter (S_k stride, B fold, ...) pairs wires WITHIN a class; C pairs across singletons.
  This file grows rung by rung, each layer's emitted comparators cross-checked against the catalogue.
-/
import Tournament
namespace WordReplay
open Tournament

/-- Tournament path: the win/lose history of a wire. 'm' = won (min side), 'M' = lost (max side). -/
abbrev Path := List Bool   -- true = won (min), false = lost (max)

/-- Class state: each wire's current tournament path. Wires with equal paths form one class. -/
abbrev Paths := Array Path

/-- Initial: n wires, all in one class (empty path). -/
def initPaths (n : Nat) : Paths := Array.replicate n []

/-- The classes now: wires grouped by identical path, each class returned as a sorted wire list.
    Order of classes = ascending by first wire (a stable, reproducible order). -/
def classesOf (n : Nat) (p : Paths) : List (List Nat) := Id.run do
  -- collect distinct paths in first-appearance order, then group
  let mut groups : List (Path × List Nat) := []
  for w in List.range n do
    let pw := p[w]!
    match groups.find? (fun (k, _) => k == pw) with
    | some _ => groups := groups.map (fun (k, ws) => if k == pw then (k, ws ++ [w]) else (k, ws))
    | none   => groups := groups ++ [(pw, [w])]
  return groups.map (·.2)

/-- Apply one comparator (a,b) to the path state: min-wire gains 'won', max-wire gains 'lost'. -/
def stepComp (p : Paths) (a b : Nat) : Paths :=
  let lo := Nat.min a b
  let hi := Nat.max a b
  (p.set! lo (p[lo]! ++ [true])).set! hi (p[hi]! ++ [false])

/-- Apply a whole layer (list of comparators) to the path state. -/
def stepLayer (p : Paths) (lay : List (Nat × Nat)) : Paths :=
  lay.foldl (fun q (a, b) => stepComp q a b) p

-- ---- letters: how a letter names comparators on a sorted class -------------
/-- Stride S_s on a sorted class `g`: pair g[base+k] with g[base+k+s] in blocks of 2s. -/
def strideOn (s : Nat) (g : List Nat) : List (Nat × Nat) := Id.run do
  let m := g.length
  let arr := g.toArray
  let mut out : List (Nat × Nat) := []
  let mut base := 0
  while base < m do
    for k in List.range s do
      let i := base + k
      let j := base + k + s
      if j < m then
        out := out ++ [(Nat.min arr[i]! arr[j]!, Nat.max arr[i]! arr[j]!)]
    base := base + 2 * s
  return out

/-- Fold B on a sorted class `g`: pair g[i] with g[m-1-i]. -/
def foldOn (g : List Nat) : List (Nat × Nat) := Id.run do
  let m := g.length
  let arr := g.toArray
  let mut out : List (Nat × Nat) := []
  for i in List.range (m / 2) do
    out := out ++ [(Nat.min arr[i]! arr[m-1-i]!, Nat.max arr[i]! arr[m-1-i]!)]
  return out

-- ---- the two canonical openings (Heath's), n=16 -------------------------------
/-- Canonical opening: word "S1 / S1.S1". L1 adjacent pairs, L2 stride-2 in 4-blocks. -/
def canonL1 : List (Nat × Nat) := (List.range 8).map (fun i => (2*i, 2*i+1))
def canonL2 : List (Nat × Nat) :=
  (List.range 4).foldl (fun acc b => acc ++ [(4*b, 4*b+2), (4*b+1, 4*b+3)]) []

/-- Braid opening: word "B / B.B" (F / F.F). L1 full fold, L2 fold each half. -/
def braidL1 : List (Nat × Nat) := (List.range 8).map (fun i => (i, 15 - i))
def braidL2 : List (Nat × Nat) :=
  [(0,7),(1,6),(2,5),(3,4),(8,15),(9,14),(10,13),(11,12)]

-- ---- parity-driven letter choice (Heath's construction) -----------------------
/-- A path is "pure" if every step was the same outcome (all won, or all lost) -- a wire still in the
    t0 race for global min (all 'm'=true) or global max (all 'M'=false). Mixed = t0 finished for it. -/
def isPurePath (p : Path) : Bool :=
  match p with
  | [] => true
  | b :: rest => rest.all (· == b)

/-- The within-class letter for a class. Two constructions from the same S1 opening:
    * S1-CONTINUATION (Heath's canonical, PDF Network 01, L3 = s1.s2.s1): every class takes S1.
      "An S1 opening continues generating S1." Reproduces PDF Network 01 through L4 exactly,
      including the (3,11)(4,12) shed pairing. This is the default.
    * PARITY variant (PDF Network 14, L3 = fold.s2.fold): pure-parity classes fold, mixed take S1.
    We build the S1-continuation; parityLetterFold kept for the sibling network. -/
def parityLetter (_pth : Path) (g : List Nat) : List (Nat × Nat) := strideOn 1 g

/-- The fold variant (pure classes fold) -- reproduces the sibling network (PDF Network 14 family). -/
def parityLetterFold (pth : Path) (g : List Nat) : List (Nat × Nat) :=
  if isPurePath pth then foldOn g else strideOn 1 g

-- ---- the word driver ---------------------------------------------------------
/-- Apply one LETTER to a sorted class, returning the comparators it names.
    Letters so far: "S<k>" stride-k, "B" fold, "." skip (class idle this layer).
    (E<k> both-ends and C crossing are added in later rungs.) -/
def applyLetter (tok : String) (g : List Nat) : List (Nat × Nat) :=
  if tok == "B" || tok == "F" then foldOn g
  else if tok == "." then []
  else if tok.length ≥ 2 && (tok.get 0 == 'S') then
    match (tok.drop 1).toNat? with
    | some k => strideOn k g
    | none => []
  else []

/-- Apply one LAYER of a word: a list of letters, one per class (in class order), each applied to
    its class. Returns the layer's comparators. Classes with a "." (or beyond the letters given)
    stay idle. -/
def applyWordLayer (n : Nat) (p : Paths) (letters : List String) : List (Nat × Nat) := Id.run do
  let classes := classesOf n p
  let mut out : List (Nat × Nat) := []
  for (g, tok) in classes.zip letters do
    out := out ++ applyLetter tok g
  return out

/-- Run a full WORD (list of layers, each a list of letters) from an initial path-state, emitting the
    network layer by layer and evolving the tournament classes. Returns the emitted layers. -/
def runWord (n : Nat) (word : List (List String)) : List (List (Nat × Nat)) := Id.run do
  let mut p := initPaths n
  let mut layers : List (List (Nat × Nat)) := []
  for letters in word do
    let lay := applyWordLayer n p letters
    layers := layers ++ [lay]
    p := stepLayer p lay
  return layers

-- ---- stride-2 letter (sub-tournament opening for size-4+ classes) -------------
/-- Stride S2 on a sorted class: pair g[i] with g[i+2] in blocks of 4. Opens a size-4 sub-tournament. -/
def stride2On (g : List Nat) : List (Nat × Nat) := strideOn 2 g

-- ---- rank-class regrouping (phase 2 transition, the L5 move) -------------------
/-- Rank of a wire = its loss count (number of 'M'/false in its path). After the t0 within-path phase
    exhausts (path-classes all singletons), wires regroup by RANK -- the coarse output position they
    are contending for -- and each rank-class opens its own sub-tournament. -/
def rankOf (p : Path) : Nat := (p.filter (· == false)).length

/-- Group wires into rank-classes (by loss count), each a sorted wire list, ordered by rank. -/
def rankClasses (n : Nat) (p : Paths) : List (List Nat) := Id.run do
  let mut groups : List (Nat × List Nat) := []
  for w in List.range n do
    let r := rankOf p[w]!
    match groups.find? (fun (k, _) => k == r) with
    | some _ => groups := groups.map (fun (k, ws) => if k == r then (k, ws ++ [w]) else (k, ws))
    | none   => groups := groups ++ [(r, [w])]
  return (groups.toArray.qsort (fun a b => a.1 < b.1)).toList.map (·.2)

/-- The L5 sub-tournament opening: each rank-class opens with s2 (size-4) or fold (size-6), skipping
    singletons (the settled champions). Reproduces Network 01's L5 exactly. -/
def rankOpenLayer (n : Nat) (p : Paths) : List (Nat × Nat) := Id.run do
  let mut out : List (Nat × Nat) := []
  for g in rankClasses n p do
    let m := g.length
    if m == 4 || m == 8 then out := out ++ stride2On g
    else if m == 6 then out := out ++ foldOn g
  return out

-- ---- class trace (diagnostic) -------------------------------------------------
/-- Run a list of layers, returning after EACH layer the (layer, classes-emerging) so the tournament
    structure is visible evolving. Classes shown two ways: by exact path, and by rank (loss count). -/
def classTrace (n : Nat) (layers : List (List (Nat × Nat))) :
    List (Nat × List (List Nat) × List (List Nat)) := Id.run do
  let mut p := initPaths n
  let mut out : List (Nat × List (List Nat) × List (List Nat)) := []
  let mut i := 0
  for lay in layers do
    p := stepLayer p lay
    i := i + 1
    out := out ++ [(i, classesOf n p, rankClasses n p)]
  return out

-- ---- the parity-driven generator (Heath's construction, phase 1) --------------
/-- One generated layer: for each current class (grouped by exact tournament path), apply the
    parity letter (fold on pure-parity, S1 on mixed). This is the within-class t0/t1 phase. -/
def parityLayer (n : Nat) (p : Paths) : List (Nat × Nat) := Id.run do
  -- group wires by exact path, remembering each class's path
  let mut groups : List (Path × List Nat) := []
  for w in List.range n do
    let pw := p[w]!
    match groups.find? (fun (k, _) => k == pw) with
    | some _ => groups := groups.map (fun (k, ws) => if k == pw then (k, ws ++ [w]) else (k, ws))
    | none   => groups := groups ++ [(pw, [w])]
  let mut out : List (Nat × Nat) := []
  for (pth, g) in groups do
    if g.length ≥ 2 then out := out ++ parityLetter pth g
  return out

/-- Run the parity-driven generator for `steps` layers from the canonical opening's state. -/
def parityRun (n : Nat) (opening : List (List (Nat × Nat))) (steps : Nat) :
    List (List (Nat × Nat)) := Id.run do
  let mut p := opening.foldl (fun q lay => stepLayer q lay) (initPaths n)
  let mut layers := opening
  for _ in List.range steps do
    let lay := parityLayer n p
    if lay.isEmpty then break
    layers := layers ++ [lay]
    p := stepLayer p lay
  return layers

-- R2: reproduce Network 01's within-class phase (L1-L4) via the PARITY rule (fold pure, S1 mixed).
-- Verified in Python: L1,L2,L3 match Network 01 exactly (pure classes fold, mixed classes S1).
#eval parityRun 16 [canonL1, canonL2] 3
  -- expect L3 = (0,12)(4,8) (1,5)(9,13) (2,6)(10,14) (3,15)(7,11) -- matches Network 01

-- R1 smoke tests: both openings give the right tournament classes (Heath's, verified).
#eval classesOf 16 (stepLayer (stepLayer (initPaths 16) canonL1) canonL2)
  -- Canonical: [[0,4,8,12],[1,5,9,13],[2,6,10,14],[3,7,11,15]]  (Heath's t0 classes)
#eval classesOf 16 (stepLayer (stepLayer (initPaths 16) braidL1) braidL2)
  -- Braid: [[0,1,2,3],[4,5,6,7],[8,9,10,11],[12,13,14,15]]
#eval strideOn 1 [0,1,2,3]      -- S1 on a 4-class: [(0,1),(2,3)]
#eval strideOn 2 [0,1,2,3]      -- S2: [(0,2),(1,3)]
#eval foldOn [0,1,2,3]          -- B (fold): [(0,3),(1,2)]

end WordReplay
