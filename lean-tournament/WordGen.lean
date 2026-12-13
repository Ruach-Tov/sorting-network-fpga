/-
  WordGen — parse a NETWORK WORD and generate its comparator network.

  A word is layers separated by '/', each layer a letter applied to the LIVE wires:
      s2/s1/s1   f/s1/s1   s1.s1/f   ...
  Grammar (verified against Heath's n=4 examples):
    - s<k>  : STRIDE-k on the current live-wire list (pair position i with i+k, in 2k-blocks).
    - f     : FOLD — pair live position k with (m-1-k).
    - '/'   : layer separator.
    - '.'   : class separator WITHIN a layer (letter-per-class, left to right).
  SEMANTICS (the key): a letter acts on the LIVE wires — those whose rank is not yet FIXED across
  the reachable 0-1 set. After each layer, wires that have settled to a unique rank drop out; the
  next letter sees only the survivors. This is the relative-coordinate framing: the letter (the
  MOVE) is fixed; the assignment of wires to it is what evolves.

  Verified n=4:  s2/s1/s1 = (0,2)(1,3)(0,1)(2,3)(1,2);  f/s1/s1 and s1/s2/s1 also sort.

  Iyun (with Heath's grammar + by-hand class trace), 2026-08-02.
-/
import Tournament
namespace WordGen
open Tournament

/-- Is wire `w` SETTLED given the reachable set S? Settled = its value is the same across every
    reachable vector at some positions... precisely: w is settled iff its rank is fixed, i.e. the
    count of wires forced strictly below it plus forced strictly above equals n-1. We compute the
    live set directly: w is LIVE iff there exist two reachable vectors that disagree on whether some
    other wire u is below/above w — equivalently, w is live iff not (∀ reachable v, v[w] determined
    by rank). Simplest sound test: w is live iff among reachable vectors, w takes both values 0 and 1
    AND at least one other wire is incomparable to it. We use the robust rank-window test. -/
def forcedLE (S : List Vec) (w u : Nat) : Bool :=
  S.all (fun v => match v[w]?, v[u]? with
                  | some a, some b => (!a) || b   -- v_w ≤ v_u
                  | _, _ => true)

/-- The live wires: those NOT settled to a fixed rank. Wire w's window is [below, n-1-above] where
    below = #{u : u forced < w}, above = #{u : w forced < u}. Live iff below ≠ n-1-above. -/
def liveWires (S : List Vec) (n : Nat) : List Nat :=
  (List.range n).filter (fun w =>
    let below := (List.range n).countP (fun u =>
      u ≠ w && forcedLE S u w && !(forcedLE S w u))
    let above := (List.range n).countP (fun u =>
      u ≠ w && forcedLE S w u && !(forcedLE S u w))
    below ≠ n - 1 - above)

/-- STRIDE-k pairing on a sorted wire list: pair index i with i+k, in blocks of 2k. -/
def strideOn (k : Nat) (wires : List Nat) : List Comparator := Id.run do
  let arr := wires.toArray
  let m := arr.size
  let mut out : List Comparator := []
  let mut base := 0
  while base < m do
    let mut i := base
    while i < base + k && i + k < m do
      match arr[i]?, arr[i+k]? with
      | some a, some b => out := out ++ [(Nat.min a b, Nat.max a b)]
      | _, _ => pure ()
      i := i + 1
    base := base + 2*k
  return out

/-- FOLD pairing on a sorted wire list: pair k with (m-1-k). -/
def foldOn (wires : List Nat) : List Comparator := Id.run do
  let arr := wires.toArray
  let m := arr.size
  let mut out : List Comparator := []
  for k in List.range (m/2) do
    match arr[k]?, arr[m-1-k]? with
    | some a, some b => out := out ++ [(Nat.min a b, Nat.max a b)]
    | _, _ => pure ()
  return out

/-- First char of a string (or a null char if empty). -/
def firstChar (s : String) : Char := (s.toList.headD ' ')

/-- Apply one LETTER token to a wire list. -/
def applyLetter (tok : String) (wires : List Nat) : List Comparator :=
  if tok == "f" || tok == "F" then foldOn wires
  else if tok.length ≥ 2 && (firstChar tok == 's' || firstChar tok == 'S') then
    match (tok.drop 1).toNat? with
    | some k => strideOn k wires
    | none => []
  else []

/-- Split a string on a character (Lean 4.30: split returns an iterator; materialise to List). -/
def splitOn (sep : Char) (s : String) : List String :=
  (s.toList.splitOn sep).map (fun cs => String.mk cs) |>.filter (fun t => t.length > 0)

/-- Generate the network from a word, tracking live wires after each layer. -/
def wordToNetwork (word : String) (n : Nat) : Network := Id.run do
  let mut net : Network := []
  for layerSpec in splitOn '/' word do
    -- current reachable set after `net`
    let S := (initReach n).map (fun v => net.foldl (fun acc c => applyComp c acc) v)
    let live := if net.isEmpty then List.range n else liveWires S n
    let toks := splitOn '.' layerSpec
    if toks.length ≤ 1 then
      -- one letter, applied to ALL live wires as a single class
      net := net ++ applyLetter (toks.headD "") live
    else
      -- letter-per-class: partition live wires into contiguous equal groups by class count
      -- (for the multi-class case we split live into `toks.length` equal contiguous blocks)
      let m := live.length
      let per := m / toks.length
      let mut idx := 0
      for tok in toks do
        let cls := (live.drop idx).take per
        net := net ++ applyLetter tok cls
        idx := idx + per
  return net

/-- Generate and verify. -/
def checkWord (word : String) (n : Nat) : Network × Bool :=
  let net := wordToNetwork word n
  (net, networkSorts n net)

-- ---- tests against Heath's n=4 examples ----
#eval wordToNetwork "s2/s1/s1" 4    -- expect (0,2)(1,3)(0,1)(2,3)(1,2)
#eval checkWord "s2/s1/s1" 4        -- expect (..., true)
#eval checkWord "s1/s2/s1" 4        -- expect true
#eval checkWord "f/s1/s1" 4         -- expect true

/-- Try a list of candidate words; return those that sort at n. -/
def validWords (words : List String) (n : Nat) : List String :=
  words.filter (fun w => networkSorts n (wordToNetwork w n))

#eval validWords ["s2/s1/s1", "s1/s2/s1", "f/s1/s1", "s1/s1/s1", "s2/s2/s1", "f/s2/s1", "f/f/s1"] 4


/-- Words with their (size, sorts) — so optimal (size 5 at n=4) is distinguishable. -/
def wordReport (words : List String) (n : Nat) : List (String × Nat × Bool) :=
  words.map (fun w => let net := wordToNetwork w n; (w, net.length, networkSorts n net))

#eval wordReport ["s2/s1/s1", "s1/s2/s1", "f/s1/s1", "f/s2/s1", "s1/f/s1"] 4
#eval wordToNetwork "s1/f/s1" 4
-- s2/s1/s1 and s1/s2/s1 give the SAME 5-comparator multiset (one network, two words, related by
-- permuting L1 comparator-inputs); f/s1/s1 is the other optimal-5; f/s2/s1 is a valid 6 (suboptimal).

/-- A diagnostic message about a word's generation. -/
inductive Diag where
  | noOpLayer   (idx : Nat) (letter : String)          -- layer emitted zero comparators
  | sortedEarly (idx : Nat)                             -- network already sorts before this layer
  | emptyLive   (idx : Nat) (letter : String)          -- letter had no live wires to act on
  deriving Repr

/-- Generate a network from a word AND collect diagnostics. A well-formed word emits a nonempty
    layer for every letter and does not already sort before its last layer. Extra/redundant letters
    (no-op layers, letters acting on an empty live set, or letters after the network already sorts)
    are reported. -/
def wordToNetworkDiag (word : String) (n : Nat) : Network × List Diag := Id.run do
  let mut net : Network := []
  let mut diags : List Diag := []
  let specs := splitOn '/' word
  let mut idx := 0
  for layerSpec in specs do
    idx := idx + 1
    let S := (initReach n).map (fun v => net.foldl (fun acc c => applyComp c acc) v)
    let alreadySorted := !net.isEmpty && allSorted S
    if alreadySorted then
      diags := diags ++ [Diag.sortedEarly idx]
    let live := if net.isEmpty then List.range n else liveWires S n
    let toks := splitOn '.' layerSpec
    let before := net.length
    if toks.length ≤ 1 then
      let letter := toks.headD ""
      if live.isEmpty then
        diags := diags ++ [Diag.emptyLive idx letter]
      net := net ++ applyLetter letter live
    else
      let m := live.length
      let per := m / toks.length
      let mut j := 0
      for tok in toks do
        let cls := (live.drop j).take per
        net := net ++ applyLetter tok cls
        j := j + per
    if net.length == before then
      diags := diags ++ [Diag.noOpLayer idx layerSpec]
  return (net, diags)

/-- Human-readable: generate, verify, and list diagnostics. -/
def checkWordDiag (word : String) (n : Nat) : String :=
  let (net, diags) := wordToNetworkDiag word n
  let sorted := networkSorts n net
  let base := s!"{word}: {net.length} comps, sorts={sorted}"
  if diags.isEmpty then base ++ ", clean"
  else base ++ s!", DIAGNOSTICS: {repr diags}"

#eval checkWordDiag "s2/s1/s1" 4      -- clean (optimal, every letter works)
#eval checkWordDiag "s1/f/s1" 4       -- sorts but suboptimal; clean (no no-op)
#eval checkWordDiag "s1/f/s1/s1" 4    -- the 4th s1 is a no-op -> DIAGNOSTIC
#eval checkWordDiag "s2/s1/s1/s1" 4   -- trailing no-op -> DIAGNOSTIC

-- ============================================================================
-- INVOLUTIONS on L1 comparator-inputs -> the GROUP SIGNATURE of a word.
-- Applying involution phi to L1's inputs (letters fixed, propagate to end) is equivalent to
-- relabeling the whole generated network by phi. The compatible involutions form the group;
-- their count is the word's GROUP SIGNATURE. (Involution method: Heath.)
-- ============================================================================

/-- All permutations of a list, fuel-bounded by length (structurally recursive on fuel). -/
def permsFuel : Nat → List Nat → List (List Nat)
  | _, [] => [[]]
  | 0, _ => [[]]
  | fuel+1, xs => xs.flatMap (fun x => (permsFuel fuel (xs.filter (· ≠ x))).map (fun p => x :: p))

/-- All permutations of [0..n-1] (n small: n! entries). -/
def permsOf (n : Nat) : List (List Nat) := permsFuel n (List.range n)

/-- Apply a permutation (as a function via list lookup) to a comparator, standardising. -/
def relabelComp (phi : List Nat) (c : Comparator) : Comparator :=
  let (a, b) := c
  let pa := phi[a]?.getD a
  let pb := phi[b]?.getD b
  (Nat.min pa pb, Nat.max pa pb)

def relabelNet (phi : List Nat) (net : Network) : Network :=
  net.map (relabelComp phi)

/-- Is a permutation an involution? phi[phi[i]] = i for all i. -/
def isInvolution (phi : List Nat) : Bool :=
  (List.range phi.length).all (fun i =>
    match phi[i]? with
    | some j => (phi[j]?.getD j) == i
    | none => true)

/-- The GROUP SIGNATURE of a word at n: the number of INVOLUTIONS phi such that relabeling the
    word's generated network by phi still sorts. (= |compatible involutions| = the group order when
    the compatible group is involution-generated.) -/
def groupSignature (word : String) (n : Nat) : Nat :=
  let base := wordToNetwork word n
  ((permsOf n).filter (fun phi => isInvolution phi && networkSorts n (relabelNet phi base))).length

/-- The compatible involutions themselves (for inspection). -/
def compatibleInvolutions (word : String) (n : Nat) : List (List Nat) :=
  let base := wordToNetwork word n
  (permsOf n).filter (fun phi => isInvolution phi && networkSorts n (relabelNet phi base))

#eval (permsOf 4).length                       -- 24
#eval ((permsOf 4).filter isInvolution).length -- 10 involutions on 4
#eval groupSignature "s2/s1/s1" 4              -- expect 4 (network A: id, mid-swap, reversal, both)
#eval groupSignature "f/s1/s1" 4               -- expect 2 (network B: id, reversal)
#eval compatibleInvolutions "s2/s1/s1" 4
#eval compatibleInvolutions "f/s1/s1" 4

-- ============================================================================
-- FENDER-KICKING at n=4: exhaustive census + edge cases.
-- ============================================================================

/-- All words of given length over an alphabet, as "l1/l2/.../lk". -/
def wordsOfLength (alphabet : List String) : Nat → List String
  | 0 => [""]
  | 1 => alphabet
  | k+1 => alphabet.flatMap (fun a => (wordsOfLength alphabet k).map (fun w => a ++ "/" ++ w))

/-- Census: over an alphabet and length, all words that SORT at n, with (word, size). -/
def census (alphabet : List String) (len n : Nat) : List (String × Nat) :=
  (wordsOfLength alphabet len).filterMap (fun w =>
    let net := wordToNetwork w n
    if networkSorts n net then some (w, net.length) else none)

/-- Optimal-only census: words that sort with the minimum size found. -/
def optimalCensus (alphabet : List String) (len n : Nat) : List (String × Nat) :=
  let all := census alphabet len n
  match all.map (·.2) |>.min? with
  | some m => all.filter (·.2 == m)
  | none => []

-- the n=4 alphabet: strides s1,s2 and fold f (the letters that fit 4 wires)
#eval census ["s1","s2","f"] 3 4              -- all 3-layer words that sort at n=4
#eval optimalCensus ["s1","s2","f"] 3 4       -- the OPTIMAL 3-layer sorters (size 5)

-- EDGE CASES (fenders):
#eval checkWordDiag "" 4                        -- empty word
#eval checkWordDiag "s1" 4                      -- single layer (cannot sort n=4)
#eval checkWordDiag "s9/s1/s1" 4               -- stride bigger than n (s9 no-op)
#eval checkWordDiag "s1/s1/s1/s1/s1" 4         -- over-long
#eval wordToNetwork "s3/s1/s1" 4               -- s3 on 4 wires: stride-3 = (0,3) only

-- ============================================================================
-- WITNESS-returning verifier (for mutation testing — Medayek needs the counterexample).
-- ============================================================================

/-- Returns `none` if the network sorts all 2^n inputs; else `some v` where v is a 0-1 input the
    network fails to sort (the COUNTEREXAMPLE / witness). -/
def networkSortsWitness (n : Nat) (net : Network) : Option Vec :=
  (initReach n).find? (fun v =>
    !isSortedVec (net.foldl (fun acc c => applyComp c acc) v))

/-- The failing input's sorted-vs-actual, for a replayable record: (input, actual-output). -/
def witnessRecord (n : Nat) (net : Network) : Option (Vec × Vec) :=
  match networkSortsWitness n net with
  | some v => some (v, net.foldl (fun acc c => applyComp c acc) v)
  | none => none

#eval (wordToNetwork "s2/s1/s1" 4).length     -- Q1: confirm optimal n=4 = 5 comparators
#eval networkSortsWitness 4 (wordToNetwork "s2/s1/s1" 4)      -- none (it sorts)
#eval networkSortsWitness 4 ((wordToNetwork "s2/s1/s1" 4).eraseIdx 4)  -- some v (drop last comp -> fails)
#eval witnessRecord 4 ((wordToNetwork "s2/s1/s1" 4).eraseIdx 4)        -- (input, wrong output)

-- ============================================================================
-- THE GROUP FORM: the compatible-relabel group as an algebraic object.
-- Compatible permutations of comparator-inputs form a GROUP; we identify its structure.
-- ============================================================================

/-- Compose two permutations (as lists): (p ∘ q)[i] = p[q[i]]. -/
def permCompose (p q : List Nat) : List Nat :=
  (List.range p.length).map (fun i => p[q[i]?.getD i]?.getD i)

/-- The identity permutation on n. -/
def permId (n : Nat) : List Nat := List.range n

/-- Order of a permutation: least k>0 with p^k = id. -/
def permOrder (p : List Nat) : Nat := Id.run do
  let idp := permId p.length
  let mut x := p
  let mut k := 1
  while x ≠ idp && k ≤ p.length + 1 do
    x := permCompose p x
    k := k + 1
  return k

/-- The full compatible-relabel group of a word's network: ALL permutations phi (not just
    involutions) such that relabeling by phi still sorts. -/
def compatibleGroup (word : String) (n : Nat) : List (List Nat) :=
  let base := wordToNetwork word n
  (permsOf n).filter (fun phi => networkSorts n (relabelNet phi base))

/-- Is a set of permutations closed under composition (a genuine group)? -/
def isClosed (G : List (List Nat)) : Bool :=
  G.all (fun p => G.all (fun q => G.contains (permCompose p q)))

/-- Identify the group structure by (order, multiset of element-orders). -/
def groupForm (word : String) (n : Nat) : String :=
  let G := compatibleGroup word n
  let ord := G.length
  let closed := isClosed G
  let elemOrders := (G.map permOrder).mergeSort (· ≤ ·)
  let name :=
    if ord == 1 then "trivial"
    else if ord == 2 then "Z2"
    else if ord == 4 then (if elemOrders == [1,2,2,2] then "Klein V4 (Z2xZ2)" else "Z4")
    else if ord == 8 then "order-8"
    else s!"order-{ord}"
  s!"{word}: |G|={ord}, closed={closed}, elem-orders={elemOrders} => {name}"

#eval groupForm "s2/s1/s1" 4    -- expect Klein V4
#eval groupForm "f/s1/s1" 4     -- expect Z2
#eval compatibleGroup "s2/s1/s1" 4

end WordGen
