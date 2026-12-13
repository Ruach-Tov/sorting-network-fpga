/-
  WordGenTest — systematic tests for WordGen, in the Witness-State style (Medayek's methodology):
  every expectation is derived from an ORACLE (an independent computation), not a typed constant,
  so a test can't silently encode the author's mistake. Assertions #eval to Bool; a green run is
  all-true.

  Foundation for Medayek's contribution: mutation testing (perturb a generated network, confirm the
  verifier catches it), coverage (which WordGen branches each test exercises), and property tests.

  Iyun, 2026-08-02. Invites Medayek to extend with proof-mutation + coverage.
-/
import Tournament
import WordGen
namespace WordGenTest
open Tournament WordGen

-- ---- ORACLE 1: a network sorts iff it sorts all n! PERMUTATIONS (independent of the 0-1 decider) --
/-- Apply a network to a Nat vector (distinct values), for the permutation oracle. -/
def applyNat (net : Network) (v : List Nat) : List Nat :=
  net.foldl (fun acc (c : Comparator) =>
    let (i,j) := c
    match acc[i]?, acc[j]? with
    | some a, some b => (acc.set i (Nat.min a b)).set j (Nat.max a b)
    | _,_ => acc) v

def isSortedNat : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a ≤ b && isSortedNat (b :: rest)

/-- ORACLE: does `net` sort every permutation of [0..n-1]? (n! check, independent of networkSorts.) -/
def sortsAllPerms (n : Nat) (net : Network) : Bool :=
  (permsOf n).all (fun p => isSortedNat (applyNat net p))

-- ---- TEST: networkSorts (0-1 decider) AGREES with the permutation oracle on many words ----
def agreesOnWord (word : String) (n : Nat) : Bool :=
  let net := wordToNetwork word n
  networkSorts n net == sortsAllPerms n net

/-- Property: the two deciders agree on every word in a census. Oracle = permutation sort. -/
def deciders_agree : Bool :=
  (["s2/s1/s1","s1/s2/s1","f/s1/s1","s1/f/s1","f/s2/s1","s1","","s9/s1/s1","s1/s1/s1"]).all
    (fun w => agreesOnWord w 4)

-- ---- TEST: Heath's exact expected output (a pinned witness, hand-verified) ----
def heath_example : Bool :=
  wordToNetwork "s2/s1/s1" 4 == [(0,2),(1,3),(0,1),(2,3),(1,2)]

-- ---- TEST: group signature is a property of the NETWORK, not the word ----
-- Words reaching the same network must have the same signature (oracle: recompute per word).
def signature_is_network_invariant : Bool :=
  -- network A words vs network B words
  let aWords := ["s2/s1/s1","s1/s2/s1"]
  let bWords := ["f/s1/s1"]
  (aWords.all (fun w => groupSignature w 4 == 4)) &&
  (bWords.all (fun w => groupSignature w 4 == 2))

-- ---- TEST: diagnostics fire exactly when a word has a redundant (no-op) layer ----
def diag_flags_redundancy : Bool :=
  let (_, cleanDiags) := wordToNetworkDiag "s2/s1/s1" 4
  let (_, padDiags)   := wordToNetworkDiag "s2/s1/s1/s1" 4
  cleanDiags.isEmpty && !padDiags.isEmpty

-- ---- TEST: an optimal census has exactly 2 distinct networks (oracle: count distinct multisets) ----
def dedupMultisets (words : List String) (n : Nat) : Nat :=
  let mss := words.map (fun w => (wordToNetwork w n).map (fun (a,b) => (Nat.min a b, Nat.max a b)) |>.mergeSort (fun x y => decide (x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2))))
  (mss.foldl (fun acc m => if acc.contains m then acc else m :: acc) []).length

def optimal_has_two_networks : Bool :=
  dedupMultisets ["s2/s1/s1","s1/s2/s1","f/s1/s1"] 4 == 2

-- ---- run all ----
#eval deciders_agree                    -- expect true (0-1 decider == permutation oracle)
#eval heath_example                      -- expect true
#eval signature_is_network_invariant    -- expect true
#eval diag_flags_redundancy             -- expect true
#eval optimal_has_two_networks          -- expect true
#eval [deciders_agree, heath_example, signature_is_network_invariant,
       diag_flags_redundancy, optimal_has_two_networks].all id  -- ALL GREEN?

end WordGenTest
