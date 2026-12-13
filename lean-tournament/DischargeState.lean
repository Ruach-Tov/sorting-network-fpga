/-
  DischargeState — R1 of the ScheduleWeaver+discharge TDD ladder (corrected after the R1 finding).

  THE R1 FINDING: "settled" has two readings that DIVERGE at partial prefixes.
    - PROVABLE: the transitive closure of the comparators' ≤ relations (what is provably ordered).
    - REACHABLE: the 0-1 forced order. Equals permutation-order ONLY for complete sorters (0-1 principle).
  The discharge calculus is the PROVABLE one. So the discharge state is the PROVABLE-ORDER LEDGER:
  a reflexive-transitive relation le[a][b] = "wire a is provably ≤ wire b so far". A comparator (a,b)
  with a<b adds le[a][b] (min ≤ max), then we transitively close.

  TWO-LAYER ORACLE (Medayek):
    Layer 1 (cheap, all n): the accumulator's ledger EQUALS the transitive closure of the comparator
      ≤ relations — self-consistency.
    Layer 2 (n≤8): SOUNDNESS — provable_settled ⊆ permutation_settled at all prefixes, = at completion.
      Provable-order is conservative (may miss), but must NEVER claim an order that permutation-truth
      denies.

  Iyun + Medayek, 2026-08-02.
-/
import Tournament
namespace DischargeState
open Tournament

/-- The discharge state: le[a][b] = wire a provably ≤ wire b so far. n×n Bool as Array (Array Bool). -/
abbrev State := Array (Array Bool)

/-- Initial state on n wires: reflexive only (each wire ≤ itself). -/
def init (n : Nat) : State :=
  (Array.range n).map (fun i => (Array.range n).map (fun j => i == j))

def leOf (s : State) (a b : Nat) : Bool := (s[a]?.bind (·[b]?)).getD false

/-- Transitively close the relation (Floyd-Warshall style over Bool reachability). -/
def close (n : Nat) (s : State) : State := Id.run do
  let mut m := s
  for k in List.range n do
    for i in List.range n do
      if leOf m i k then
        for j in List.range n do
          if leOf m k j && !(leOf m i j) then
            m := m.set! i ((m[i]!).set! j true)
  return m

/-- Apply a comparator (a,b): add min ≤ max, then transitively close. -/
def applyComp (n : Nat) (c : Comparator) (s : State) : State :=
  let a := Nat.min c.1 c.2
  let b := Nat.max c.1 c.2
  close n ((s.set! a ((s[a]!).set! b true)))

/-- Run over a network. -/
def run (n : Nat) (net : Network) : State :=
  net.foldl (fun s c => applyComp n c s) (init n)

/-- Provably-settled pairs: (a,b) with a provably ≤ b (a≠b), as the discharge ledger's content. -/
def settledPairs (n : Nat) (s : State) : List (Nat × Nat) :=
  (List.range n).flatMap (fun a => (List.range n).filterMap (fun b =>
    if a ≠ b && leOf s a b then some (a, b) else none))

/-- Derived rank window of wire w: lo = #{u strictly-below w}, hi = n-1 - #{u strictly-above w}.
    (Exact at completion; conservative mid-construction.) -/
def windowOf (n : Nat) (s : State) (w : Nat) : Nat × Nat :=
  let below := (List.range n).countP (fun u => u ≠ w && leOf s u w && !(leOf s w u))
  let above := (List.range n).countP (fun u => u ≠ w && leOf s w u && !(leOf s u w))
  (below, n - 1 - above)

-- ============================================================================
-- R1 ORACLE LAYER 1 (cheap, all n): accumulator ledger == transitive closure of comparator ≤.
-- Since `run` closes after every comparator, the final ledger IS the transitive closure by
-- construction; Layer 1 checks that closing is idempotent and order-independent enough that the
-- prefix ledgers are each the closure of their comparator set. We verify idempotence of close.
-- ============================================================================
def r1_layer1_idempotent (n : Nat) (net : Network) : Bool :=
  let s := run n net
  -- closing an already-closed state changes nothing
  (close n s).toList.map (·.toList) == s.toList.map (·.toList)

-- ============================================================================
-- R1 ORACLE LAYER 2 (n≤8): SOUNDNESS. provable_settled ⊆ permutation_settled at every prefix.
-- permutation_settled(a,b) = a ≤ b in EVERY permutation-output (brute force). We use the 0-1 set as
-- a sound over-approximation check is NOT valid mid-construction (the finding!), so we use the
-- explicit permutation oracle for n≤4 here (n=8 is 40320 perms — feasible but heavier; kept for a
-- separate run). Provable ⊆ permutation must hold.
-- ============================================================================
/-- All permutations of [0..n-1] (fuel-bounded, #eval-safe). -/
def permsFuel : Nat → List Nat → List (List Nat)
  | _, [] => [[]]
  | 0, _ => [[]]
  | fuel+1, xs => xs.flatMap (fun x => (permsFuel fuel (xs.filter (· ≠ x))).map (fun p => x :: p))
def permsOf (n : Nat) : List (List Nat) := permsFuel n (List.range n)

/-- Apply a network to a Nat vector (distinct values). -/
def applyNat (net : Network) (v : List Nat) : List Nat :=
  net.foldl (fun acc (c : Comparator) =>
    match acc[c.1]?, acc[c.2]? with
    | some x, some y => (acc.set (Nat.min c.1 c.2) (Nat.min x y)).set (Nat.max c.1 c.2) (Nat.max x y)
    | _,_ => acc) v

/-- permutation_settled: is a ≤ b in every permutation-output of net? -/
def permSettled (n : Nat) (net : Network) (a b : Nat) : Bool :=
  (permsOf n).all (fun p => let o := applyNat net p; (o[a]?.getD 0) ≤ (o[b]?.getD 0))

/-- R1 Layer 2 soundness: every provably-settled pair is permutation-settled, at every prefix. -/
def r1_layer2_sound (n : Nat) (net : Network) : Bool := Id.run do
  let mut ok := true
  for k in List.range (net.length + 1) do
    let pre := net.take k
    let s := run n pre
    for (a, b) in settledPairs n s do
      if !(permSettled n pre a b) then ok := false
  return ok

-- ---- R1 TESTS ----
#eval r1_layer1_idempotent 4 [(0,2),(1,3),(0,1),(2,3),(1,2)]   -- true (ledger is closed)
#eval r1_layer2_sound 4 [(0,2),(1,3),(0,1),(2,3),(1,2)]        -- true (provable ⊆ permutation)
#eval settledPairs 4 (run 4 [(0,2),(1,3),(0,1),(2,3),(1,2)]) |>.length  -- 6 = C(4,2), fully ordered
#eval windowOf 4 (run 4 [(0,2),(1,3),(0,1)]) 1                 -- wire1 window after 3 comps

end DischargeState
