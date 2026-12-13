/-
  Tier-Tracking Sorting-Network Generator — Lean 4, core only (no Mathlib, no BDD).

  Heath's key insight (2026-07-30): the generator state is NOT the reachable set (explicit
  2^n or ROBDD) — it is the TIER-SET assignment: which tournament pool sits on each wire.
  Sorting proceeds as tournament rounds within pools; shedding a wire = a pair becoming
  settled (the Bishop Theorem, run forward as construction). State is O(poly) wire-labels;
  termination is guaranteed by settled_conserved (each round sheds >= 1 wire per pool).

  The one intricate move (Heath): when a mixed pool first spawns a tier-N tournament, pair
  it at the stride that keeps original-block partners TOGETHER (block-granularity stride),
  NOT stride-1 which sheds across blocks too early ("the tournament is just beginning").
  This is realized by the OEM-merge comparator order, which pairs at the correct stride.

  Reuses Tournament.lean's verifier (applyComp, networkSorts) for the 0-1-principle check.
  Iyun, 2026-07-30.
-/
import Tournament
open Tournament

namespace TierGen

/-- OEM (Batcher odd-even) merge of the sorted sub-blocks covering positions `pos` (length a
    power of two). Emits comparators in the staging-correct stride order: the recursion pairs
    positions at doubling strides, keeping block-partners aligned (Heath's rule). -/
partial def oemOn (pos : List Nat) : List Comparator := Id.run do
  let n := pos.length
  let mut out : List Comparator := []
  -- merge network on indices [0,n) of `posArr`, à la Batcher
  let posArr := pos.toArray
  let rec merge (lo ln r : Nat) : List Comparator := Id.run do
    let s := r * 2
    if s < ln then
      let left := merge lo ln s
      let right := merge (lo + r) ln s
      let mut mid : List Comparator := []
      let mut i := lo + r
      while i + r < lo + ln do
        match posArr[i]?, posArr[i+r]? with
        | some a, some c => mid := mid ++ [(Nat.min a c, Nat.max a c)]
        | _, _ => pure ()
        i := i + s
      return left ++ right ++ mid
    else
      match posArr[lo]?, posArr[lo+r]? with
      | some a, some c => return [(Nat.min a c, Nat.max a c)]
      | _, _ => return []
  let rec sortRec (lo ln : Nat) : List Comparator :=
    if ln > 1 then
      let h := ln / 2
      sortRec lo h ++ sortRec (lo + h) (ln - h) ++ merge lo ln 1
    else []
  out := sortRec 0 n
  return out

/-- The tier generator: L1 builds sorted 2-blocks (stride-1 adjacent), then repeatedly merges
    adjacent blocks (doubling block size) with the staging-correct OEM merge. Pure wire-label
    bookkeeping — no reachable set. n must be a power of two. -/
partial def generate (n : Nat) : Network := Id.run do
  let mut net : Network := []
  -- L1: adjacent pairs, builds sorted 2-blocks
  net := (List.range (n/2)).map (fun k => (2*k, 2*k+1))
  -- merge phases: block size b = 2, 4, ..., n/2
  let mut b := 2
  while b < n do
    -- merge each adjacent pair of size-b blocks into a size-2b block
    for baseK in List.range (n / (2*b)) do
      let base := baseK * (2*b)
      let positions := (List.range (2*b)).map (fun k => base + k)
      net := net ++ oemOn positions
    b := b * 2
  return net

/-- Verify the generated network sorts (0-1 principle, via Tournament.networkSorts). -/
def generateAndCheck (n : Nat) : Nat × Bool :=
  let net := generate n
  (net.length, networkSorts n net)

end TierGen
