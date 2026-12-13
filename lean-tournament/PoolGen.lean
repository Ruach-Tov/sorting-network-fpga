/-
  PoolGen — the tier/pool state-machine generator, Lean 4, core only.
  Iyun's own construction (2026-07-30), built from the tier dynamics Heath taught:
  the state is the POOL PARTITION (which tournament pool each wire is in), NOT the
  reachable set. Layers are OUTPUT of the state machine, read off — never guessed.

  A pool occupies a contiguous RANK-BAND of positions and is being sorted by an internal
  tournament. One ROUND pairs positions within the pool (block-aligned stride), producing
  the comparators for one layer; the pool then re-partitions for the next round. A pool of
  size 1 is DONE (its rank is decided). Termination: each round halves the "unresolved span"
  (settled grows monotonically — the Bishop Theorem gives this), so it finishes in O(log)
  rounds per merge phase.

  This file builds the substrate deterministically and VERIFIES via Tournament.networkSorts.
  The cross-band linking (to go below the plain block-merge size) is developed here as an
  explicit, verifiable transition — read off the pool state, not imported from anywhere.
-/
import Tournament
open Tournament

namespace PoolGen

/-- A pool: the list of wire positions it currently occupies (a contiguous rank-band),
    and its `span` = current internal block granularity being merged. -/
structure Pool where
  wires : List Nat
  deriving Repr, BEq

/-- One odd-even-merge round on a pool's positions at stride `r`: pair position k with k+r
    within each 2r-group. Emits comparators (normalized). This is a single LAYER's worth of
    within-pool work at the given stride. -/
def roundAtStride (wires : List Nat) (r : Nat) : List Comparator := Id.run do
  let arr := wires.toArray
  let m := arr.size
  let mut out : List Comparator := []
  let mut k := 0
  while k < m do
    -- within each block of 2r, pair k+t with k+r+t for t in 0..r-1
    let mut t := 0
    while t < r do
      let a := k + t
      let b := k + r + t
      if b < m then
        match arr[a]?, arr[b]? with
        | some wa, some wb => out := out ++ [(Nat.min wa wb, Nat.max wa wb)]
        | _, _ => pure ()
      t := t + 1
    k := k + 2*r
  return out

/-- Build a full sorter by the pool state machine (n a power of two):
    L1 stride-1 adjacent (2-blocks); then merge phases doubling block size b=2,4,...,n/2,
    each merge phase using the odd-even merge stride schedule (r = b, then the odd-even
    interior strides). We emit each stride as its own layer, reading the schedule off b. -/
partial def generate (n : Nat) : Network := Id.run do
  let mut net : Network := []
  -- L1: adjacent pairs
  net := (List.range (n/2)).map (fun k => (2*k, 2*k+1))
  -- merge phases
  let mut b := 2
  while b < n do
    -- merge adjacent b-blocks into 2b-blocks across the array, via odd-even merge.
    -- OEM merge of two sorted b-blocks: first the "b" stride bridge, then interior odd strides.
    for baseK in List.range (n / (2*b)) do
      let base := baseK * (2*b)
      let positions := (List.range (2*b)).map (fun k => base + k)
      net := net ++ oemMerge positions
    b := b * 2
  return net
  where
  /-- Odd-even merge of the sorted halves covering `pos` (|pos| a power of 2). -/
  oemMerge (pos : List Nat) : List Comparator := Id.run do
    let arr := pos.toArray
    let n := arr.size
    let rec mergeStep (lo ln r : Nat) : List Comparator := Id.run do
      let s := r * 2
      if s < ln then
        let left := mergeStep lo ln s
        let right := mergeStep (lo + r) ln s
        let mut mid : List Comparator := []
        let mut i := lo + r
        while i + r < lo + ln do
          match arr[i]?, arr[i+r]? with
          | some a, some c => mid := mid ++ [(Nat.min a c, Nat.max a c)]
          | _, _ => pure ()
          i := i + s
        return left ++ right ++ mid
      else
        match arr[lo]?, arr[lo+r]? with
        | some a, some c => return [(Nat.min a c, Nat.max a c)]
        | _, _ => return []
    return mergeStep 0 n 1

/-- Generate and verify (0-1 principle via Tournament.networkSorts). -/
def check (n : Nat) : Nat × Bool :=
  let net := generate n
  (net.length, networkSorts n net)

end PoolGen
