# Tournament-Scheduler Sorting-Network Generator — Lean 4

Execution-first Lean 4 implementation of the tournament generator (Mavdil's
tournament-generator.pdf, on Heath Hunnicutt's structural account). This is the
CONSTRUCTIVE twin of the machine-checked verifier corpus — and Lean-first (not
Isabelle-first) because the generator is inherently EXECUTABLE (run-and-prove in one
language). The shed=settled bridge rests on the Bishop Theorem (settled_conserved,
already dual-formalized in Isabelle + Lean).

Build/run:
    LEAN=.../lean4-4.30.0/bin/lean
    $LEAN Tournament.lean     # compiles + runs the #eval smoke tests

## Progress (each step verified-to-RUN via #eval before the next)
- STEP 1 DONE: state + core ops (applyComp, applyLayer, reachable set, networkSorts,
  0-1 sorted-check). Runs: networkSorts 2 [(0,1)] = true.
- STEP 2 DONE: the tournament reading — rank-candidate sets, classes, tiers, computed
  DIRECTLY from the 0-1 set (paper's Proposition). Runs and MATCHES the paper exactly:
  after the Knuth prefix at n=16, classes = [[0,4,8,12],[1,2,5,6,9,10,13,14],[3,7,11,15]]
  (min-set / middles / max-set), min-set=[0,4,8,12], max-set=[3,7,11,15].
- STEP 3 DONE: move vocabulary -- stridePairs, foldPairs, blockFoldPairs, braidPairs.
  The BRAID matches the paper exactly: braidPairs [3,6,9] [5,10,12] 1 = (3,10),(6,12),(5,9)
  = the paper layer-6 crosses, b=(a+1) mod 3 (literal cyclic rotation, not block offset).
- STEP 4 DONE: candidate enumeration (classStrideOptions, withinClassLayers, wellFormed) +
  beamStep. 45 within-class candidates after Knuth prefix (vs 15.5M matchings); one beam step
  reaches |S|=400 (matching paper L3 s=2).
- STEP 5 DONE: full search driver (braidLayers, allCandidates, beamStepFull, search) +
  verified-to-sort. RUNS: n=8 search produces a 19-comparator sorter, networkSorts=TRUE.
  19 = OPTIMAL size for n=8. The generator finds optimal sorters, verified by 0-1 principle, in Lean.
- STEP 3b (superseded next): move vocabulary — stride, fold, braid generators.
- STEP 4: per-class candidate enumeration + beam search.
- STEP 5: verified-to-sort (0-1 exhaustive) + run at n=8, n=16.
- STEP 6 (later): ROBDD state for scaling; connect to Lean settled_conserved (shed=settled).

## Idiom notes (Lean 4.30)
- List index: use `v[i]?` (bracket), NOT `v.get?` (renamed/removed in 4.30).
- Reserved words: 'partial' and 'prefix' are Lean keywords -- do not use as parameter names (renamed to part/pre).
- Keep #eval smoke-tests OUT of the library .lean (they run at compile time); put them in a separate runner (run_n8.lean).

## STEP (C) DONE: native compilation (lake) — n=8 instant, n=16 diagnosed
- lakefile.toml + Main.lean + lean-toolchain: `lake build` produces a native binary
  (.lake/build/bin/tournament). Builds clean in ~seconds.
- n=8 NATIVE: 19 comparators, sorts=true, INSTANT (was slow under #eval interpreter).
- n=16: the search RUNS native but is SLOW (~minutes+, one core, box healthy) because the
  explicit reachable set makes each candidate eval O(2^16). This is not a bug — it is the
  cost the paper's ROBDD state exists to remove. Native compilation makes n=16 tractable;
  the ROBDD (STEP 6) makes it FAST and unlocks n>=32.
- Runners: run_n8.lean (#eval), MainN8.lean/MainN16.lean (native n-specific mains).
- Idiom: lake needs lean-toolchain; with nix-lean put its bin on PATH for `lake build`.

## THE CLEAR NEXT STEP (confirmed by (C)): STEP 6 — the ROBDD reachable-set state.
Replaces the explicit List-of-2^n-vectors with an interned ROBDD (paper: 1,297 nodes at
n=128). Makes candidate evaluation O(nodes) not O(2^n) — the n=16 speed fix AND the n>=32
enabler AND the bridge to Lean settled_conserved (shed=settled = the Bishop Theorem).

## PoolGen.lean — the pool state-machine substrate (Iyun, 2026-07-30)
Independent tier/pool generator: state = pool partition (which pool each wire is in), NOT the
reachable set. Layers are OUTPUT, read off the state machine. Core Lean, compiles clean.
Produces: n=4->5 (optimal), n=8->19 (optimal), n=16->63 (Batcher). Verified by 0-1 principle.

### Finding (honest, earned by 0-1 checks): the optimum is NOT a pruned Batcher.
Tried two redundancy-skip ideas to get below 63:
  1. skip comparators whose position-order is already forced by transitivity -> WRONG (broke the
     sort: a comparator ROUTES values, it doesn't just assert order; skipping drops data movement).
     Caught immediately by the 0-1 check. My conceptual error, cleanly corrected.
  2. skip only TRULY-settled comparators (v_a<=v_b for ALL reachable v before it, using reach as
     oracle) -> Batcher has NONE. 63 stays 63.
CONCLUSION: the 60-comparator optimum is NOT Batcher-with-waste-removed. It is a structurally
DIFFERENT merge. So going below 63 requires a different CONSTRUCTION (different pairing structure),
not pruning. That reframes the next step: build a different merge, not prune the block-merge.

## DIVERGENCE DIAGNOSED (Heath, 2026-07-30): mine was DEPTH-FIRST; tournament is BREADTH-FIRST.
Heath: "if you produce Batcher you diverge at layer-3." Found it — and it's L2/L3, structural:
  - MY PoolGen.generate merges block-pairs IN ISOLATION (depth-first): finishes merge [0,4)
    before touching [4,8), so its greedy L2 is only (0,2)(1,3) — a serialized block-merge that
    yields Batcher's comparator SET with a fragmented layer structure.
  - The TOURNAMENT construction is BREADTH-FIRST: every pool advances one round PER LAYER, in
    parallel. Its L2 is the CLEAN stride-2 matching across the WHOLE array at once:
    (0,2)(1,3)(4,6)(5,7)(8,10)(9,11)(12,14)(13,15). L3 = clean stride-4, etc.
  - So the tournament is a STRIDE LADDER (strides 1,2,4,...,n/2 as clean disjoint layers =
    Batcher's "k==p in p order"), NOT a depth-first block-merge. The ascending ladder alone does
    NOT sort (n=16: 32 comps, incomplete) — it resolves every wire to its popcount class, then a
    class-relative DESCENT phase finishes. That descent is the next build.
NEXT: rebuild the generator as the breadth-first stride ladder (ascending: strides 1,2,4,...,n/2)
+ the class-relative descent. This is the tournament-motivated construction, diverging from my
depth-first Batcher at L2. Verify each phase by 0-1.

## FROM-SCRATCH construction (Heath, 2026-07-31): the binary tournament tree.
State = a partition into NAMED, DISJOINT sets. Each layer applies relative-stride-1 to EVERY set:
pair sorted[0]<sorted[1], sorted[2]<sorted[3], ... splitting each set into winners (min-set) and
losers (max-set). Keep sets disjoint.

THE MYSTERY RESOLVED: the "stride-2 on the mixed set" I couldn't explain earlier is just
RELATIVE-STRIDE-1 on DISJOINT named sets. t0-min->max={2,6,10,14} and t0-max->min={1,5,9,13} are
DIFFERENT tournament domains; keeping them separate and applying stride-1 to each IS the global
stride-2. The nomenclature explains the move — no special case needed.

ASCENDING TREE (verified, 0-1): each layer doubles the set count, all rel-stride-1:
  L1: 1 set (16) -> 2 sets (8,8)      |reach| 6561, settled 8
  L2: -> 4 sets (4,4,4,4)             |reach| 1296, settled 20
  L3: -> 8 sets (2x8)                 |reach| 400,  settled 38   (= the "stride-2" numbers, explained)
  L4: -> 16 singletons                |reach| 168,  settled 65
32 comparators, every wire resolved to its popcount CLASS (binary tournament path = min/max at
each level). Does NOT yet sort: singleton-class = "knows its rank" != "value routed there."
55 pairs still incomparable.

DESCENT (next phase): link sibling sets back together by rank to ROUTE values across classes.
The ascending tree placed each wire in its class; the descent merges sibling subtrees. Shape TBD
with Heath's steer. This is the clean two-phase tournament: spread out (ascending tree) then
merge back (descent).
