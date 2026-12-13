# TDD LADDER: ScheduleWeaver + discharge (test-first spec)

The tests ARE the specification. Each rung is a test that fails until its piece exists (red->green),
and each rung's green enables the next. Oracle-derived throughout (Medayek's discipline): every
expectation from an independent computation, never a typed constant.

## RUNG 1 — the discharge state exists and is well-formed
  test_discharge_init: fresh state on n wires = all-live, no rank settled, empty settled-set.
  test_discharge_after_comparator: applying (a,b) settles/narrows the right wires' windows.
  ORACLE: the reachable-0-1-set window (ScheduleReader's windowOf) -- the discharge state must
          AGREE with the reachable-set window at every step. Two independent computations of "what's
          settled": the cheap accumulator vs the ground-truth 2^n reach. They must match.

## RUNG 2 — the discharge state tracks contested ranks per wire
  test_contested_ranks: after k layers, each wire's contested-rank set matches the reachable window.
  test_laggard_leader_inputs: the state exposes (history-length, contested-ranks) per live wire --
          the exact inputs the C rule needs.
  ORACLE: reachable-set windows again; the discharge ledger must reproduce them.

## RUNG 3 — the C move (laggard-leader) computes from discharge state ALONE
  test_C_reproduces_n8_L5: given the discharge state before n=8 L5, the C rule emits (2,4)(3,5).
          (VERIFIED oracle: Heath's derivation + Mavdil's measurement.)
  test_C_no_windowOf: the C computation reads only the discharge accumulator, never the 2^n reach.
  ORACLE: the known n=8 network's L5, and Mavdil's 40-network layer census (runs/c_semantics_test.py).

## RUNG 4 — forward generation: weave WITH discharge
  test_weave_ascending: the bracket/split phase matches ScheduleWeaver's current ascending tree.
  test_weave_descent_emits_C: in the descent, the generator emits C moves where the discharge state
          says to (laggards present), repechage-merges where it doesn't.
  ORACLE: layer-by-layer against a catalog 60/10's word (S1/S1.S1/.../B.B.C.C/...).

## RUNG 5 — THE SUMMIT: generate the 60, machine-verified
  test_generate_n8_optimal: weave(8) with discharge = 19/6, sorts (matches Heath's derivation).
  test_generate_n16_optimal: weave(16) with discharge = 60/10, sorts. (The missing 3 comparators.)
  test_generate_beats_batcher: weave-with-discharge(16).length < weave-without(16).length (60 < 63).
  ORACLE: networkSorts (0-1) AND the permutation oracle (n! for n<=8) must AGREE; size compared to
          the catalog optimum.

## RUNG 6 — self-certification (the discharge duality)
  test_reader_transcribes_weaver: ScheduleReader(ScheduleWeaver(n)) = a valid tournament transcript.
  test_generation_trace_is_proof: the discharge trace produced DURING weaving = the discharge proof
          that the result sorts (no separate verification pass needed).
  ORACLE: the trace's final state = full settled-set = C(n,2); the woven net sorts.

## MUTATION LAYER (Medayek): every rung's tests must CATCH mutations
  - perturb the discharge state -> C rule emits wrong crossing -> caught.
  - drop a C move -> generated net fails to sort -> caught (with witness).
  - swap laggard/leader roles -> wrong pairing -> caught.
  A rung isn't green until its mutation tests bite.

## ORACLE REFINEMENTS (Medayek, adopted — better than the originals)
R2: oracle = compute contested-ranks from the FULL reachable set, compare to accumulator (independent).
R3 (CRITICAL, Medayek's reframe): oracle is NOT "what Iyun thinks C emits." It is the ESSENTIALITY
    WITNESS — the C move is justified IFF the network WITH it sorts AND the network WITHOUT it FAILS.
    Heath's derivation + c_semantics_test.py census are ground truth; the VERIFICATION is the 0-1
    decider via essentiality. (This removes Iyun's belief from the test entirely — the anti-
    confabulation core, exactly what R3 needed.)
R4: oracle = layer-by-layer vs catalog 60/10 word, PLUS at each layer the accumulated network must be
    a valid PREFIX (all partial sorts correct up to that point).
R5: networkSorts AND sortsAllPerms agree, PLUS the result must ABLATE TO A FIXED POINT (Medayek's
    idempotence test) — if peephole-ablate finds anything removable, the generator over-emitted.
R5 summit mutation: can we reach 59? Expected NO; if YES that's a FINDING, not a bug.
R6: witness-record pattern — someone with just the trace can replay and verify.

## SEQUENCING (answer to Medayek)
Engine (Iyun): sequential R1->R2->R3->R4->R5->R6 (each rung's code needs the prior).
Environment (Medayek): R1-R3 mutation+oracle harness = PARALLEL, buildable NOW (oracles are engine-
independent: 2^n window + essentiality-witness already exist). R4-R6 = follows the engine (they mutate
generated networks). Environment ships BEFORE the engine reaches each rung.

## R1 FINDING (TDD earned this before the summit, 2026-08-02)
Building R1 exposed that "discharge state = rank window" is subtle. At the partial prefix
(0,2)(1,3)(0,1) on n=4, THREE notions of each wire's window DIVERGE:
  - permutation-truth (the actual ranks a wire can hold): {0:(0,0),1:(1,2),2:(1,3),3:(1,3)} -- THE def.
  - 0-1 forced-order window: gives wire1=(1,3) -- WRONG (misses that 1<=2 only reaches rank 2).
  - comparator transitive-closure: gives wire1=(1,2) right, but wire3=(2,3) WRONG.
NEITHER cheap method matches permutation-truth at PARTIAL prefixes. The 0-1 PRINCIPLE guarantees
0-1-order = permutation-order only for COMPLETE SORTERS, not mid-construction.

CONSEQUENCE for the discharge state: it should track PROVABLE ORDER (the transitive-closure ledger
of "a is provably <= b so far"), which is what the C rule needs (contested = not-yet-provably-ordered).
The rank-WINDOW is a DERIVED view that is permutation-exact only at completion. So:
  - R1 oracle (revised): the discharge order-ledger = the set of pairs (a,b) PROVABLY ordered by the
    comparators so far (transitive closure). NOT the reachable-window (which diverges mid-way).
  - The "contested ranks" the C rule uses (R2) = ranks not yet pinned by the provable order -- and
    THIS is what must match permutation-truth AT THE POINT C IS APPLIED (which is well into the descent,
    where more is settled). Whether provable-order suffices there is R2/R3's oracle to check.
This is a genuine subtlety the ladder surfaced: "settled" has a provable reading and a
reachable reading, and they coincide only at completion. The discharge calculus is the PROVABLE one.

## R1 FINDING #2 (the deep one): comparator order is EPHEMERAL — closure is UNSOUND
R1 Layer-2 soundness (provable ⊆ permutation) went RED, and it caught a REAL logical error in the
model (not the oracle this time). At prefix (0,2)(1,3)(0,1): the ledger claims 1≤3 (from the (1,3)
comparator), but permutation-truth DENIES it. WHY: (1,3) establishes 1≤3 only UNTIL a later comparator
touches wire 1 or 3. (0,1) moves min(w0,w1) into wire 1 — which can be LARGER than the old wire-1
value if w0>w1 — breaking 1≤3.

So "transitive closure of the comparators' ≤ relations" is UNSOUND as a discharge state: a
comparator's order relation is EPHEMERAL, invalidated whenever either of its wires is later
re-compared. Order is NOT monotonically accumulated.

CORRECT discharge state: a ≤ b is provable at a prefix iff it SURVIVES all comparators in that prefix
— i.e. the sound way to track it IS the reachable-order (0-1 or permutation), OR an accumulator that
INVALIDATES le[a][·], le[·][a] when wire a is re-compared and only re-establishes what the new
comparator guarantees. The naive monotone closure over-claims.

THIS is the heart of why the discharge calculus is subtle and worth formalizing: "settled" can be
UN-settled by a later layer (until a wire's rank is fully pinned). The C move must use order that is
STABLE — provably ≤ that no later comparator can break — which for the descent means order among
wires whose windows no longer overlap the re-comparing wires. R1 earned this before R5 could inherit
a silently-unsound state. The engine's discharge state must be the SURVIVING order, not the
accumulated-closure order.
