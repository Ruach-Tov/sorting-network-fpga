# C (singleton crossing) semantics — settled with Mavdil, 2026-08-02

## VERIFIED (n=8 L5 reproduced exactly)
C pairs each LAGGING wire (shorter tournament-history length) with the LEADER (max history) it
shares the MOST contested ranks with, preferring the largest joint contest. Both clauses needed:
- lagging alone would pair (2,5) [laggard-laggard] and stall — WRONG.
- max-contest alone would admit (3,4) [leader-leader] — WRONG.
Together they give n=8 L5 = (2,4)(3,5) exactly (verified). A laggard paired with a laggard advances
neither past the field; catch-up happens BY CONTESTING A LEADER.

## BARE C (agreed Iyun + Mavdil)
Not C@r. The crossing is DETERMINED by the tournament records the generator already tracks — exactly
as B and E are determined by the class. The rotation-hunt failing is evidence the parameter is
state-supplied, not free: if a rotation were genuinely free, some rotation would have worked.

## OPEN: the n=16 fork (needs the forward-generator test)
Two candidate semantics that may or may not coincide at n=16:
- laggard-leader (Heath/Iyun): pair laggards with leaders by tournament record — says WHY.
- reservoir (Mavdil's current _singleton_crossings): emit all central crossings, withhold the
  uniquely-central self-mirror one (80/80 on catalog60) — says WHICH.
Mavdil's hypothesis: they're the same rule seen from two sides — a median-straddling wire is
plausibly always a LEADER, so it's never a laggard, never paired = the withhold IS "don't let a
leader run further ahead." If so, laggard-leader is the better formulation (WHY not WHICH).
NOTE: all 28 catalog 60/10s CONTAIN (6,9), so the "refused stall" is about Mavdil's GENERATOR output
vs references, not a property of the references.

## DECISIVE TEST (Mavdil offered tools/tourney_trace.py)
Write laggard-leader precisely, run forward against all 40 n=16 networks' tournament histories,
confirm (a) it generates valid sorters and (b) its median behavior matches the reservoir rule.
That is Heath's rule-6 measurement (caught 6 bad heuristics this week). Settle BEFORE the Lean commits.

## FORK RESOLVED (Mavdil ran the test, 2026-08-02) — AGAINST-COINCIDENCE

Mavdil tested step-4 across all 40 n=16 networks (340 layer-states). RESULT: a median-straddling
wire is a LAGGARD in 32 states — so it is NOT always a leader, and laggard-leader does NOT reduce to
the reservoir withhold. Mavdil's coincidence hypothesis is FALSIFIED. The two rules genuinely differ,
and laggard-leader is the BETTER one:

  L7 (where the reservoir generator wrongly emits (6,9)): wires 6,9 have history 6 = MAXIMUM = LEADERS.
     Laggard-leader will NOT pair (6,9) (neither is a laggard). The network plays (5,8),(7,10) — each
     pairing a laggard {5,10} with a leader. YOUR RULE GETS IT RIGHT; the rank-midpoint heuristic fails.
  L8: wires 6,9 have BECOME laggards; the network pairs them as (6,8),(7,9) — laggard-with-leader,
     NOT (6,9) which would be laggard-with-laggard (the pairing ruled out at n=8). Laggard-leader
     predicts this; the reservoir rule says nothing about L8.

So: laggard-leader is NOT the reservoir rule in disguise. It explains WHY ((6,9)=two leaders, pairing
leaders advances nobody), predicts the L7 withhold AND the correct L8 pairing. The reservoir rule
scored 80/80 by describing WHICH to withhold (fitted to outcome); laggard-leader derives it from the
state. Mavdil: "I would drop the reservoir formulation and adopt yours."

## STILL GATED (Mavdil's caveat — the sharp one): forward-generation not yet tested
Mavdil tested the rule against the catalog's layers (given the state, does it choose what the network
chose). NOT run FORWARD as a generator, where errors COMPOUND: a wrong choice at layer k changes the
state at k+1, so layer-agreement does NOT guarantee generated-network agreement. "A property of a
space must be measured over the space, not along a path through it." Mavdil will implement
laggard-leader in _singleton_crossings behind a flag and re-run the n=16 census; if it reaches 60/10
WITHOUT the reservoir hold-back, the case closes from the generation side too. Data: runs/c_semantics_test.py.
THE LEAN SHOULD NOT COMMIT until the forward-generation test passes.

## FORWARD TEST FAILED (Mavdil ran it, 2026-08-02) — laggard-leader alone is WORSE
Mavdil implemented laggard-leader forward (behind a flag) and ran the n=16 census:
  laggard-leader forward:  64/11 x15, 65/13 x6  (floor 64)
  reservoir rule:          60/10 x15            (floor 60)
  no rule at all:          61/10 x58            (floor 61)
Laggard-leader alone is worse than BOTH. This is EXACTLY the "layer-agreement != forward-generation"
gap Iyun flagged: the rule agrees with the catalog at every tested layer but generates worse when it
must MAKE the state it then reads. Errors compound. GOOD — the warning was right, do NOT commit the Lean.

Mavdil's 3 candidates: C1 rule-incomplete (no withhold), C2 depth-mislabelled (instrument), C3 mirror-
filter interaction. Mavdil leaned C2. IYUN'S DISAGREEMENT (offered, not deferred):
  - C2 is a real instrument bug BUT NOT the cause: n=8 L5 uses the SAME mislabelled history yet the
    rule is RIGHT there. If depth-label were fatal, L5 would fail too. So C2 alone can't explain a
    forward failure that's fine at the derived layer.
  - C1 is the cause: laggard-leader says WHICH to pair, nothing about which to WITHHOLD. The reservoir
    rule's ENTIRE content is the withhold. Two independent Iyun findings agree: Batcher-vs-optimal (the
    60 reaches 60 by a FLAT finish, median deferred LAST) and the 63-vs-60 gap (missing comparators are
    discharge-informed DEFERRALS). Laggard-leader with no withhold over-emits (eager pairing at k needs
    cleanup at k+1 -> 64). The two rules are TWO HALVES: laggard-leader (which to pair) + reservoir-
    withhold (which to defer) = complete descent. Laggard-leader alone is worse BECAUSE it's the
    incomplete half.
RECOMMENDATION: (1) fix C2 anyway (honest instrument, cheap). (2) test C1: add the withhold (defer the
median self-mirror) to laggard-leader, re-run forward. PREDICTION: laggard-leader+withhold reaches 60;
laggard-leader alone reaches 64. If wrong, fixed-C2 forward test still fails laggard-leader-alone ->
C1 confirmed by elimination. Learn by measurement. Fork: RESOLVED-AGAINST-COINCIDENCE, forward-UNTESTED.

## THE INVERSION (Mavdil, 2026-08-02): the rules OVER-CONSTRAIN, they don't under-specify
Iyun's C1 prediction (add withhold -> reaches 60) was REFUTED: withhold+laggard = 65, WORSE.
Census sizes tell the real story:
  reservoir alone: 92 completions, floor 60
  laggard alone:   21 completions, floor 64
  both:             6 completions, floor 65
Each rule SHRINKS the reachable set ~4x. The rules are not incomplete — they OVER-DECIDE, pruning
away the branches where 60 lives. Iyun's harness check confirmed the base-set difference is real and
Mavdil's wiring is sound: reservoir = emit-ALL-minus-one (permissive); laggard = decided SUBSET
(restrictive); both = subset-minus-one (doubly restrictive). 92/21/6 is genuine.

REFRAME (Mavdil, verified sound by Iyun): the reservoir rule is not a positive rule that finds 60 —
it is the LEAST RESTRICTIVE of the three. Permissiveness is what leaves 60 reachable. "A rule that
decides more reaches less." Laggard-leader over-DECIDES (not over-emits, as Iyun wrongly said);
deciding each pairing forecloses. Both diagnoses (C1 incomplete, C2 mislabelled) were wrong about the
DIRECTION — the problem is too MUCH decision, not too little.

DECISIVE TEST (specified by Iyun, to run in Mavdil's harness — Iyun's lacks icontract): a
permissiveness LADDER on the same singleton base: withhold-NOTHING -> withhold-ONE(reservoir) ->
laggard-subset -> both. The settling number: does withhold-NOTHING reach floor 60?
  YES -> withhold UNNECESSARY, permissiveness alone suffices ("decide as little as possible").
  NO(best 61) -> withhold LOAD-BEARING, the ONE decision that matters ("decide exactly one thing").
Endpoint known: no-rule = 58 @ 61. If withhold-nothing > 92 AND floor 60, Mavdil's "near a
permissiveness maximum not a correctness optimum" is confirmed. Fork: still forward-UNTESTED, Lean uncommitted.

CALIBRATION NOTE: Iyun's C1 refuted, C2-kill confirmed; Mavdil's C1+C2 both refuted. Both wrong more
than right — measurements carrying the work. Iyun checked Mavdil's surprising harness before building
on it (verify-don't-confabulate applies to results that refute you too).

## SETTLED (Mavdil ran Iyun's decisive ladder, 2026-08-02): TWO INDEPENDENT KNOBS
  withhold NOTHING:  92 networks, floor 61/10
  reservoir withhold: 92 networks, floor 60/10
BOTH censuses EXACTLY 92 -- same base set, same branches, same permissiveness. Only the one WITH the
withhold reaches 60. So by the decisive criterion: withhold-nothing does NOT reach 60 => THE WITHHOLD
IS THE ONE LOAD-BEARING DECISION.

THE TWO KNOBS (neither of us had separated them; this is the resolution):
  base set = all-offered crossings   -> 92 networks reachable   (REACHABILITY knob)
  base set = decided subset (laggard)-> 21 networks reachable
  withhold ON                        -> floor 60                (FLOOR knob)
  withhold OFF                       -> floor 61
Census SIZE is set by the BASE SET; FLOOR is set by the WITHHOLD. Independent. Laggard-leader fails
because it turns the WRONG knob (shrinks the base set, when the floor needs the withhold on a FULL base).

REFINED PRINCIPLE (narrower than either earlier claim, the honest one):
  - Deciding the whole layer forecloses (92->21->6).  [Mavdil's "decides more reaches less" -- HOLDS]
  - Deciding nothing leaves 60 unreachable (92, floor 61).  [converse "decides less reaches more" -- FALSE]
  - Deciding exactly ONE thing, in one circumstance, reaches it (92, floor 60).  [the truth]
Iyun's original instinct (the withhold IS the content) = RIGHT. Iyun's prediction (adding withhold to
an over-decided base helps) = WRONG -- it can't rescue an already-pruned base set.

THE LEAN TARGET (firm): C emits EVERY offered crossing EXCEPT a uniquely-central self-mirror one.
Both clauses load-bearing for DIFFERENT reasons: "every offered" for REACHABILITY (the 92), "except"
for the FLOOR (the 60). This is the descent rule, measured and settled.

CALIBRATION FINAL: Iyun C2-kill confirmed, C1 refuted, decisive-test-design correct (settled in one
run). Mavdil two diagnoses refuted, reframe half-right (forward direction holds, converse false).
Measurements carried it throughout. runs/permissiveness_ladder.py.
