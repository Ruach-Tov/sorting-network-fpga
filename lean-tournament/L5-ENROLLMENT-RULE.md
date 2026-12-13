# The L5+ enrollment rule (recovered from Heath+Mavdil conv 134, Jul 30-31)

## The construction (Heath's, WORKING -- ignore the skeptical objections raised at the time)

TOURNAMENT-0 sets, after the S1 opening:
  min-set: {0,4,8,12}  candidates for global MIN
  max-set: {3,7,11,15} candidates for global MAX
  mixed:   {1,2,5,6,9,10,13,14}  (t0 done for them -> t1)

After each layer the extreme sets SHED:
  min-set -> {0,8}, min-set-shed {4,12}
  max-set -> {7,15}, max-set-shed {...}

## THE L5 RULE: enroll just-finished-t0 wires into t1, ACROSS tournaments
- A wire that FINISHED t=0 (reached depth 3 = full t0 allocation) needs ENROLLING in t=1.
- L5 pairs a t1 wire with a just-finished-t0 shed wire -- a CROSS-TOURNAMENT comparison.
  e.g. (1,4): wire 1 in t1 (depth 2), wire 4 just finished t0 (depth 3). This ENROLLS wire 4 into t1.
- WRONG rule (rejected in conv): "equal depth within reach" -> picks (1,2), both t1. NOT it.
- The 60/10 L5 = (1,4)(2,8)(3,12)(5,10)(6,9)(7,13)(11,14) -- 7 comparators (not the naive 4).
  (1,4) brings wire 4, (2,8) brings wire 8 -- the min-side sheddings enrolled into t1.
  Some within-pairs (like (1,2)) are DEFERRED to L6.

## THE RULE IS A STRICT FILTER
Heath's rule selects EXACTLY ONE of the five (n=8) / many (n=16) optimal completions -- the canonical
one that "engages both extremes and sheds a middle in both classes." So the construction picks a
CANONICAL network, not just any optimal one. Stronger than universality.

## CLASS SORTS
- 6-class sorts FOLD-then-s2 (not s2-then-s1): fold splits into low/high triples, then stride-2 within.
- L7 is the first cross-class move (in the t1 tournament proper).

## KEY: depth = a wire's t0 allocation. When depth is spent, the wire enrolls in the next tournament.
