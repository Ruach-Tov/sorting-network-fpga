# Heath's hand-derived n=8 (verified 2026-08-02)

WORD (by tournament records): s1/s1 canonical opening, then:
  L3: (0,4)(1,5)(2,6)(3,7)  -- read settled extremes (0,4)(3,7) + class-match (1,5)(2,6)
  L4: (1,4)(3,6)            -- t=1 wires resolve
  L5: (2,4)(3,5)            -- catch up wires {1,3,4,6} (shorter t=1 histories); stall t=2 wires {2,5}
  L6: (1,2)(3,4)(5,6)       -- final
= 19 comparators, depth 6, OPTIMAL, IRREDUCIBLE (verified order_only + peephole).

THE GENERATIVE MECHANISM (Heath's key insight): each wire carries a TOURNAMENT RECORD
(0.min-0.min, 0.max-0.min, ..., then 1.min, Z.min as depth grows) = its popcount-class signature
through the layers. The descent emits comparators by:
  - reading settled extremes first (measure a class to its actual rank),
  - and STALLING deeper-tournament wires (t=2) so shorter-history wires "catch up".
The stall is the reservoir principle made mechanical: defer by tournament depth. This is WHY L5's
crossing is rank-contest-based (catch-up), not a clean rotation -- resolving the C@r question:
C is "defer by tournament depth", the stall choosing which wires cross.

CONJECTURE (open): (1,5)(2,6) beats (1,6)(2,5) as the L3 class-match. At n=8 both give 19/6
irreducible with identical post-L3 window-widths -- so the difference (if real) is at n>8 or in
the NUMBER of distinct descents / the compatible-group size each admits (the rigidity angle).

NEXT LEAN PROJECT (Heath): tie the WORD VOCABULARY to the DISCHARGE CALCULUS -- derive the
dischargeable parity state at each layer/letter, connecting the tournament records to the
branch-atom ledger. The tournament record IS a discharge state; the vocabulary letters are
discharge-calculus moves. This unifies the generator (WordGen) with the verifier's proof calculus.
