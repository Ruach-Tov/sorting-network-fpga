# Why ScheduleWeaver gives 63, not 60 — the discharge gap (Heath's diagnosis, 2026-08-02)

## THE PUZZLE (Heath)
We HAVE m=60 d=10 words in the catalog (dozens, verified). But ScheduleWeaver — the "pure schedule
structure" generator — produces 63 (Batcher), not 60. Why does the strategy that reaches 60 as a
WORD not work as a schedule-weave?

## THE ANSWER (confirmed): ScheduleWeaver lacks the C letter = lacks discharge
A catalog 60/10 word:
  S1/S1.S1/B.S2.B/B.S3.S3.B/E1.B.E1/B.B.B.B.B.B/B.B.C.C/B.B.C.C/B.B.B.B.C/B.B
  letters: S x6, B x21, E x2, C x5
The C (singleton crossing) appears 5 times, at L7,L8,L9. ScheduleWeaver (bracket + odd-even
repechage = Batcher) has NO C. That is the entire difference.

## WHY C REQUIRES DISCHARGE
C is the LAGGARD-LEADER move (settled with Mavdil, verified n=8): pair each lagging wire with the
leader it shares the most contested ranks with — "defer by tournament depth." To choose a C, the
generator must know, per wire, WHICH RANKS ARE STILL CONTESTED (the window) and WHICH WIRES ARE
SETTLED. That per-wire settled/contested ledger IS the discharge state. The pure schedule structure
does not track it — it only knows the bracket position — so it cannot emit a C. Lacking C, it falls
back to the full repechage, which is Batcher's provably-size-optimal MERGE, giving 63.

## THE 3-COMPARATOR SAVING IS THE C MOVES
Batcher's repechage is size-optimal for MERGING TWO SORTED LISTS. The 60 does not beat it by a
better merge — it beats it by NOT fully sorting before merging (interleaving; verified: optimal-60
never has both halves sorted until the last layer). The C moves are the interleave: they resolve two
rank-contests in one comparator where the repechage would need clean-up passes. Each C is a
discharge-informed shortcut. Five C's, ~3 comparators net saved.

## THE STRUCTURAL POINT (Heath's insight)
ScheduleWeaver = schedule structure WITHOUT discharge = Batcher (63, canonical, always correct).
The vocabulary words that reach 60 = schedule structure WITH discharge-driven C crossings.
So the discharge calculus is not decoration — it is EXACTLY what lets a generator beat the canonical
tournament. The next generator (ScheduleWeaver + discharge) must track the settled/contested ledger
and emit C by the laggard-leader rule. That IS the vocabulary-discharge unification made generative:
the discharge state chooses the C, the C is the letter, the letter is the comparator.
This is why the discharge tie-in is the RIGHT next Lean project — it is the missing 3 comparators.
