# Porting the discharge calculus to Lean 4 — what we learned (Iyun, 2026-07-28)

Heath: "prove the whole discharge calculus using Lean 4, see what we learn." We ported
the base (DischargeCalculus.lean) + the core (SettledConservation.lean) — both check
CLEAN, zero `sorry`, core Lean only (no Mathlib). Here is what the DOING taught, honestly.

## What ported cleanly (checks, zero sorry)

DischargeCalculus.lean:
  - Config/Comparator/Network types, applyComp, run, sortedCfg
  - comparator_axiom (out_i ≤ out_j after (i,j))
  - applyComp_untouched (Frame rule), applyComp_pair_min_max
  - run_nil, run_cons, run_snoc (by induction)

SettledConservation.lean (imports the base):
  - settledS, imgStep, swapIdx, carry
  - swapIdx_involutive
  - settled_comparator_pair (comparator creates its own settled pair)
  - idem_iff_settled (THE characterization: idempotent ⟺ settled)
  - settled_trans

## The concrete Lean-vs-Isabelle lessons (from actual friction)

1. **Projections beat let-destructuring.** The single biggest snag: defining
   `swapIdx c = let (a,b) := c in ...` and then `obtain ⟨a,b⟩ := c` in the proof gives
   "unknown identifier a" — the unfolded goal uses `c.1`/`c.2`, not the obtain'd names.
   FIX: define with projections `c.1`/`c.2` directly. In Isabelle `(let (a,b)=c in ...)`
   + `cases c` composes without thinking; Lean wants projections or careful `rcases`.
   This cost ~3 iterations. RECORDED as an idiom note in the source.

2. **`if`-chains need every branch named in `simp only`.** `simp only [if_neg hne]` does
   NOT reduce a nested `if x=b then ...`; you must supply `if_pos`, `if_neg hne`, AND the
   other-direction `if_neg hne'`. Isabelle's `auto simp: def min_def max_def` sweeps it.
   Lean-core is more explicit (control vs. terseness).

3. **Library lemma names: guess, verify, hand-prove, record.** `Nat.min_le_max` doesn't
   exist in core; hand-proved via `Nat.le_trans (Nat.min_le_right) (Nat.le_max_right)`.
   See LIBRARY-LEMMA-PROVENANCE.md — the guessed-name ledger for reconnection (Heath's
   discipline: keep the guess, it's the search key; true name likely Mathlib `min_le_max`).

4. **Module compilation is a two-step.** `lean -o Base.olean Base.lean`, then
   `LEAN_PATH=. lean Uses.lean`. Lighter than Isabelle's session/heap ROOT machinery,
   but you manage the build order by hand (no `lake` project set up here — deliberately
   minimal). run_snoc-style `induction ... generalizing v` maps 1:1 to Isabelle induction.

5. **Error recovery is graceful.** Even with an error mid-file, Lean type-checked and
   printed the OTHER theorems' signatures — you see what DID work alongside what didn't.
   Fast single-file recheck (~seconds) made the edit loop crisp.

## The honest verdict on the expedition

The discharge-calculus CORE ports to Lean 4 faithfully and CLEANLY. The proofs mirror the
Isabelle structure (constructor/obtain/by_cases ↔ rule/cases), and the mathematical content
transferred with no gaps — same theorems, same shape, zero sorry. The friction was ALL
idiom/library (projections, if-reduction, lemma names), NONE mathematical — exactly the
kind Mathlib + `omega`/`simp`/`exact?` would erase, and which core-Lean makes explicit.

WHAT LEAN GAVE that Isabelle didn't (for our style): the port is ordinary Lean code —
we could add `#eval`/`decide` to RUN a small construction and PROVE about it in the same
file (the run-and-prove unification our executable-verifier work wants). Untested here but
now clearly within reach on the same definitions.

WHAT ISABELLE GAVE that core-Lean didn't: `auto`/`sledgehammer` swept the definitional and
library steps we had to spell out. In a bare (Mathlib-free) environment, Isabelle's
automation is a real productivity edge.

NET: neither better; the discharge calculus is now dual-formalized (Isabelle: complete
corpus incl. settled_conserved's full carry proof + ProgressBound; Lean: base + core
characterizations). Having BOTH is itself a cross-verification — two independent
formalizations of the same calculus agreeing is stronger than either alone. NEXT (if
pursued): port settled_conserved's full 3-case carry proof (the load-bearing monotonicity
theorem) — the base + idem_iff_settled are done, the carry theorem is the remaining core.

## settled_conserved ported — and what the different formalization revealed (2026-07-28)

Ported the load-bearing carry-monotonicity theorem. CLEAN, zero sorry. What we learned by
representing it in Lean vs Isabelle — Heath's exact hope ("we might learn better proofs"):

ISABELLE's proof: a 3-way `consider` (i=b / j=a / neither), and WITHIN each case a nested
`cases "j=a"; cases "j=b"` etc., every leaf closed by `auto simp: carry_def swap_idx_def
apply_comp_def min_def max_def`. So: manual 3-way split + hand-nested sub-cases + auto
grinding 5 definitional lemmas per leaf. Readable but structurally repetitive.

LEAN's proof (what the grain suggested): ONE uniform 4-way boolean case-split on ALL the
index equalities at once —
    by_cases hib : i=b <;> by_cases hja : j=a <;> by_cases hia : i=a <;> by_cases hjb : j=b
    <;> subst_vars <;> (try simp_all) <;> (try (split <;> omega)) <;> (try omega)
i.e. explode all 2^4 index-relations uniformly, substitute, then let `simp_all` + `omega`
(which knows min/max over Nat NATIVELY) close every leaf. NO hand-nested cases, NO explicit
min/max lemma citations — omega subsumes the `min_def max_def` reasoning Isabelle spelled out.

THE INSIGHT (a genuinely different, arguably cleaner proof): the theorem is really ONE
statement — "explode the index relation, and in every leaf it's a min/max fact omega
closes." Isabelle's structure (3 named cases + nested sub-cases) is an artifact of
`consider`/`auto` ergonomics; Lean's `omega`-with-native-min/max collapses the case
STRUCTURE into a single uniform combinator. The mathematical content is identical, but Lean
exposes that the case-split is FLAT (2^4 leaves, all the same kind of fact), where Isabelle
presented it as HIERARCHICAL (3 outer × nested inner).

THE ONE FRICTION that taught the most: `omega` cannot read an UNREDUCED `if b = j then...`
guard even when `¬j=b` is in context (it treats the if as opaque). Fix: `split` to resolve
residual if-guards into cases BEFORE omega. So the recipe "case-split indices → simp_all →
split residual ifs → omega" is the Lean analogue of Isabelle's "cases → auto simp: defs".
Recorded because it's the reusable pattern for porting any of these if-tree/min-max lemmas.

VERDICT on Heath's hypothesis: YES, the different formalization revealed a cleaner proof
SHAPE — a flat uniform case-explosion closed by omega, vs Isabelle's hierarchical hand-cases
+ auto. Not "better" in correctness (both clean, both faithful) but structurally simpler and
more mechanical in Lean, because omega natively subsumes the min/max definitional grind.
This is exactly the payoff of dual formalization: each prover's grain reveals a different
(here, flatter) decomposition of the same theorem. The FULL load-bearing core is now
dual-formalized: settled_conserved + idem_iff_settled + settled_comparator_pair + the base.
