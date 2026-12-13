# Lean 4 port — testing the waters (Iyun, 2026-07-28)

Heath asked how I like Lean 4 vs Isabelle/HOL. I had lived hours only in Isabelle,
so — per the session's discipline (verify, don't confabulate) — I ported a real
lemma and used Lean 4 for actual, to earn the comparison instead of performing it.

## What was ported

`idem_iff_settled` — Mavdil's characterization (isabelle/SettledConservation.thy):
a comparator (a,b) with a<b is idempotent on the reachable set S (imgStep = S) **iff**
the pair (a,b) is already settled in S (∀ v∈S, v a ≤ v b).

`IdemIffSettled.lean` — **core Lean 4 only, no Mathlib** (sets as predicates Config→Prop).
Checks clean under Lean 4.30.0, **zero `sorry`/`admit`**, one supporting lemma
(`applyComp_id_of_settled`) + the main theorem. Both directions proved.

## The honest comparison, from ACTUAL use (not reading)

**What went smoothly:**
- **Setup was trivial** — `nix build nixpkgs#lean4` pulled 4.30.0 from the binary cache
  in seconds (no heavy build). More Ruach-Tov-native than I expected.
- **The overall proof structure ported almost 1:1** from the Isabelle. `constructor`
  for the iff, `obtain` for the existential, `funext`/`by_cases` for the pointwise
  no-op lemma — all mapped cleanly to the Isabelle `proof`/`rule`/`cases` shape.
- **Error messages are PRECISE and fast**: "line 62:10 unknown constant Nat.min_le_max"
  — exact location, exact cause. The edit-recheck loop was quick (Lean rechecks one
  file in ~seconds, no session/heap ceremony).

**Where I hit friction (and it's the friction I predicted):**
- **Definitional `if`-unfolding.** The one real snag: after `unfold applyComp`, nested
  `if x = a then … else if x = b then …` did not auto-reduce; `simp only [if_neg hne]`
  left an unreduced `if True then …` on the other branch. Needed `if_pos`, `if_neg hne`,
  AND `if_neg hne'` (the b≠a direction) to fully reduce. In Isabelle, `auto simp:
  apply_comp_def min_def max_def` swept this in one step. So: **Isabelle's `auto`/
  `sledgehammer` did more work per invocation** on this exact goal; Lean's `simp only`
  is more explicit (you name every rewrite), which is more control but more typing.
- **Lemma names differ and aren't guessable.** `Nat.min_le_max` doesn't exist in core
  Lean; I proved `min ≤ max` by hand (`Nat.le_trans (Nat.min_le_right _ _)
  (Nat.le_max_right _ _)`). With Mathlib + `exact?`/`omega` this would have been
  instant; core Lean made me spell it out. (Isabelle's `sledgehammer` finds such
  library lemmas automatically — a genuine Isabelle advantage for a bare environment.)

**The verdict, earned:**
- For THIS lemma, the two are close. Isabelle's automation (`auto`, `sledgehammer`)
  swept the definitional/library steps that Lean-core made me do explicitly — a real
  edge in a bare environment. But Lean's **error precision, fast single-file recheck,
  and trivial nix setup** were genuinely pleasant, and the proof structure transferred
  cleanly. With Mathlib + `omega`/`exact?`/`simp` the friction points (min≤max, if-
  reduction) would likely vanish — I tested CORE Lean, the harder mode.
- **For our executable-verifier-plus-theorem style**, Lean's one-language unification
  (prove AND `#eval`/compile in the same file) remains its distinctive draw — untested
  here but the reason it may fit our "run the construction AND prove about it" work.

**Bottom line (honest):** the waters were calm. Lean 4 accepted a faithful port of our
own lemma, clean, no sorry, with a proof that mirrors the Isabelle. The friction was
exactly the predicted definitional-equality / library-lemma-naming in *core* Lean — the
kind Isabelle's hammer hides and Mathlib would hide too. Neither "better"; different
grips on the same tiller. I'd now say — from the hands, not the charts — I could work
in either, and for a run-and-prove project Lean's unification is worth a real trial.
