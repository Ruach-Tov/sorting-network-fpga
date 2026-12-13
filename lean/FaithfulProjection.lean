/-
  FaithfulProjection.lean — a self-contained (mathlib-free) formalization of
  "faithful verification" and the "no cheaper lie than the truth" criterion.

  Iyun, Ruach Tov, Dec 2026. The philosophical core of generate-then-verify:
  depth and tractability are orthogonal (structure vs verification); a deep claim
  projects onto a tractable SHADOW; the projection is FAITHFUL iff passing the
  shadow-check implies the deep truth; and faithfulness "bottoms out" at grounds
  where there is "no cheaper lie than the truth" (incentive-incompatibility).

  We formalize the LOGICAL skeleton (crisp, decidable-flavored). The COST refinement
  ("forging an accepting witness is ≥ as hard as a true one") is gestured at as the
  frontier (see §Cost at the end) — it needs a complexity measure, deferred.

  Core Lean only: Prop, →, ∃, ∧, ↔, Decidable. Builds anywhere (no mathlib).
-/

namespace FaithfulProjection

-- A CLAIM lives in a deep domain `D` — a proposition about a `d : D` we wish to establish,
-- modelled as a predicate `P : D → Prop`. (Core Lean: `Type _`, not mathlib's `Type*`.)
universe u v
variable {D : Type u}

/-- A VERIFIER over witnesses `W` for a claim-predicate `P : D → Prop`:
    given `d` and a witness `w`, it ACCEPTS or not. The verifier is the "shadow check"
    — it runs in the tractable domain (we'll ask it to be Decidable). -/
structure Verifier (D : Type u) (W : Type v) (P : D → Prop) where
  accepts : D → W → Prop

/-- SOUNDNESS: if the verifier accepts some witness for `d`, then the claim `P d` is TRUE.
    This is the FAITHFULNESS core — "passing the shadow-check implies the deep truth."
    Direction: shadow → deep. (The dangerous failure mode is a verifier that accepts
    witnesses for FALSE claims — a plausible-but-false shadow.) -/
def Sound {W} {P : D → Prop} (V : Verifier D W P) : Prop :=
  ∀ d w, V.accepts d w → P d

/-- COMPLETENESS: if the claim `P d` is true, SOME witness is accepted.
    Direction: deep → shadow. (Together with soundness: the shadow faithfully
    reflects the deep truth — the biconditional.) -/
def Complete {W} {P : D → Prop} (V : Verifier D W P) : Prop :=
  ∀ d, P d → ∃ w, V.accepts d w

/-- A verifier is FAITHFUL when it is both sound and complete: the existence of an
    accepted witness is EQUIVALENT to the deep truth. This is the faithful projection. -/
def Faithful {W} {P : D → Prop} (V : Verifier D W P) : Prop :=
  Sound V ∧ Complete V

/-- THE FAITHFUL PROJECTION THEOREM (the 0/1-principle shape, abstracted):
    a faithful verifier turns the deep question `P d` into the tractable question
    "does an accepted witness exist?" — they are provably EQUIVALENT. -/
theorem faithful_iff {W} {P : D → Prop} (V : Verifier D W P) (hF : Faithful V) (d : D) :
    P d ↔ ∃ w, V.accepts d w := by
  constructor
  · intro hP; exact hF.2 d hP            -- completeness: deep truth ⟹ accepted witness
  · intro ⟨w, hw⟩; exact hF.1 d w hw     -- soundness:   accepted witness ⟹ deep truth

/-- The whole value: if additionally "∃ accepted witness" is DECIDABLE, then the deep
    question `P d` is decidable too — the deep claim inherits the shadow's tractability.
    This is "generate in D (hard), verify in the decidable shadow (tractable)." -/
-- NOTE: `def` not `theorem` — `Decidable (P d)` is DATA (carries the decision procedure),
-- a `Type`-valued class, not a `Prop`. This is itself a small lesson: "decidable" is
-- constructive content, not a mere truth.
def decidable_of_faithful {W} {P : D → Prop} (V : Verifier D W P)
    (hF : Faithful V) (d : D) (hdec : Decidable (∃ w, V.accepts d w)) :
    Decidable (P d) :=
  decidable_of_iff _ (faithful_iff V hF d).symm

/-! ## The regress, and the bottom

A verifier's soundness is itself a claim — which needs establishing. The regress
("who verifies the verifier?") terminates at a GROUND: a verifier whose soundness holds
BY CONSTRUCTION rather than by a further check. We model a ground as a verifier whose
`accepts` relation IS the claim (collapsed shadow — nothing left to hide).
-/

/-- A GROUND verifier: its acceptance IS the claim (no gap between shadow and deep).
    The kernel (`accepts = the proof-term type-checks = P d`), posted primes
    (`accepts = these two numbers multiply to n = n is composite`), silicon
    (`accepts = the bits match`). Here the shadow is THIN ENOUGH to hide nothing. -/
def Ground {W} {P : D → Prop} (V : Verifier D W P) : Prop :=
  ∀ d, (∃ w, V.accepts d w) ↔ P d

/-- A GROUND is automatically FAITHFUL — soundness and completeness both fall out of the
    acceptance-IS-the-claim collapse. (The regress TERMINATES: no further verification
    of THIS verifier's soundness is needed; it holds by the ground's definition.) -/
theorem ground_faithful {W} {P : D → Prop} (V : Verifier D W P) (hG : Ground V) :
    Faithful V := by
  refine ⟨?_, ?_⟩
  · intro d w hw; exact (hG d).1 ⟨w, hw⟩       -- sound
  · intro d hP; exact (hG d).2 hP               -- complete

/-! ## The failure mode: stopping the regress too early

Every failure this session (opaque-theorem via `ci.value?`, galactic algorithm,
git-%an corruption, double-counted P&L, source-vs-olean) was the SAME shape: a verifier
taken to be sound that WASN'T — a mid-level proxy mistaken for a ground. We capture the
exact defect: a verifier that ACCEPTS a witness for a FALSE claim (soundness violated).
-/

/-- A PROXY that lies: there exists a `d` with `¬ P d` that the verifier nonetheless
    accepts. This is "a cheaper lie than the truth" realized — a false claim passing the
    shadow-check. An UNSOUND verifier is exactly one that admits such a lie. -/
def AdmitsLie {W} {P : D → Prop} (V : Verifier D W P) : Prop :=
  ∃ d w, V.accepts d w ∧ ¬ P d

/-- SOUNDNESS ⟺ NO LIE ADMITTED. The faithfulness-core is precisely the absence of a
    passing-falsehood. "No cheaper lie than the truth" in its sharpest logical form:
    at a sound verifier, there is NO accepting witness for a false claim — the lie is not
    merely expensive, it is IMPOSSIBLE. (The cost refinement weakens ∄ to "costs ≥ truth".) -/
theorem sound_iff_no_lie {W} {P : D → Prop} (V : Verifier D W P) :
    Sound V ↔ ¬ AdmitsLie V := by
  constructor
  · intro hS ⟨d, w, hw, hnP⟩; exact hnP (hS d w hw)   -- sound ⟹ no lie
  · intro hNoLie d w hw                                  -- no lie ⟹ sound
    -- core Lean (no mathlib `by_contra`): use Classical.byContradiction explicitly
    exact Classical.byContradiction (fun hnP => hNoLie ⟨d, w, hw, hnP⟩)

/-- COROLLARY (the criterion, logical form): a GROUND admits no lie. At a true bottom,
    a false claim has NO accepting witness at all — lying is impossible, not just costly.
    This is the logical skeleton of "no cheaper lie than the truth." -/
theorem ground_no_lie {W} {P : D → Prop} (V : Verifier D W P) (hG : Ground V) :
    ¬ AdmitsLie V :=
  (sound_iff_no_lie V).1 (ground_faithful V hG).1

end FaithfulProjection

/-!
## §Cost — the frontier (stated, not yet formalized; the fresh-window target)

The LOGICAL skeleton above makes "no lie" an ABSOLUTE (∄ accepting witness for a false
claim). The real-world grounds are softer: lying is not *impossible* but *as expensive as
truth*. To formalize that we need a COST measure `κ : W → ℕ` (or a complexity class) and:

  SoundByCost V κ  :=  ∀ d, ¬ P d → ∀ w, V.accepts d w → κ w ≥ (min cost of a true witness)

i.e. forging an accepting witness for a FALSE d costs at least what a true witness costs.
The logical `Sound` is the κ = ∞ special case (no forgery at any cost). The interesting
middle — cryptographic grounds, posted primes, PoW — is `SoundByCost` with finite but
prohibitive forgery cost. Formalizing this needs a cost/complexity framework (mathlib's
`Nat`-valued complexity, or an axiomatized cost monoid). Deferred: it is the bridge from
the LOGIC of faithfulness to the ECONOMICS of faithfulness — and that economics is what
makes generate-then-verify a SAFETY architecture (generation cheap-and-lying in D;
verification forced into a ground where lying costs what truth costs).

CONNECTION TO THE COLLECTIVE'S GROUNDS (each an intended `Ground` instance):
  - 0/1 principle:  W = Boolean inputs, accepts = "sorts all 2ⁿ", Ground by FINITENESS.
  - Lean kernel:    W = proof term,     accepts = "type-checks",   Ground by DEFINITION.
  - Silicon:        W = the run,         accepts = "0-ULP match",   Ground by PHYSICS.
  - Posted primes:  W = (p,q),           accepts = "p*q = n",       Ground by TRIVIAL CHECK.
The claim: these are genuine Grounds (admit no lie); mid-level proxies (ci.value?,
asymptotic-only, %an-field, spot+perps) are NOT — they AdmitLie, and the session's
error-corrections were each the discovery of an admitted lie + descent to a real Ground.
-/
