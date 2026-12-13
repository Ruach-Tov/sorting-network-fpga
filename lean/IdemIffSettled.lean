/-
  Port of Mavdil's `idem_iff_settled` (isabelle/SettledConservation.thy) to Lean 4.
  CORE LEAN ONLY — no Mathlib. Sets are modelled as predicates (Config → Prop),
  which is exactly what `Set` is under the hood. This tests Lean 4's core proving
  on our own material, without leaning on Mathlib automation.

  Isabelle statement:
    idem_iff_settled: assumes c = (a,b), a < b
      shows  img_step c S = S  ⟷  settledS S a b

  A comparator (a,b) is IDEMPOTENT on the reachable set S exactly when the pair
  (a,b) is already SETTLED in S. Ported by Iyun, 2026-07-28.
-/

abbrev Config := Nat → Nat

-- A "set" of configs is a predicate. `v ∈ S` is `S v`.
abbrev ConfigSet := Config → Prop

-- apply_comp (a,b) v : min on a, max on b, others unchanged.
def applyComp (a b : Nat) (v : Config) : Config :=
  fun x => if x = a then min (v a) (v b)
           else if x = b then max (v a) (v b)
           else v x

-- settledS S a b : every config in S already has v a ≤ v b.
def settledS (S : ConfigSet) (a b : Nat) : Prop :=
  ∀ v, S v → v a ≤ v b

-- img_step (a,b) S : the image set { applyComp a b w | S w }.
def imgStep (a b : Nat) (S : ConfigSet) : ConfigSet :=
  fun v => ∃ w, S w ∧ applyComp a b w = v

/-- If the pair is settled, the comparator is a no-op on each config. -/
theorem applyComp_id_of_settled {a b : Nat} (hab : a < b) {v : Config}
    (hv : v a ≤ v b) : applyComp a b v = v := by
  funext x
  unfold applyComp
  by_cases hxa : x = a
  · subst hxa; simp [Nat.min_eq_left hv]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa, Nat.max_eq_right hv]
    · simp [hxa, hxb]

/-- THE THEOREM: idem_iff_settled.
    The comparator (a,b) with a < b is idempotent on S (imgStep = S)
    iff the pair (a,b) is settled in S.
    Set equality here is pointwise: ∀ v, imgStep a b S v ↔ S v. -/
theorem idem_iff_settled {a b : Nat} (hab : a < b) (S : ConfigSet) :
    (∀ v, imgStep a b S v ↔ S v) ↔ settledS S a b := by
  constructor
  · -- forward: if imgStep = S then settled.
    intro hidem v hv
    -- v ∈ S, and by hidem v ∈ imgStep, so v = applyComp a b w for some w ∈ S.
    have hv' : imgStep a b S v := (hidem v).mpr hv
    obtain ⟨w, _, hw⟩ := hv'
    -- v = applyComp a b w ⟹ v a = min (w a) (w b) ≤ max (w a) (w b) = v b.
    subst hw
    -- goal (after unfolding applyComp at a and b):
    --   applyComp a b w a ≤ applyComp a b w b
    have hne : a ≠ b := Nat.ne_of_lt hab
    have hne' : b ≠ a := fun h => hne h.symm
    show applyComp a b w a ≤ applyComp a b w b
    unfold applyComp
    simp only [if_pos, if_neg hne, if_neg hne']
    -- goal: min (w a) (w b) ≤ max (w a) (w b)
    -- LIBRARY-LEMMA PROVENANCE (Heath's reconnection discipline, 2026-07-28):
    --   EXPECTED NAME (guessed): `Nat.min_le_max`   — does NOT exist in core Lean (verified).
    --   ALSO TRIED: unqualified `min_le_max`        — not in core Lean either.
    --   LIKELY TRUE NAME (Mathlib): `min_le_max : min a b ≤ max a b`  (LinearOrder lattice lemma).
    --   HAND-PROOF (used here, core-only): min ≤ (right) ≤ max, via the two component lemmas below.
    --   TODO when Mathlib is on-path: replace with `exact min_le_max` and confirm the name.
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_max_right _ _)
  · -- backward: if settled then imgStep = S (pointwise).
    intro hset v
    constructor
    · -- imgStep a b S v → S v
      rintro ⟨w, hwS, hw⟩
      have : applyComp a b w = w := applyComp_id_of_settled hab (hset w hwS)
      rw [this] at hw; rw [← hw]; exact hwS
    · -- S v → imgStep a b S v
      intro hvS
      exact ⟨v, hvS, applyComp_id_of_settled hab (hset v hvS)⟩

#check @idem_iff_settled
