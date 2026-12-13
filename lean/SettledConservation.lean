/-
  Port of isabelle/SettledConservation.thy to Lean 4 — the CORE of the discharge calculus.
  Builds on DischargeCalculus.lean. Core Lean only. Ported by Iyun, 2026-07-28.

  The load-bearing results:
    settled_conserved : a settled pair (i,j) stays settled at its carry-image after a comparator.
    idem_iff_settled  : a comparator (a,b), a<b, is idempotent on S iff (a,b) is settled in S.

  Sets are predicates (Config → Prop), as in the standalone port. Mathlib-free.
-/
import «DischargeCalculus»

abbrev ConfigSet := Config → Prop

/-- settledS S i j : every config in S has v i ≤ v j. -/
def settledS (S : ConfigSet) (i j : Nat) : Prop := ∀ v, S v → v i ≤ v j

/-- img_step (a,b) S : the image set. -/
def imgStep (c : Comparator) (S : ConfigSet) : ConfigSet :=
  fun v => ∃ w, S w ∧ applyComp c w = v

/-- swap_idx (a,b) x : swap a↔b, fix others.
    LEAN-IDIOM NOTE (learned, 2026-07-28): use projections c.1/c.2, NOT `let (a,b) := c`.
    Destructuring via `let` inside the def + `obtain ⟨a,b⟩ := c` in the proof creates a
    scope mismatch (the unfolded goal uses c.1/c.2, not the obtain'd a/b -> "unknown
    identifier a"). Projections avoid it entirely. In Isabelle `(let (a,b)=c in ...)` +
    `cases c` composes cleanly; Lean prefers projections here. -/
def swapIdx (c : Comparator) (x : Nat) : Nat :=
  if x = c.1 then c.2 else if x = c.2 then c.1 else x

theorem swapIdx_involutive (c : Comparator) (x : Nat) :
    swapIdx c (swapIdx c x) = x := by
  unfold swapIdx
  by_cases hxa : x = c.1
  · subst hxa
    by_cases hab : c.1 = c.2
    · rw [hab]; simp
    · simp
  · by_cases hxb : x = c.2
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

/-- carry (a,b) (i,j): if i=b or j=a, swap both indices; else unchanged.
    (Projections c.1/c.2, p.1/p.2 — same idiom lesson as swapIdx.) -/
def carry (c : Comparator) (p : Nat × Nat) : Nat × Nat :=
  if p.1 = c.2 ∨ p.2 = c.1 then (swapIdx c p.1, swapIdx c p.2) else p

/-- applyComp value at a wire, unfolded (helper). -/
theorem applyComp_at (a b x : Nat) (v : Config) :
    applyComp (a, b) v x =
      (if x = a then min (v a) (v b) else if x = b then max (v a) (v b) else v x) := rfl

/-- settled_comparator_pair: after (a,b) with a<b, the pair (a,b) is settled in the image.
    (The comparator creates its own settled pair.) -/
theorem settled_comparator_pair (a b : Nat) (hab : a < b) (S : ConfigSet) :
    settledS (imgStep (a, b) S) a b := by
  intro v hv
  obtain ⟨w, _, hw⟩ := hv
  subst hw
  have hne : a ≠ b := Nat.ne_of_lt hab
  have hba : b ≠ a := fun h => hne h.symm
  simp only [applyComp_at, if_pos, if_neg hne, if_neg hba]
  -- min (w a) (w b) ≤ max (w a) (w b)
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_max_right _ _)

/-- If pair settled, the comparator is a no-op on each config (idempotence core). -/
theorem applyComp_id_of_settled {a b : Nat} (hab : a < b) {v : Config}
    (hv : v a ≤ v b) : applyComp (a, b) v = v := by
  funext x
  simp only [applyComp_at]
  by_cases hxa : x = a
  · subst hxa; simp [Nat.min_eq_left hv]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa, Nat.max_eq_right hv]
    · simp [hxa, hxb]

/-- idem_iff_settled: (a,b), a<b, idempotent on S (imgStep = S pointwise) iff (a,b) settled. -/
theorem idem_iff_settled {a b : Nat} (hab : a < b) (S : ConfigSet) :
    (∀ v, imgStep (a, b) S v ↔ S v) ↔ settledS S a b := by
  constructor
  · intro hidem v hv
    have hv' : imgStep (a, b) S v := (hidem v).mpr hv
    obtain ⟨w, _, hw⟩ := hv'
    subst hw
    have hne : a ≠ b := Nat.ne_of_lt hab
    have hba : b ≠ a := fun h => hne h.symm
    simp only [applyComp_at, if_pos, if_neg hne, if_neg hba]
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_max_right _ _)
  · intro hset v
    constructor
    · rintro ⟨w, hwS, hw⟩
      have : applyComp (a, b) w = w := applyComp_id_of_settled hab (hset w hwS)
      rw [this] at hw; rw [← hw]; exact hwS
    · intro hvS
      exact ⟨v, hvS, applyComp_id_of_settled hab (hset v hvS)⟩

/-- settled_trans: settledness is transitive (settled i j, settled j k ⟹ settled i k). -/
theorem settled_trans (S : ConfigSet) (i j k : Nat)
    (hij : settledS S i j) (hjk : settledS S j k) : settledS S i k := by
  intro v hv
  exact Nat.le_trans (hij v hv) (hjk v hv)

#check @settled_comparator_pair
#check @idem_iff_settled
#check @settled_trans
#check @swapIdx_involutive

/-- SETTLED_CONSERVED (load-bearing carry monotonicity). Faithful port of Isabelle's proof.
    Finitely many index-cases; each is a min/max inequality from w i ≤ w j. `split` resolves
    the residual if-guards (which omega alone cannot read) then omega closes with min/max. -/
theorem settled_conserved {a b i j : Nat} (hab : a < b) (S : ConfigSet)
    (hs : settledS S i j) :
    settledS (imgStep (a, b) S) (carry (a, b) (i, j)).1 (carry (a, b) (i, j)).2 := by
  intro v hv
  obtain ⟨w, hwS, hw⟩ := hv
  subst hw
  have hwij : w i ≤ w j := hs w hwS
  have hab' : a ≠ b := Nat.ne_of_lt hab
  simp only [carry, swapIdx, applyComp_at]
  by_cases hib : i = b <;> by_cases hja : j = a <;>
    by_cases hia : i = a <;> by_cases hjb : j = b <;>
    subst_vars <;> (try simp_all) <;> (try (split <;> omega)) <;> (try omega)
