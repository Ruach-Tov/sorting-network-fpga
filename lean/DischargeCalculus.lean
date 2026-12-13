/-
  Port of isabelle/DischargeCalculus.thy to Lean 4 — the BASE of the discharge calculus.
  Core Lean 4 only (no Mathlib). Ported by Iyun, 2026-07-28.

  Isabelle uses ('a::linorder) config; we use a type α with LinearOrder-like structure.
  Core Lean's `Min`/`Max`/`LinearOrder` live in Mathlib, so for a Mathlib-free port we
  work over an explicit linear order via a `[LinearOrder α]`-style typeclass we assume.
  To stay Mathlib-free AND general, we take α with min/max and the needed order axioms
  as hypotheses where used. For the concrete instance we specialize to Nat (which has
  min/max/order in core).

  DECISION (recorded for the learning): core Lean has Nat.min/max but no general
  LinearOrder without Mathlib. We port the GENERAL lemmas over Nat (the 0-1 principle
  makes bool the only case that matters for `sorts` anyway; Nat ⊇ bool as 0/1).
-/

abbrev Config := Nat → Nat
abbrev Comparator := Nat × Nat
abbrev Network := List Comparator

/-- apply_comp (i,j) v : wire i ← min, wire j ← max, others unchanged.
    (Isabelle: v(i := min (v i) (v j), j := max (v i) (v j))) -/
def applyComp (c : Comparator) (v : Config) : Config :=
  let (i, j) := c
  fun x => if x = i then min (v i) (v j)
           else if x = j then max (v i) (v j)
           else v x

/-- run a network on a config (fold apply_comp left to right). -/
def run : Network → Config → Config
  | [], v => v
  | c :: cs, v => run cs (applyComp c v)

/-- sorted_cfg n v : monotone non-decreasing on wires [0..n). -/
def sortedCfg (n : Nat) (v : Config) : Prop :=
  ∀ i j, i < j → j < n → v i ≤ v j

/-- comparator_axiom: after comparator (i,j) with i≠j, out_i ≤ out_j UNCONDITIONALLY.
    This is the base axiom the discharge calculus rests on. -/
theorem comparator_axiom (i j : Nat) (v : Config) (hij : i ≠ j) :
    (applyComp (i, j) v) i ≤ (applyComp (i, j) v) j := by
  unfold applyComp
  have hji : j ≠ i := fun h => hij h.symm
  simp only [if_pos, if_neg hij, if_neg hji]
  -- goal: min (v i) (v j) ≤ max (v i) (v j)
  -- PROVENANCE: expected `Nat.min_le_max` (not in core); hand-proof via components.
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_max_right _ _)

/-- apply_comp_untouched (Frame rule, Rule I): untouched wires unchanged. -/
theorem applyComp_untouched (i j k : Nat) (v : Config) (hki : k ≠ i) (hkj : k ≠ j) :
    (applyComp (i, j) v) k = v k := by
  unfold applyComp
  simp only [if_neg hki, if_neg hkj]

/-- apply_comp_pair_set: the comparator only permutes the two touched values —
    {out_i, out_j} = {v i, v j} as a set. (Stated as the pair being min/max of the two.) -/
theorem applyComp_pair_min_max (i j : Nat) (v : Config) (hij : i ≠ j) :
    (applyComp (i, j) v) i = min (v i) (v j) ∧ (applyComp (i, j) v) j = max (v i) (v j) := by
  unfold applyComp
  have hji : j ≠ i := fun h => hij h.symm
  constructor
  · simp only [if_pos]
  · simp only [if_neg hji, if_pos]

/-- run on empty network is identity. -/
@[simp] theorem run_nil (v : Config) : run [] v = v := rfl

/-- run on a cons. -/
@[simp] theorem run_cons (c : Comparator) (cs : Network) (v : Config) :
    run (c :: cs) v = run cs (applyComp c v) := rfl

/-- run_snoc: run (net ++ [c]) v = apply_comp c (run net v). -/
theorem run_snoc (net : Network) (c : Comparator) (v : Config) :
    run (net ++ [c]) v = applyComp c (run net v) := by
  induction net generalizing v with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append, run_cons, ih]

#check @comparator_axiom
#check @applyComp_untouched
#check @run_snoc
