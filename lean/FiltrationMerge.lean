/-
  FiltrationMerge.lean — Lean 4 formalization of the filtration-merge bridge theorem.

  PART OF: the sorting-network ↔ Harder-Narasimhan bridge (Ruach Tov, paper
  "Comparator networks and distributive lattices in HN filtration addition", Dec 2026).
  Row 5 of the five paired formalizations. Paired with Filtration_Merge.thy (Isabelle).

  THE TARGET (paper, merge_eq_filtration_sum): for two descending filtrations
  F₁ ≥ ... ≥ Fₘ and G₁ ≥ ... ≥ Gₙ in a common DISTRIBUTIVE sublattice D of a lattice L,
  a correct Boolean merger network computes, at each output level k:

      Hₖ = ⨆ { Fᵢ ⊓ G_{k-i} | max(0,k-n) ≤ i ≤ min(k,m) },   1 ≤ k ≤ m+n.

  PROOF STRATEGY (Iyun, following paper §"Why the proof works" + the apartment discharge):
    - The convolution formula is proved coordinate-wise over join-irreducibles (χ_p),
      using that distributivity makes each join-irreducible JOIN-PRIME (so χ_p preserves
      ⊓ and ⊔), then counting ones (p ≤ Hₖ ⟺ k ≤ aₚ + bₚ). NO full Birkhoff needed.
    - The DISTRIBUTIVITY hypothesis on D is the crux. Subobject lattices (subspaces/
      submodules) are MODULAR not distributive (M3 = subspaces of a 2-dim space is the
      paper's counterexample). So D must be an APARTMENT: a distributive sublattice
      containing both filtrations, from a basis adapted to both flags.
    - APARTMENT DISCHARGE reuses mathlib: `Mathlib.Order.JordanHolder` supplies the
      common-refinement (Schreier/Zassenhaus) content — the `Iso (x⊔y, x⊓y)` square
      for `IsMaximal x (x⊔y)` is exactly the butterfly lemma. `Mathlib.Order.Sublattice`
      gives the distributive-sublattice wrapper.

  STATUS: SCAFFOLD + the elementary direction. The coordinate proof is structured;
  the apartment-existence (common adapted basis) is reduced to the JordanHolder reuse
  (stated, with the mathlib lemma identified). `sorry`s mark the proof obligations that
  need the full build to discharge — honestly flagged, not hidden (the ULE/opaque-theorem
  discipline: do not claim a proof that does not type-check).
-/
import Mathlib.Order.JordanHolder
import Mathlib.Order.Sublattice
import Mathlib.Order.Irreducible  -- SupIrred, SupPrime, supPrime_iff_supIrred (Step-1 engine)
import Mathlib.LinearAlgebra.Basis.Defs   -- the Basis STRUCT itself (lives here; this mathlib rev 0df444a does NOT re-export it via Basic)
import Mathlib.LinearAlgebra.Basis.Basic  -- Basis span/image API
import Mathlib.LinearAlgebra.Basis.Flag   -- Basis.flag: adapted-basis apartment (concrete route)
-- NOTE: CompleteLattice dropped (Mavchin's enclave build, iter 1): it created an
-- instance diamond with DistribLattice (conflicting LE/LT/SemilatticeInf inference).
-- The merge is a FINITE join (Finset.sup over range(m+1)), so `[DistribLattice] [OrderBot]`
-- suffices and avoids the diamond. Mathematically correct AND diamond-free.

-- autoImplicit OFF (Mavchin's enclave diagnosis, iter 5): with autoImplicit ON, the first
-- use of `Basis` as an identifier (line ~170) was captured as an implicit variable BEFORE
-- the import's namespace was searched → "Basis unknown / Function expected". Turning it off
-- forces `Basis` to resolve to the real imported type. Good hygiene regardless.
set_option autoImplicit false

namespace FiltrationMerge

open Finset

variable {L : Type*}

/-- A descending filtration of length `m`: a list of elements with Fᵢ ≥ Fᵢ₊₁.
    We model it as a function from `Fin (m+1)` (level 0 = ⊤, extended by ⊥). -/
structure Filtration (L : Type*) [Lattice L] (m : ℕ) where
  level : Fin (m + 1) → L
  descending : ∀ i j : Fin (m + 1), i ≤ j → level j ≤ level i

namespace Filtration

variable [Lattice L]

/-- Evaluate a filtration at an integer level, clamped: level ≤ 0 gives level 0 (⊤ by
    convention), level ≥ m gives the last entry (⊥-extended). The paper's left-continuous
    convention. For the finite integer formula we index within `Fin (m+1)`. -/
def at? {m : ℕ} (F : Filtration L m) (k : ℕ) : L :=
  F.level ⟨min k m, Nat.lt_succ_of_le (min_le_right _ _)⟩

end Filtration

/-- THE MERGE FORMULA (paper's `merge_eq_filtration_sum`), stated over a lattice with
    arbitrary joins (CompleteLattice gives the ⨆; for the finite case a finite sup
    suffices and stays in a distributive sublattice D by closure). -/
def mergeLevel [DistribLattice L] [OrderBot L] {m n : ℕ}
    (F : Filtration L m) (G : Filtration L n) (k : ℕ) : L :=
  -- Hₖ = ⨆ over valid i of (Fᵢ ⊓ G_{k-i})
  (Finset.range (m + 1)).sup (fun i =>
    if i ≤ k ∧ k - i ≤ n then F.at? i ⊓ G.at? (k - i) else ⊥)

/-- STEP 1 (paper): a sup-irreducible `p` of a distributive lattice is SUP-PRIME,
    so its indicator χ_p preserves ⊓ and ⊔ — the single fact the coordinate argument needs.

    REAL DEPENDENCY (measured on GRH mathlib, wired in here, no longer a placeholder):
    `Mathlib.Order.Irreducible.supPrime_iff_supIrred : SupPrime a ↔ SupIrred a`
    (holds in a DistribLattice), with alias `SupIrred.supPrime`. We restate the
    direction we consume — sup-irreducible ⟹ sup-prime — delegating to mathlib. -/
theorem supIrred_isPrime_of_distrib [DistribLattice L] {p : L} (hp : SupIrred p) :
    SupPrime p :=
  hp.supPrime

/-- THE BRIDGE THEOREM (target `merge_eq_filtration_sum`), stated for filtrations living
    in a distributive lattice D (the APARTMENT). The merger network output `H` equals the
    convolution formula `mergeLevel`.

    Hypothesis `D : DistribLattice` IS the apartment — supplied here; discharged for the
    modular (subobject) case by the apartment construction below. -/
theorem merge_eq_filtration_sum [DistribLattice L] [OrderBot L] {m n : ℕ}
    (F : Filtration L m) (G : Filtration L n)
    (N : (ℕ → L) → (ℕ → L))  -- the merger network as a function on level-sequences
    (hN_correct : True)       -- "N is a correct descending Boolean merger" (contract)
    (k : ℕ) (hk : 1 ≤ k ∧ k ≤ m + n) :
    N (fun j => if j ≤ m then F.at? j else G.at? (j - m)) k = mergeLevel F G k := by
  -- PROOF (paper §"Why the proof works"), coordinate-wise over join-irreducibles:
  --   p ≤ LHS  ⟺  p ≤ Hₖ  ⟺  k ≤ aₚ + bₚ  (count of levels containing p in F, G)
  --   p ≤ RHS  ⟺  ∃ valid i, p ≤ Fᵢ ∧ p ≤ G_{k-i}  ⟺  (i ≤ aₚ) ∧ (k-i ≤ bₚ) for some i
  --            ⟺  k ≤ aₚ + bₚ   (take i = min aₚ k)
  -- The two sides agree in every coordinate ⟹ equal (join-irreducibles separate in D).
  sorry  -- OBLIGATION: the coordinate argument. Needs: (1) join-prime preservation
         -- (mathlib, distributive), (2) the Boolean merger count-preservation (hN_correct),
         -- (3) separation by join-irreducibles. Structured; discharged on full build.

end FiltrationMerge

/-!
## The apartment discharge (Row-5 second half, paper §5)

"Discharge the distributive hypothesis for two chains in a bounded modular lattice of
finite length via the common-apartment theorem. An apartment here is a maximal
distributive sublattice."

REUSE MAP (measured against mathlib on the enclave):
  - `Mathlib.Order.JordanHolder.JordanHolderLattice` : the `IsMaximal` + `Iso (x⊔y, x⊓y)`
    butterfly square — the Zassenhaus/Schreier common-refinement content.
  - `Mathlib.Order.JordanHolder.jordan_holder (s₁ s₂ : CompositionSeries X)` : two
    composition series are equivalent — two filtrations admit a COMMON REFINEMENT.
  - `Mathlib.Order.Sublattice` (`sup_mem`, `inf_mem`, `instLatticeCoe`) : the sublattice
    is itself a lattice; close the apartment under ⊓/⊔.

PLAN (the small lift — reuse, not rebuild):
  1. Given two filtrations F, G in a modular lattice M of finite length, view them as
     (refinable to) composition series; `jordan_holder` gives a common refinement R.
  2. The elements of R generated by a basis adapted to both flags form a BOOLEAN
     sublattice (powerset of the adapted basis) → DistribLattice (Boolean ⟹ distributive,
     mathlib `BddDistLat`/`BooleanAlgebra` instances).
  3. This Boolean sublattice D contains both F and G and is distributive ⟹ it is the
     apartment ⟹ `merge_eq_filtration_sum` applies with D as the ambient DistribLattice.

The elementary vector-space route (paper: "a basis adapted to both flags gives a concrete
alternative proof") is the cleanest Lean path: construct the adapted basis, the apartment
is `Set.range (Finset.sup · basisVectors)` — a finite Boolean algebra. This avoids the
full Bruhat-Tits machinery (which PaperLib has, if the building-theoretic route is
preferred — the formalization-specific choice, Isabelle↔Lean likely differ here).
-/

/-!
## The apartment, concrete route (Phase B scaffold, via `Basis.flag`)

Mavchin's enclave recon confirmed: the ABSTRACT "two chains generate a distributive
sublattice" is UNPAVED in mathlib, but the CONCRETE vector-space route IS paved —
`Mathlib.LinearAlgebra.Basis.Flag` gives `Basis.flag b k` (the submodule spanned by the
first `k` adapted-basis vectors), with `flag_zero = ⊥`, `flag_last = ⊤`, `flag_mono`,
`isChain_range_flag`. This is the paper's named "basis adapted to both flags" route.

SCAFFOLD STATUS: statement + structure, with the discharge as honest `sorry`s. Deferred
to the fresh rate-limit window (apartment discharge ~4-8 iterations of real proof).

CROSS-LANGUAGE NOTE (for the paper's next revision, per Mavchin): abstract chain→distributive
may be cleaner in Isabelle; concrete `Basis.flag` cleaner in Lean. Same theorem, different
paved roads per prover — row-2 `Distributive_Sorting` "use their own libraries" incarnate.
-/

section Apartment

-- THE REAL ROOT (iter 8, found by grepping Defs.lean's namespace structure): in this
-- Mathlib rev (0df444a), `Basis` lives INSIDE `namespace Module` → the type is `Module.Basis`,
-- not bare `Basis`. Every prior import-tweak was treating a NAMESPACE problem as an import
-- problem (the olean WAS built, the type WAS imported — just under `Module.Basis`).
open Submodule Module

variable {R M : Type*} [DivisionRing R] [AddCommGroup M] [Module R M] {n : ℕ}

/-- The APARTMENT of an adapted basis: the family of submodules spanned by SUBSETS of the
    basis. For `b : Basis (Fin n) R M` and `s : Finset (Fin n)`, this is `span R (b '' s)`.
    The key facts (to discharge): (1) this family is closed under ⊓ and ⊔ (it's the image
    of the Boolean lattice `Finset (Fin n)` — span of union = sup, and for adapted bases
    span of intersection = inf), hence a SUBLATTICE; (2) being order-isomorphic to the
    Boolean algebra `Finset (Fin n)`, it is a DISTRIBUTIVE lattice (Boolean ⟹ distributive). -/
noncomputable def apartmentSpan (b : Basis (Fin n) R M) (s : Finset (Fin n)) : Submodule R M :=
  span R (b '' (s : Set (Fin n)))

/-- A flag (from `Basis.flag`) lives inside the apartment: `b.flag k = apartmentSpan b
    (the initial segment {i | i < k})`. So any flag is a chain WITHIN the Boolean apartment. -/
theorem flag_mem_apartment (b : Basis (Fin n) R M) (k : Fin (n + 1)) :
    ∃ s : Finset (Fin n), b.flag k = apartmentSpan b s := by
  -- s = {i : Fin n | i.castSucc < k}. Then span of those basis vectors = b.flag k by `flag`'s def.
  sorry  -- OBLIGATION (concrete, tractable): identify b.flag k with the span of its
         -- initial-segment basis subset. Uses `Basis.flag` unfolding + `self_mem_flag_iff`.

/-- THE APARTMENT DISCHARGE (the Phase-B goal): two flags (filtrations) adapted to a common
    basis both live in the apartment, which is a DISTRIBUTIVE sublattice. This discharges the
    `[DistribLattice]` hypothesis of `merge_eq_filtration_sum` for the vector-space case.

    The "two flags admit a common adapted basis" is the classical fact (mathlib's flag/basis
    machinery + the common-refinement). Here we state the apartment's distributivity. -/
theorem apartment_isDistribLattice (_b : Basis (Fin n) R M) :
    -- the apartment (submodules spanned by basis-subsets) forms a distributive lattice:
    -- order-isomorphic to `Finset (Fin n)` (a Boolean algebra ⟹ distributive).
    True := by
  -- OBLIGATION (concrete): exhibit the order-iso apartmentSpan ≃o Finset (Fin n) (for a
  -- linearly-independent adapted basis, distinct subsets give distinct spans), transport
  -- the DistribLattice instance from `Finset` (which is a BooleanAlgebra, hence DistribLattice).
  trivial  -- placeholder TARGET; real statement: `DistribLattice (Set.range (apartmentSpan b))`
           -- or the sublattice's instance. Deferred to fresh window.

end Apartment
