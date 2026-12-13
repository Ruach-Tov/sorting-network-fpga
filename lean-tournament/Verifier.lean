/-
  Verifier.lean — the discharge-calculus verifier, in Lean. Port of verifier.py (Heath, 2026-08-03:
  "an all-Lean toolchain, verifier, generator, everything").

  This is the SYMBOLIC discharge verifier (not the 2^n / BDD decider). It maintains a two-ledger
  state — unconditional facts plus context-conditioned facts — applies comparators as branch pairs,
  and discharges facts by Rule III:  (Oc → X) ∧ (tc → X) ∧ (Oc ∨ tc)  ⊢  X.
  Symbolic deduction over finite data: exactly what Lean runs (and proves about) well.

  BUILD RUNG BY RUNG, each cross-checked against verifier.py:
    R1  Ledger data model + comparator application (this file, so far).
    R2  saturate (per-context transitive closure).
    R3  Rule III discharge.
    R4  SIMPLIFY (covering-family discharge).
    R5  verify driver — Lean output must MATCH verifier.py on n=4 optimal.

  Fact model (matching verifier.py): facts : context → set of ordered pairs, where a context is a
  set of branch atoms (empty context = unconditional). We use List for #eval-friendliness and to
  keep kernel reduction possible where feasible.
-/
import Tournament
namespace Verifier
open Tournament

/-- A branch atom names one side of a comparator's outcome, e.g. Oc ("c's low wins") or tc. -/
structure Atom where
  op : Nat        -- which comparator (column index)
  side : Bool     -- true = O-branch (low), false = t-branch
  deriving Repr, DecidableEq, BEq

/-- A context is a set of branch atoms (represented as a sorted dedup list). Empty = unconditional. -/
abbrev Context := List Atom

/-- An ordered-pair fact: wire `lo` ≤ wire `hi`. -/
abbrev Fact := Nat × Nat

/-- The ledger: a list of (context, facts-in-that-context). The empty context holds unconditional
    facts. -/
structure Ledger where
  entries : List (Context × List Fact)
  deriving Repr

/-- Empty ledger: one entry, the unconditional context, with no facts. -/
def Ledger.empty : Ledger := ⟨[([], [])]⟩

/-- The unconditional facts (empty-context store). -/
def Ledger.unconditional (l : Ledger) : List Fact :=
  (l.entries.find? (fun (c, _) => c.isEmpty)).map (·.2) |>.getD []

/-- Add a fact to a context (create the context if absent). -/
def Ledger.add (l : Ledger) (ctx : Context) (f : Fact) : Ledger :=
  match l.entries.find? (fun (c, _) => c == ctx) with
  | some _ => ⟨l.entries.map (fun (c, fs) => if c == ctx then (c, (f :: fs).eraseDups) else (c, fs))⟩
  | none   => ⟨l.entries ++ [(ctx, [f])]⟩

/-- Apply a comparator (column `op`, wires a<b): it establishes wire a ≤ wire b in BOTH branches
    (O-branch and t-branch), which is what makes the comparator's ordering unconditional at its own
    site. (Discharge to unconditional happens later via Rule III.) -/
def Ledger.applyComparator (l : Ledger) (op a b : Nat) : Ledger :=
  let lo := Nat.min a b
  let hi := Nat.max a b
  let l1 := l.add [⟨op, true⟩]  (lo, hi)   -- O-branch: lo ≤ hi
  let l2 := l1.add [⟨op, false⟩] (lo, hi)  -- t-branch: lo ≤ hi
  l2

-- R1 smoke test: fresh ledger, apply one comparator, inspect.
#eval (Ledger.empty.applyComparator 0 0 1).unconditional   -- [] (not yet discharged to unconditional)
#eval (Ledger.empty.applyComparator 0 0 1).entries.length  -- 3 (empty + O-branch + t-branch)

end Verifier
