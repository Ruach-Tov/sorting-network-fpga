# ROBDD for the Lean tournament generator — nix-mathlib + eshelyaron/lean4-bdd

## RESOLVED (Heath's nix-shell steer, 2026-07-30): use eshelyaron/lean4-bdd via nix mathlib.

The generator's STEP 6 (ROBDD reachable-set state) uses the VERIFIED, EXECUTABLE BDD library
`eshelyaron/lean4-bdd` — with Mathlib supplied from the nix store (NO from-source build).

### The recipe (works, confirmed)
1. Mathlib from nix (matches our Lean 4.30.0 exactly, fetched from cache.nixos.org, no build):
     nix build nixpkgs#leanPackages.mathlib   # -> /nix/store/...-lean4-mathlib-4.30.0
2. In the BDD lib's lakefile.toml, replace the git mathlib require with a PATH dep to the store:
     [[require]]
     name = "mathlib"
     path = "/nix/store/<hash>-lean4-mathlib-4.30.0"
   Delete lake-manifest.json, then `lake build Bdd`. Lake builds Bdd + Batteries/Aesop/Qq
   against the nix mathlib oleans — NO mathlib clone/build. (mathlib's own Cache exe fails
   harmlessly; the Bdd LIBRARY builds: 958/959, Bdd.olean complete.)

### The API we use (all confirmed present)
- `BDD.var : ℕ → BDD`           -- a single-variable BDD (a wire)
- `BDD.and : BDD → BDD → BDD`   -- min (for 0-1 comparator)
- `BDD.or  : BDD → BDD → BDD`   -- max
- `restrict : Bool → ℕ → BDD → BDD`  -- Shannon cofactor
- `BDD.relabel` / `BDD.Choice`  -- wire remap / find solutions
- `BDD.SemanticEquiv` decidable via `BDD.Similar` (SemanticEquiv_iff_Similar +
  instDecidableSimilar) -- the EXECUTABLE idempotence check (shed test): applying a comparator
  leaves the set unchanged iff the new BDD is Similar to the old.
- VERIFIED: denotation-correctness lemmas (BDD.and_denotation etc.) -- so the reachable-set
  semantics are machine-checked. The shed=settled bridge to settled_conserved rests on a BDD
  whose Boolean-function meaning is a theorem.

### Why this over the alternatives
- sjqtentacles/lean-bdd: mathlib-FREE but verification-focused, NO executable binary apply
  (and/or) -- unusable for a running search. eshelyaron has the executable construction API.
- Porting our own: unnecessary now that nix supplies mathlib and the verified lib builds.

### NEXT: represent the reachable set as a BDD over the n wires, port applyComp (and/or/restrict),
### and replace stepReach's explicit List with BDD ops. Then the search scales, AND the
### idempotence check (Similar) is the executable shed=settled test bridging to the Bishop Theorem.
