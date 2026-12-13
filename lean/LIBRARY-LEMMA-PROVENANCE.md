# Library-lemma provenance ledger (Lean 4 port)

**Purpose (Heath's reconnection discipline, 2026-07-28):** when we prove a fact by
hand in *core* Lean because we don't know (or don't have) its library name, we record
the **expected name we guessed**, the **hand-proof used**, and the **likely true
library name**. Then, when Mathlib is on-path or the true name is discovered,
reconnecting is a lookup — not a re-derivation. The guessed name is *data*: it's how
we'll search, and often it's close to the real one.

Format: | fact | expected name (guessed) | exists in core? | hand-proof used | likely true name (Mathlib) | status |

## Ledger

| fact | expected (guessed) | in core Lean? | hand-proof | likely Mathlib name | status |
|---|---|---|---|---|---|
| `min a b ≤ max a b` | `Nat.min_le_max` | NO (verified) | `Nat.le_trans (Nat.min_le_right _ _) (Nat.le_max_right _ _)` | `min_le_max` (LinearOrder) | hand-proved; reconnect when Mathlib on-path |

## Component lemmas that DO exist in core Lean (confirmed present)

These we found and used directly — recorded so we don't re-guess them:

| fact | core Lean name (confirmed) |
|---|---|
| `min a b ≤ b` | `Nat.min_le_right` |
| `b ≤ max a b` | `Nat.le_max_right` |
| `min a b = a` when `a ≤ b` | `Nat.min_eq_left` |
| `max a b = b` when `a ≤ b` | `Nat.max_eq_right` |
| `a < b → a ≠ b` | `Nat.ne_of_lt` |
| `a ≤ c → c ≤ b → a ≤ b` | `Nat.le_trans` |

## The reconnection method

1. When a guessed name fails, `#check @Guessed.Name` gives a precise "unknown constant"
   — record the guess (it's the search key).
2. Prove by hand from confirmed core lemmas (decomposition, as above).
3. Note the *likely* Mathlib name from the mathematical shape (here: `min_le_max` is the
   standard lattice lemma name).
4. When Mathlib lands: `exact?` or `#check @min_le_max` confirms the true name; swap the
   hand-proof for `exact <true_name>` and mark status "reconnected".

The guessed names are deliberately *kept*, not deleted — they are the bridge. A guess
like `Nat.min_le_max` that turns out to be `min_le_max` (namespace off, stem right) tells
us our naming intuition is calibrated, which speeds future searches.
