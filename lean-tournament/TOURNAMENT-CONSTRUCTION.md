# Heath's Tournament Construction for Optimal Sorting Networks

*Recorded by Iyun, 2026-08-03, from Heath's live walkthrough + the working derivation in
conversation 134 (Heath + Mavdil, 2026-07-27 … 2026-08-03).*

This documents the construction that generates size-optimal (60/10) n=16 sorting networks by a
**recursive tournament** — the method Heath got working, reproduced layer-by-layer against the
catalogue. Written for the all-Lean generator (`WordReplay.lean`). Skeptical objections raised
mid-derivation (and later superseded) are deliberately omitted; this is the working construction.

## Provenance / traceability

Conversation **134** (`claude_conversations` DB), 11,463 messages, 2026-07-27 → 2026-08-03.
Key messages (by `message_uuid`):

| uuid | date | what |
|---|---|---|
| `9b6da61a-ec0e-4151-b582-c632d2c367a5` | 07-30 01:43 | "Your scheme matches through L3, diverges at L4" — the class structure |
| `c4b3642b-c8f2-42d3-b1b5-cb6708b8f3eb` | 07-30 01:43 | structural bookkeeping verdict |
| `f681696f-6a8e-4cff-87c2-1fbdba14e2ab` | 07-30 01:57 | Heath's n=16 layer-by-layer scheme (stride-1 opening …) |
| `35112618-3257-493f-9376-df4baa593334` | 07-31 01:58 | **"L5 matches the 60/10 exactly"** — the working moment |
| `0e124d2a-3a2b-4cc7-9b4b-a5b74bb1deec` | 08-02 10:05 | the ordering-rule correction |
| `ca128397-0d5d-4b01-9098-85a56a9c8c0a` | 08-02 11:36 | **the enrollment insight** — (1,4) pairs across tournaments |

Full derivation extractable via mavchin's `network-01` topic:
```
psql -d claude_conversations -t -c "SELECT ts.summary FROM topic_summary ts
  JOIN topic_summarization tsz ON ts.summarization_id=tsz.id JOIN topic t ON tsz.topic_id=t.id
  WHERE t.topic='network-01' AND tsz.superseded_at IS NULL"
```

## 1. Classes = tournament path (structural, no reachable order)

A comparator `(a,b)` sends the **min-wire down a "won" path** and the **max-wire down a "lost"
path**. A wire's *path* is its win/lose history. A **class** = wires with the same path.

This is cheap, deterministic, pure — **no BDD, no 0-1/reachable order.** Verified: my earlier attempt
to derive classes from the *provable/reachable* order gave giant wrong antichains; the *structural*
tournament path gives the right classes.

## 2. The two canonical openings

Both reach 19/6 (n=8) / 60/10 (n=16):

| opening | word | n=16 classes after L1-L2 |
|---|---|---|
| **Canonical** | `S1 / S1.S1` | `{0,4,8,12} {1,5,9,13} {2,6,10,14} {3,7,11,15}` |
| **Braid** | `B / B.B` | `{0,1,2,3} {4,5,6,7} {8,9,10,11} {12,13,14,15}` |

(Verified in Lean: `WordReplay.classesOf` produces exactly these.)

## 3. Tournament sets and shedding

After the opening, the wires organise into tournament-0 sets:

```
min-set: {0,4,8,12}   — candidates for the global MINIMUM (all wins so far)
max-set: {3,7,11,15}  — candidates for the global MAXIMUM (all losses so far)
mixed:   {1,2,5,6,9,10,13,14}  — won some, lost some; t0 is DONE for them → they enter t1
```

**As each layer plays, the extreme sets SHED.** A wire in the min-set that then loses a comparison
is no longer a min-candidate — it is *shed* into the mixed pool. So the sets shrink:
```
min-set → {0,8}, min-set-shed {4,12}      max-set → {7,15}, max-set-shed {…}
```
Recursively, only wire **0** stays pure-min to the end (the global minimum) and wire **15** pure-max
(the global maximum). Everyone else sheds into a later tournament.

## 4. The within-class letter — "S1-continuation"

**An S1 opening continues generating S1.** Every class takes stride S1 each layer. This is the
canonical construction and it reproduces **PDF Network 01** (`L₃ = s₁.s₂.s₁`) through L4 exactly,
including the `(3,11)(4,12)` shed pairing at L4.

(A sibling construction takes **fold** on the pure-parity classes — that yields PDF Network 14
`L₃ = fold.s₂.fold`. Both are valid; S1-continuation is the canonical/default.)

**Verified in Lean:** `parityRun 16 [canonL1, canonL2] 4` = PDF Network 01's L1-L4, comparator for
comparator.

## 5. The L5+ enrollment rule (the merge)

After the within-class phase, wires that have **spent their full t0 depth-allocation** (finished t0)
must be **enrolled into t=1**. This is the crux, and it is *not* same-rank pairing:

> "Your `(1,4)` pairs depths 2 and 3 **across different tournaments** — wire 1 is in t=1 at depth 2,
> wire 4 is still in t=0 at depth 3." — `ca128397`, 08-02

**L5 pairs a t1 wire with a just-finished-t0 shed wire**, enrolling the shed wire into t1. The
rejected rule "equal-depth within reach" would pick `(1,2)` (both t1) — that is *wrong*; the correct
move is the cross-tournament enrollment `(1,4)`.

The working L5 (verified exact match, `35112618`):
```
L5 = (1,4)(2,8)(3,12)(5,10)(6,9)(7,13)(11,14)     — 7 comparators, not the naive 4
     (1,4) enrolls wire 4; (2,8) enrolls wire 8 (the min-side sheddings)
     some within-pairs (e.g. (1,2)) are DEFERRED to L6
```

## 6. Class sorts and the strict filter

- A **6-class sorts fold-then-s2**: the fold splits `{3,5,6,9,10,12}` into low/high triples, then
  stride-2 within each triple.
- **Heath's rule is a STRICT FILTER**: of the several optimal completions, it selects exactly the
  **canonical** one — "the one that engages both extremes and sheds a middle in both classes." So the
  construction picks *a specific* network, not merely *an* optimal one. (Stronger than universality.)

## 7. PDF vs JSON numbering (a gotcha)

The catalogue **PDF** numbers networks by **L3 letter-pattern** ("Network 01, L₃=(s₁,s₂,s₁)"); the
**JSON** (`n16_60_NN`) numbers by **discovery order**. They do NOT correspond. PDF "Network 01"
(page 3) = JSON `n16_60_07` family. All 28 distinct catalogue networks appear in both artefacts;
there is **no coverage gap** (0 verified JSON networks missing from the PDF).

## 8. Status of the Lean generator (`WordReplay.lean`)

- **Built + verified:** structural classes; both openings; S1-continuation reproducing PDF Network 01
  **L1-L4 exactly**.
- **Next:** the L5+ enrollment phase (depth-tracking; pair just-finished-t0 wires with t1 wires).
  Depth is structural (path length), so it ports cleanly — no reachable order, no FFI.
- **Verification:** each generated network is discharge-proved to sort (`DischargeState.lean`,
  settledPairs = C(n,2) = 120), machine-checked in Lean, no 2ⁿ.

## 9. The cross-rank merge = STALL-REPAIR (recovered, conv 134)

The cross-rank merge (L7+) is NOT a search — it is a **stall-repair step** (Heath, conv 134):

> "we can calculate from stall prediction the need for cross-class moves, and only produce them in
>  layers which need them" ... "predict the stall, then generate cross-class moves only for the wires
>  that would idle. That's a repair step, not a combinatorial expansion."

**The rule:**
1. **Predict the stall:** after the within-rank sub-tournaments, compute which wires would IDLE (no
   valid within-class partner) on the next layer. A lone 3-class sorts to where it can't proceed.
2. **Merge only the stalling classes:** at n=16, the **two 3-classes merge into a 6-class** so their
   wires have partners and don't stall. Cross-class moves are generated ONLY for the would-idle wires.
3. **The merge is a BRAID rotation** (`class_merge_pairings`: a_i <-> b_{(i+r) mod k}) -- "THE UNLOCK"
   -- not a simple block-offset. The 61/9's L6 cross part (3,10)(5,9)(6,12) pairs the two classes in a
   rotated interleaving.

Note (61/9 stall): a single stall at L8 (wires 4,11 -- the middles of triples {3,4,5},{11,12,13}) is
FORCED by the L1-L6 prefix -- movable but not removable. The 60/10 avoids it; the 61/9 inherits it.

## 10. Additional conversation message-IDs (the merge/stall derivation)

Extraction lines (in /tmp/network01.txt via mavchin's network-01 topic):
  1830-1834  the stall-prediction / repair-step rule (Heath's key insight)
  1400       class_merge_pairings = BRAID moves, "THE UNLOCK"
  1089,1449  SHED-WIRE MERGE: rank-1 set {1,2,4,8} = sheds + block-middles ("tournaments all the way down")
  1607-1629  the stall is invariant / forced by the prefix (61/9)
  1306       merge generator misses non-rotated interleavings (why braid, not offset)
