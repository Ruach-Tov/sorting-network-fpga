HEATH'S STRUCTURE for Network 01 (n=16), the class-splitting generator (2026-08-03, before sleep):

After the canonical opening (L1=S1, L2=S1.S1), at L3 we have SYMMETRIC CLASSES organized by
t0-tournament parity (min/max = winner/loser of each comparison):

L3 (s1 on each class):
  t0-min-min = {0,4,8,12}  s1 -> (0,4)(8,12)
  t0-max-max = {3,7,11,15} s1 -> (3,7)(11,15)
  t0-min-max = {1,5,9,13}  s1 -> (1,5)(9,13)
  t0-max-min = {2,6,10,14} s1 -> (2,6)(10,14)

L4 (further split by t0 parity, s1 then s2):
  t0-min-min-min = {0,8}  s1 -> (0,8)
  t0-max-max-max = {7,15} s1 -> (7,15)
  t0-min-min-max = {4,12} s1 -> (4,12)
  t0-max-max-min = {3,11} s1 -> (3,11)
  # t0 winning parity still organizes the FIRST round of t1:
  t0-min-max-min = {1,9}  s1 -> (1,9)
  t0-min-max-max = {5,13} s1 -> (5,13)
  t0-max-min-min = {2,10} s1 -> (2,10)
  t0-max-min-max = {6,14} s1 -> (6,14)
  t1-min = {1,2,9,10}  s2 -> (1,9)(2,10)   -> t1-min-min = t0-*-*-min-min = {1,2} after
  t1-max = {5,6,13,14} s2 -> (5,13)(6,14)

next layer: t0 FINISHED, final sets:
  t0-min-min-min-min = {0}
  t0-max-max-max-max = {15}

KEY IDEAS:
- classes are named by their tournament path (min=winner/max=loser at each level).
- s1 = stride-1 (pair within class), s2 = stride-2.
- t0 winners/losers recursively split; t1 forms once t0 parity organizes it.
- a wire SETTLES (drops out) when its class is a singleton ({0}, {15} finish t0).
- this IS catalogue Network 01 (a 60/10 opening F/F -- wait, Heath earlier said A1 is F/F;
  BUT this walk is the CANONICAL S1 opening. So "Network 01" here = the canonical-opening 60/10.)

=== OVERNIGHT FINDING #1 (Iyun, to study) ===
Heath's class-SETS are RIGHT, but the intra-class PAIRING differs from Network 01:

  class {0,4,8,12}:  Heath s1 -> (0,4)(8,12)   Net01 -> (0,12)(4,8)   [same set, diff pairing]
  class {3,7,11,15}: Heath s1 -> (3,7)(11,15)  Net01 -> (3,15)(7,11)  [same set, diff pairing]
  class {1,5,9,13}:  Heath s1 -> (1,5)(9,13)   Net01 -> (1,5)(9,13)   [MATCH]
  class {2,6,10,14}: Heath s1 -> (2,6)(10,14)  Net01 -> (2,6)(10,14)  [MATCH]

So TWO classes match (the min-max and max-min), TWO differ (min-min and max-max).
The two that differ are the "pure" parity classes (all-winners {0,4,8,12}, all-losers {3,7,11,15}).
Net01 pairs them by (0,12)(4,8) = a FOLD-like or s-different pairing, NOT s1=(0,4)(8,12).

HYPOTHESIS TO TEST: the pure-parity classes (min-min, max-max) may take a different letter than s1
-- perhaps because their internal order is already more constrained (all won / all lost t0), so the
right move to make progress is a fold or a wider stride, not adjacent-stride s1. The mixed classes
(min-max, max-min) take s1 as Heath said. Worth checking: does (0,12)(4,8) correspond to a fold B or
a stride s2 on the ordered class {0,4,8,12}?
  ordered {0,4,8,12}: s1=(0,4)(8,12) [pos 0-1, 2-3]; s2=(0,8)(4,12) [pos 0-2,1-3]; B/fold=(0,12)(4,8) [pos 0-3,1-2]
  -> Net01's (0,12)(4,8) = FOLD (B) on the class! Not s1.
So: min-min and max-max classes take B (fold); min-max and max-min take s1. That's a PARITY-DEPENDENT
letter choice -- which connects to Mavdil's parity-hypothesis findings (studying separately).
