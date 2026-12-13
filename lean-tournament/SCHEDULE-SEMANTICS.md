# Tournament-schedule notation — semantics (Heath, clarified 2026-08-02)

## THE TOKEN IS FORWARD-LOOKING
"<tier>.<side>": .min means "after the NEXT sortop on this wire, it WILL hold a min-result"
(.max resp.). It is INTENT/DESTINATION, not a record of the past. This is the key: a forward-looking
token can DRIVE placement, because it says what each wire needs next.

## WHY IT DRIVES PLACEMENT
Each wire's token sequence = its remaining path to its destination rank, in min/max bits (MSB-first
in tournament order). Wire destined for rank r has side-sequence = binary(r) as min/max
(0->min, 1->max). At tier t, its .side = the bit being decided next.
  rank 0: min-min-min   rank 7: max-max-max   (n=8, depth 3)
Two wires CONTEST at tier t when they share the sub-tournament so far but must decide the next bit
oppositely -- one takes min, one takes max. The comparator RESOLVES the shared bit. Placement rule:
pair wires with complementary next-roles in the same sub-tournament.

## NO windowOf NEEDED (Heath caught the over-engineering)
The schedule is a PURE ACCUMULATOR: each wire carries its (tier, remaining-path). A comparator (a,b),
a<b, sends min->a, max->b -- directly advancing each wire's tier and consuming one bit of its path.
O(comparators), NOT O(2^n). The reachable-set computation (windowOf) is unnecessary; the comparator
itself declares min/max by index, and the tier is the running split-count. Scales to any n.

## MARKS
  ->  advance (contested, consumed a bit of the path)
  ~   BYPASS: live but idle this layer (path not yet complete, but no contest this layer) -- costs depth
  =   settled: path complete (reached destination rank)

## REBUILD PLAN
Replace windowOf/tokenOf with a pure accumulator: track per-wire (tier, side-path); update from
comparators only. This makes n=16 stream instantly AND is the generative core -- the same accumulator
that RECORDS the schedule can CHOOSE the next layer (pair complementary next-roles). Record and
generate become one state. Ties directly to the discharge-calculus project: the forward path IS the
discharge obligation remaining on each wire.
