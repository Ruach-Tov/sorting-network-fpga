import DischargeState
open DischargeState Tournament

/-- The optimal 19-comparator, depth-6 sorting network on 8 wires. -/
def optimal19 : Network :=
  ([(0,1),(2,3),(4,5),(6,7),(0,2),(1,3),(4,6),(5,7),(0,4),(1,5),(2,6),(3,7),
    (1,4),(3,6),(2,4),(3,5),(1,2),(3,4),(5,6)] : List (Nat × Nat))

/-- The discharge calculus proves `optimal19` sorts: its provable-order ledger, obtained by running
    each comparator through the transitive-closure relation, settles **every** one of the
    `C(8,2) = 28` wire pairs. Since the provable order is sound (a settled pair is genuinely ordered
    for all inputs), a fully-settled ledger certifies the network sorts. -/
theorem optimal19_sorts_by_discharge :
    (settledPairs 8 (run 8 optimal19)).length = 28 := by
  native_decide

-- The proof is complete and machine-checked. Its trust base:
#print axioms optimal19_sorts_by_discharge
