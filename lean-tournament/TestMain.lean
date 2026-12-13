/-
  TestMain — CI driver: runs all WordGenTest checks, prints a report, exits 0 iff all green.
  Run:  lean --run TestMain.lean   (or via lake test once registered)
-/
import WordGenTest
open WordGenTest

def main : IO UInt32 := do
  let checks : List (String × Bool) := [
    ("deciders_agree (0-1 == permutation oracle)", deciders_agree),
    ("heath_example (exact output)", heath_example),
    ("signature_is_network_invariant", signature_is_network_invariant),
    ("diag_flags_redundancy", diag_flags_redundancy),
    ("optimal_has_two_networks", optimal_has_two_networks)
  ]
  let mut allPass := true
  for (name, ok) in checks do
    let tag := if ok then "PASS" else "FAIL"
    IO.println s!"[{tag}] {name}"
    if !ok then allPass := false
  if allPass then
    IO.println s!"\nALL {checks.length} GREEN"
    return 0
  else
    IO.println "\nSOME TESTS FAILED"
    return 1
