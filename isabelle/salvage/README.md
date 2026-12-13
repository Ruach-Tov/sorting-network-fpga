# Salvage: Isabelle theories found only in /tmp (NEEDS REVIEW)

Caught 2026-08-23 (Heath asked "is there work in /tmp going untracked?"). These theories existed
ONLY in /tmp scratch session directories, dated ~Aug 16, with no repo counterpart. Preserved here
per rule 20 (never delete published artefacts) pending review of whether they are superseded or
contain unique content that fell through a crack.

- Width_Bound_Bridge_timed.thy -- a RICHER, earlier draft of Width_Bound_Bridge (the repo version,
  committed b5a61912d, was deliberately made "self-contained, no bsorted name-clash, builds 1s" to
  fix a build regression). This _timed version (ML Toplevel.timing) has THREE proven lemmas (0 sorry)
  ABSENT from the repo: sorter_wire_is_threshold (every sorter wire is a threshold),
  thr_clamped, every_threshold_on_is_indexed (thr_on n t = thr_on n (min t (Suc n)), the clamping
  identity). REVIEW: are these superseded by Broken_Lattice_Width / W0_Characterization / the
  Chain_And_Thermometer thermometer_entry_is_threshold line, or unique content to re-home? They were
  dropped to fix a build regression a week ago, with no record of the drop being intentional-with-a-plan.
- Verification_Headline.thy -- 117 lines, 8 sorry (WIP/incomplete headline theory). Preserved for
  context; likely superseded by the completed named theories.

DO NOT assume superseded without checking; DO NOT assume unique without checking. Review before
either building on or discarding.
