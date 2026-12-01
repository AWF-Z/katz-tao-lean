import DoublePath
import Lean.Elab.Command
import Lean.Util.CollectAxioms

-- Check the transitive dependencies of the exported results, including the
-- proof of the search's positive and negative answers.
open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for result in [``b2_finite_c0, ``b2_finite_c1, ``DoublePath.vanish_of_sample_agreement,
      ``DoublePath.counterexample_sound, ``DoublePath.vanish_of_no_counterexample, ``DoublePath.counterexample_eq_none_iff,
      ``DoublePath.decideAgreement] do
    let axioms ← collectAxioms result
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "{result} depends on unexpected axioms: {unexpected}"
