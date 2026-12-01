import RequestProject.Main22K
import ForestCost
import LegalExposure
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Forcing.P22K.main_22K, ``Forcing.P22K.score_ge_27_16,
      ``Forcing.P22K.no_score_67_40, ``Forcing.P22K.contract_complete,
      ``Arith.forest_staged_forcing_cost, ``Arith.tree_cut_forcing_cost,
      ``Arith.forest_cost_tight_example, ``Arith.disclosure_alternative_needed,
      ``Arith.subset_exposure_rank_two_of_proper] do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "{name} depends on unexpected axioms: {unexpected}"
