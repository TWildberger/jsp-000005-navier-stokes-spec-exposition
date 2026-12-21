import Lean
import Solution

open Lean

def expectedTheorems : List Name :=
  [ `VarProSchurAndAdjointCoercivityCertifier.four_billion_leaf_4294967296_depth32_cert_tree_certified
  , `VarProSchurAndAdjointCoercivityCertifier.thirty_two_cell_depth5_cert_tree_certified
  , `VarProSchurAndAdjointCoercivityCertifier.schur_complement_2x2_exact_completion_identity
  , `VarProSchurAndAdjointCoercivityCertifier.schur_free_subspace_coercivity_lower_bound
  , `VarProSchurAndAdjointCoercivityCertifier.concrete_varpro_schur_coercive_witness
  , `VarProSchurAndAdjointCoercivityCertifier.varpro_bordered_period_projection_decreases_residual_sq
  , `VarProSchurAndAdjointCoercivityCertifier.frechet_min_singular_floor_implies_coerciveL2_bound
  , `VarProSchurAndAdjointCoercivityCertifier.schauder_contraction_fourth_power_from_singular_floor
  , `VarProSchurAndAdjointCoercivityCertifier.twoscale_16x10_core_zoom_98x_cholesky_compression
  , `VarProSchurAndAdjointCoercivityCertifier.parfit_sherman_morrison_stopping_dominates_waitall_and_blind_timeout
  , `VarProSchurAndAdjointCoercivityCertifier.sherman_morrison_subadditive_half_corr_discount_and_monotonicity
  , `VarProSchurAndAdjointCoercivityCertifier.adjoint_inclusion_root_cleared_budget_certified
  , `VarProSchurAndAdjointCoercivityCertifier.complete_210_theorem_zero_irrational_suite_accounting
  , `VarProSchurAndAdjointCoercivityCertifier.wave9_choice_free_varpro_schur_coercivity_and_swarm_master_bridge
  ]

def permittedAxioms : List Name :=
  [`propext, `Quot.sound]

#eval show MetaM Unit from do
  let env ← getEnv
  for thm in expectedTheorems do
    let some ci := env.find? thm
      | throwError s!"Missing theorem in Solution: {thm}"
    let axs ← collectAxioms thm
    for ax in axs do
      if !permittedAxioms.contains ax then
        throwError s!"Forbidden axiom {ax} in {thm}"
    match ci with
    | ConstantInfo.thmInfo _ => pure ()
    | _ => throwError s!"Declaration {thm} is not a theorem!"
  IO.println s!"[AUDIT PASS] All {expectedTheorems.length} VarProSchurAndAdjointCoercivityCertifier theorems verified over choice-free pure Init Lean 4.36.0 foundations."
