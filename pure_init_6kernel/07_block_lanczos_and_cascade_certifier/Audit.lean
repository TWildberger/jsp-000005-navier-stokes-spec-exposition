import Lean
import Solution

open Lean

def expectedTheorems : List Name :=
  [ `BlockLanczosAndCascadeCertifier.million_leaf_1048576_depth20_cert_tree_certified
  , `BlockLanczosAndCascadeCertifier.certTree_16777216_depth24_cert_tree_certified
  , `BlockLanczosAndCascadeCertifier.block_lanczos_pin_lifting_coercivity_sound
  , `BlockLanczosAndCascadeCertifier.block_lanczos_defect_shift_lower_bound
  , `BlockLanczosAndCascadeCertifier.concrete_4mode_block_lanczos_coercive_witness
  , `BlockLanczosAndCascadeCertifier.solenoidal_cascade_4harmonic_sumset_le_8
  , `BlockLanczosAndCascadeCertifier.nyquist_n11_dealiases_up_to_lh5_while_n8_aliases
  , `BlockLanczosAndCascadeCertifier.small_data_viscous_dominance_residual_floor
  , `BlockLanczosAndCascadeCertifier.high_reynolds_stretching_balance_necessary_condition
  , `BlockLanczosAndCascadeCertifier.frozen_form_sum_root_cleared_certified
  , `BlockLanczosAndCascadeCertifier.adjointQuadCoeff_cubic_39_50_upper_149_over_100_certified
  , `BlockLanczosAndCascadeCertifier.adjointQuadCoeff_noncubic_39_50_upper_7_over_20_certified
  , `BlockLanczosAndCascadeCertifier.complete_17field_cell_system_zero_irrational_schema_certified
  , `BlockLanczosAndCascadeCertifier.wave7_choice_free_million_tree_lanczos_and_reynolds_master_bridge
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
  IO.println s!"[AUDIT PASS] All {expectedTheorems.length} BlockLanczosAndCascadeCertifier theorems verified over choice-free pure Init Lean 4.36.0 foundations."
