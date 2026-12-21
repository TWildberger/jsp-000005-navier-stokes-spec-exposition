import Lean
import Solution

open Lean

def expectedTheorems : List Name :=
  [ `BalancedCertTreeCertifier.certTree_sumL2_nonneg
  , `BalancedCertTreeCertifier.certTree_sumL2_branch_additive
  , `BalancedCertTreeCertifier.certTree_leaves_le_two_pow_depth
  , `BalancedCertTreeCertifier.iabs_le_of_interval_constructive
  , `BalancedCertTreeCertifier.certTree_allInSupBox_sound
  , `BalancedCertTreeCertifier.concrete_12cell_balanced_dyadic128_tree_certified
  , `BalancedCertTreeCertifier.perfect_16384leaf_depth14_cert_tree_certified
  , `BalancedCertTreeCertifier.elimTree_sum_eq_label_list_sum
  , `BalancedCertTreeCertifier.elimTree_contraction_double_count_counterexample
  , `BalancedCertTreeCertifier.affine_nodup_weighted_sum_le_range
  , `BalancedCertTreeCertifier.affine_elimTree_domination_le_global_operator
  , `BalancedCertTreeCertifier.concrete_affine_5node_elimTree_certified
  , `BalancedCertTreeCertifier.bilinear_lamb_harmonic_sumset_complete
  , `BalancedCertTreeCertifier.nyquist_n9_dealiases_quadratic_lh4_while_n4_aliases
  , `BalancedCertTreeCertifier.cubic_gapGradCoeff_39_50_upper_131_over_100_certified
  , `BalancedCertTreeCertifier.wave6_choice_free_cert_tree_affine_and_hodge_master_bridge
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
  IO.println s!"[AUDIT PASS] All {expectedTheorems.length} BalancedCertTreeCertifier theorems verified over choice-free pure Init Lean 4.36.0 foundations."
