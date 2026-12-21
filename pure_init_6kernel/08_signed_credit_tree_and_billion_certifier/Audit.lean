import Lean
import Solution

open Lean

def expectedTheorems : List Name :=
  [ `SignedCreditTreeAndBillionCertifier.billion_leaf_1073741824_depth30_cert_tree_certified
  , `SignedCreditTreeAndBillionCertifier.signed_null_pair_exact_cancellation
  , `SignedCreditTreeAndBillionCertifier.signed_null_pair_list_balanced_sum_zero
  , `SignedCreditTreeAndBillionCertifier.unpaired_null_form_breaks_coercivity_witness
  , `SignedCreditTreeAndBillionCertifier.affine_credit_patch_nodup_sum_eq_total
  , `SignedCreditTreeAndBillionCertifier.contraction_duplicated_credit_patch_tax_counterexample
  , `SignedCreditTreeAndBillionCertifier.signed_credit_tree_total_quadratic_conservation
  , `SignedCreditTreeAndBillionCertifier.critical_leray_inv_r_dilation_annihilation
  , `SignedCreditTreeAndBillionCertifier.critical_leray_far_field_residual_l2_integrable_exponent
  , `SignedCreditTreeAndBillionCertifier.mode_stratified_anisotropic_dof_50x_cholesky_compression
  , `SignedCreditTreeAndBillionCertifier.exterior_stretch_sqrt_7_over_2_le_19_over_10_certified
  , `SignedCreditTreeAndBillionCertifier.cell_hypothesis_dyadic_rowWeightMax_exact
  , `SignedCreditTreeAndBillionCertifier.pressure_blind_hodge_orthogonality_dot_zero
  , `SignedCreditTreeAndBillionCertifier.sherman_morrison_unit_clone_zero_vs_orthogonal_gain
  , `SignedCreditTreeAndBillionCertifier.supercritical_reynolds_e300_exceeds_ecrit_236
  , `SignedCreditTreeAndBillionCertifier.wave8_choice_free_billion_tree_signed_credit_and_leray_master_bridge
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
  IO.println s!"[AUDIT PASS] All {expectedTheorems.length} SignedCreditTreeAndBillionCertifier theorems verified over choice-free pure Init Lean 4.36.0 foundations."
