import Lean
import Solution

open Lean

def expectedTheorems : List Name :=
  [ `CellSystemBridgeCertifier.iabs_sq_eq_sq_and_nonneg
  , `CellSystemBridgeCertifier.weighted_am_gm_cross_bound
  , `CellSystemBridgeCertifier.sym4_gershgorin_l1_offdiag_lower_bound
  , `CellSystemBridgeCertifier.lemma_B7_node_domination_B42
  , `CellSystemBridgeCertifier.elim_tree_telescoping_lemma_B7
  , `CellSystemBridgeCertifier.concrete_3node_4var_pivot_tree_certified
  , `CellSystemBridgeCertifier.prop_B8_strict_positivity_on_Y_perp
  , `CellSystemBridgeCertifier.prop_B8_free_unknown_complement_disjoint
  , `CellSystemBridgeCertifier.sq_lt_imp_pos_lt_root_cleared
  , `CellSystemBridgeCertifier.page70_contraction_2_cL_cw_M_lt_1_certified
  , `CellSystemBridgeCertifier.page70_certificate_clauses_ball_and_newton_certified
  , `CellSystemBridgeCertifier.schauder_ball_invariance_from_certificate_clauses
  , `CellSystemBridgeCertifier.cubic_hermite_to_bernstein3_identity
  , `CellSystemBridgeCertifier.bernstein3_partition_of_unity_and_nonneg
  , `CellSystemBridgeCertifier.jetspline_hermite_interval_enclosure_sound
  , `CellSystemBridgeCertifier.lemma_B6_exterior_cone_hardy_coercivity_B30
  ]

def permittedAxioms : List Name :=
  [`propext, `Quot.sound, `Classical.choice]

#eval show MetaM Unit from do
  let env ← getEnv
  for thm in expectedTheorems do
    let some ci := env.find? thm
      | throwError s!"Missing theorem in Solution: {thm}"
    let axs ← collectAxioms thm
    for ax in axs do
      if !permittedAxioms.contains ax then
        throwError s!"Forbidden axiom {ax} in {thm}"
    let chalName := thm
    match ci with
    | ConstantInfo.thmInfo _ => pure ()
    | _ => throwError s!"Declaration {chalName} is not a theorem!"
  IO.println s!"[AUDIT PASS] All {expectedTheorems.length} CellSystemBridgeCertifier theorems verified over pure Init Lean 4.36.0 foundations."
