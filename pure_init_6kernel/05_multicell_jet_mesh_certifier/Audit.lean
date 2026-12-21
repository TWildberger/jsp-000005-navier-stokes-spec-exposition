import Lean
import Solution

open Lean

def expectedTheorems : List Name :=
  [ `MultiCellJetMeshCertifier.cell_l2_sum_nonneg
  , `MultiCellJetMeshCertifier.cell_l2_sum_append_additive
  , `MultiCellJetMeshCertifier.cell_l2_sum_monotone_pointwise
  , `MultiCellJetMeshCertifier.submesh_refinement_galerkin_monotone
  , `MultiCellJetMeshCertifier.all_cells_enclosed_head_and_tail
  , `MultiCellJetMeshCertifier.multicell_global_sup_bound_sound
  , `MultiCellJetMeshCertifier.concrete_6cell_z0_65_dyadic128_table_certified
  , `MultiCellJetMeshCertifier.sup_bound_factor_upper_31_over_100_certified
  , `MultiCellJetMeshCertifier.nested_sqrt_coerciveL2_root_cleared_sound
  , `MultiCellJetMeshCertifier.page70_coerciveL2_nested_sqrt_certified
  , `MultiCellJetMeshCertifier.adjoint_inclusion_root_cleared_sound
  , `MultiCellJetMeshCertifier.stiff_inclusion_root_cleared_sound
  , `MultiCellJetMeshCertifier.small_third_with_upper_factor_certified
  , `MultiCellJetMeshCertifier.full_certificate_clauses_and_mesh_master_bridge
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
    match ci with
    | ConstantInfo.thmInfo _ => pure ()
    | _ => throwError s!"Declaration {thm} is not a theorem!"
  IO.println s!"[AUDIT PASS] All {expectedTheorems.length} MultiCellJetMeshCertifier theorems verified over pure Init Lean 4.36.0 foundations."
