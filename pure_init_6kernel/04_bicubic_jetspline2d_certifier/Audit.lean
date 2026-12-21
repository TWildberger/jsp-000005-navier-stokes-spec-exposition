import Lean
import Solution

open Lean

def expectedTheorems : List Name :=
  [ `BicubicJetSpline2DCertifier.bernstein3_1d_nonneg_and_sum
  , `BicubicJetSpline2DCertifier.hermite1d_linear_combination
  , `BicubicJetSpline2DCertifier.hermite1d_to_bernstein3_exact
  , `BicubicJetSpline2DCertifier.bicubic_hermite2d_to_bernstein3x3_identity
  , `BicubicJetSpline2DCertifier.bernstein3x3_2d_partition_of_unity_and_nonneg
  , `BicubicJetSpline2DCertifier.jetspline2d_cell_enclosure_sound
  , `BicubicJetSpline2DCertifier.jetspline2d_dyadic128_outward_div9_sound
  , `BicubicJetSpline2DCertifier.jetspline2d_c1_interface_continuity
  , `BicubicJetSpline2DCertifier.concrete_z0_65_shear_cell_128bit_certified
  , `BicubicJetSpline2DCertifier.block_lanczos_residual_shift_coercivity
  , `BicubicJetSpline2DCertifier.coercive_l2_and_pin_root_cleared_sound
  , `BicubicJetSpline2DCertifier.transfer_loss_and_size_clause_page70_certified
  , `BicubicJetSpline2DCertifier.dyadic_bundle_implies_abstract_cell_system
  , `BicubicJetSpline2DCertifier.end_to_end_in_lean_dyadic_unforced_ns_bridge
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
  IO.println s!"[AUDIT PASS] All {expectedTheorems.length} BicubicJetSpline2DCertifier theorems verified over pure Init Lean 4.36.0 foundations."
