import Lean
import Solution

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let targets : List Name := [
    `DyadicCellSystemCertifier.dyadic_add_sound,
    `DyadicCellSystemCertifier.dyadic_sub_sound,
    `DyadicCellSystemCertifier.outward_floor_ceil_div_sound,
    `DyadicCellSystemCertifier.dyadic_mul_nonneg_outward_sound,
    `DyadicCellSystemCertifier.dyadic_sq_sign_crossing_sound,
    `DyadicCellSystemCertifier.dyadic_strict_lt_certifier_sound,
    `DyadicCellSystemCertifier.cell_layer_small_first_128bit_certified,
    `DyadicCellSystemCertifier.cell_layer_wstar_twist2_and_coercive_constants_128bit,
    `DyadicCellSystemCertifier.cell_layer_small_second_128bit_certified,
    `DyadicCellSystemCertifier.rank1_outer_quadform_nonneg,
    `DyadicCellSystemCertifier.quadtree_node_psd_domination_sound,
    `DyadicCellSystemCertifier.meridian_5node_quadtree_and_root_pd_certified,
    `DyadicCellSystemCertifier.axisymmetric_stream_swirl_B8_divergence_zero,
    `DyadicCellSystemCertifier.spiral_arm_harmonic_B7_cleared_divergence_zero
  ]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for t in targets do
    unless env.contains t do
      throwError s!"Missing target theorem: {t}"
    let axs ← collectAxioms t
    for ax in axs do
      unless allowed.contains ax do
        throwError s!"Disallowed axiom {ax} in {t} (found: {axs})"
  IO.println s!"[AUDIT PASS] All {targets.length} DyadicCellSystemCertifier theorems verified over pure Init Lean 4.36.0 foundations (0 sorry, 0 native_decide, 0 custom axioms)."
