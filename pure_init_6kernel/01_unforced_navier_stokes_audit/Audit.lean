import Lean
import Solution

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let targets : List Name := [
    `UnforcedNavierStokes.euler_packet_dissipation_dominates_shear_exponent,
    `UnforcedNavierStokes.unforced_packet_recurrence_viscous_arrest,
    `UnforcedNavierStokes.forced_zero_initial_rescue_from_rest,
    `UnforcedNavierStokes.dimension_aware_energy_viscous_concentration_window,
    `UnforcedNavierStokes.curl_eigenfield_lamb_self_cross_zero,
    `UnforcedNavierStokes.mixed_chirality_lamb_factorization,
    `UnforcedNavierStokes.uniform_chirality_superposition_lamb_zero,
    `UnforcedNavierStokes.beltrami_3d_orthogonal_shell_R3_certified,
    `UnforcedNavierStokes.tao_cascade_gate_conserves_energy_yet_pumps_supercritical_enstrophy,
    `UnforcedNavierStokes.zero_net_helicity_allows_arbitrarily_large_enstrophy,
    `UnforcedNavierStokes.dss_galerkin_l2_grows_while_critical_h12_contracts_witness,
    `UnforcedNavierStokes.strict_lyapunov_decay_forbids_dss_periodic_orbit,
    `UnforcedNavierStokes.weak_l3_dyadic_tail_diverges_in_l3_while_bounded_in_l6,
    `UnforcedNavierStokes.conditional_certificate_theorem_leaves_unforced_undecided,
    `UnforcedNavierStokes.nov20_azimuthal_weight_patch_algebra_and_reciprocal_relaxation,
    `UnforcedNavierStokes.kappa19_radial_phase_cancellation_and_38_step_closure
  ]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for t in targets do
    unless env.contains t do
      throwError s!"Missing target theorem: {t}"
    let axs ← collectAxioms t
    for ax in axs do
      unless allowed.contains ax do
        throwError s!"Disallowed axiom {ax} in {t} (found: {axs})"
  IO.println s!"[AUDIT PASS] All {targets.length} UnforcedNavierStokes theorems verified over pure Init Lean 4.36.0 foundations (0 sorry, 0 native_decide, 0 custom axioms)."
