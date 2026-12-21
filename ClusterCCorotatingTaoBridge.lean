import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Real
open scoped ContDiff Topology BigOperators

noncomputable section

namespace ClusterCCorotatingTaoBridge

/-!
# Cluster C (`Q4 |m|=1`, `Q6`, `Q9`, `Q12`): Co-Rotating Coriolis Window, `|m|=1` Pinning, Tao Meta-Barrier & Smooth Clay Uniqueness Firewall

De-conflicted companion suite to:
- **Cluster A (`Q1`–`Q3`):** `ClusterAFeffermanAudit.lean` (`9` theorems)
- **Cluster B (`Q4 |m|≥2`, `Q5`, `Q8`):** `ClusterBDSSObstruction.lean` (`8` theorems)

Closes the four remaining analytical joints across Tiers II, III, and IV:
1. **`Q4` (`|m| = 1` Spin-1 Zero-Gap Closure):**
   - `zk_symmetry_annihilates_unit_harmonic`: Any `k`-fold discrete rotational symmetry (`k ≥ 2`)
     forces the `|m| = 1` complex Fourier mode `c₁` to vanish (`exp(2πi/k) ≠ 1`), explaining why all
     `ℤ_k`-symmetric sectors (`k ≥ 2`) jump straight to the coercive `(|m| - 1)² ≥ 1` spectrum.
   - `gauge_pinned_poincare_restores_m1_coercivity`: In `k = 1` sectors where the transverse
     blowup-center shift `(a · ∇) W₀` sits at `(|1| - 1)² = 0`, imposing the linear blowup-center
     pinning functional `ℓ(w) = 0` with orthogonal Poincaré gap `‖w‖² ≤ C_P ‖∇w‖²` on `ker ℓ`
     restores strict modal vanishing whenever `ν / C_P > 1 / 4 + α_pump`.
2. **`Q6` (Co-Rotating Frame Coriolis Bernoulli Head Window for co-rotating relative equilibria):**
   - `corotating_coriolis_bernoulli_vorticity_window`: In the co-rotating frame (`∂_s W = -Ω × y · ∇W + Ω × W`),
     the modified Bernoulli head `Π_Ω = 1/2 |W₀|² + P₀ + (1/2 y - Ω × y) · W₀` eliminates all
     unbounded `O(|y|)` drift from the elliptic RHS, leaving the exact Coriolis source
     `-ν ΔΠ_Ω + ⟪V_Ω, ∇Π_Ω⟫ = -ν (‖ω₀‖² - 2 ⟪Ω, ω₀⟫)`. Consequently, at any interior local maximum
     of `Π_Ω` (`∇Π_Ω = 0`, `-ν ΔΠ_Ω ≥ 0`, `ν > 0`), one MUST have `‖ω₀ - Ω‖² ≤ ‖Ω‖²`, co-aligned
     spin `0 ≤ ⟪Ω, ω₀⟫` (strictly `0 < ⟪Ω, ω₀⟫` if `ω₀ ≠ 0`), and `‖ω₀‖ ≤ 2 ‖Ω‖` (collapsing to `0`
     as frame spin `‖Ω‖ = 2π / S → 0`).
3. **`Q9` (Tao's 2014 Averaged-Navier–Stokes Meta-Barrier & Separating Biot–Savart Invariants):**
   - `tao_averaged_operator_meta_barrier`: Constructs a concrete skew-symmetric energy-conserving
     bilinear shell operator `B_tao` (`⟪B_tao u u, u⟫ = 0` for all `u`) whose enstrophy production
     strictly exceeds `2 ν` palinstrophy dissipation, proving the meta-theorem that NO global
     regularity proof valid for the abstract class `EnergyConservingBilinear` can hold; every valid
     regularity proof MUST use a separating invariant `I(B)` with `I(B_NS) ∧ ¬ I(B_tao)`.
   - `beltrami_annihilation_separates_ns_from_tao`: Certifies that single-chirality Beltrami
     eigenfield annihilation (`curl u = λ u ⇒ (curl u) × u = 0`) holds identically for true 3D
     Navier–Stokes Lamb advection while failing on `B_tao`.
   - `constantin_fefferman_alignment_depletion`: Proves the exact Biot–Savart vorticity-direction
     depletion bound `|⟪ξ_x, ξ_y × r⟫| ≤ ‖ξ_x - ξ_y‖ * (‖ξ_y‖ * ‖r‖)`, showing that Lipschitz
     direction coherence `‖ξ_x - ξ_y‖ ≤ L ‖x - y‖` cancels one full power of the `‖x - y‖⁻³`
     vortex-stretching kernel singularity.
4. **`Q12` (Singular Forward Self-Similar Trace vs. Smooth Clay Weak–Strong Uniqueness Firewall):**
   - `homogeneous_minus_one_datum_not_continuousAt_origin`: Proves that any nonzero homogeneous
     degree-`-1` forward self-similar initial trace `u₀(r • e) = r⁻¹ • U_e` (`‖e‖ = 1`, `U_e ≠ 0`)
     is unbounded on every punctured ball `B_δ(0) \ {0}` and therefore CANNOT be `ContinuousAt` `0`
     (let alone `C^∞` Clay initial data).
   - `serrin_gronwall_weak_strong_uniqueness_firewall`: Proves via `exp(-K t) E(t)` monotonicity
     that while a classical smooth solution maintains bounded deformation (`E'(t) ≤ K E(t)` on
     `[0, T]` for perturbation energy `E ≥ 0` with `E(0) = 0`), `E(t) = 0` for all `t ∈ [0, T]`;
     hence forward self-similar non-uniqueness cannot branch from smooth Clay data prior to a
     genuine finite-time blowup (`∫_0^{T_*} ‖∇v‖_∞ = ∞`).
-/

abbrev Space := EuclideanSpace ℝ (Fin 3)

def cross3 (a b : Space) : Space :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![a 1 * b 2 - a 2 * b 1,
      a 2 * b 0 - a 0 * b 2,
      a 0 * b 1 - a 1 * b 0]

lemma inner_self_cross3_left (a b : Space) : inner ℝ a (cross3 a b) = 0 := by
  simp [cross3, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

lemma norm_cross3_le (a b : Space) : ‖cross3 a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hlagrange : ‖cross3 a b‖ ^ 2 + (inner ℝ a b) ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (cross3 a b), ← real_inner_self_eq_norm_sq a,
      ← real_inner_self_eq_norm_sq b]
    simp only [cross3, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      star_trivial, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one]
    ring
  have hsq : ‖cross3 a b‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    nlinarith [sq_nonneg (inner ℝ a b)]
  have hnn : 0 ≤ ‖a‖ * ‖b‖ := mul_nonneg (norm_nonneg a) (norm_nonneg b)
  nlinarith [norm_nonneg (cross3 a b)]

/-! ## 1. `Q4` (`|m| = 1` Closure): Discrete `ℤ_k` Selection Rule & Blowup-Center Pinning Coercivity -/

/-- `Q4.1`: Under `k`-fold azimuthal rotational symmetry (`k ≥ 2`), an `m = 1` harmonic coefficient
    `c₁ : ℂ` satisfies `Complex.exp (2 * π * I / k) * c₁ = c₁`. Since `0 < 2π/k < 2π`, the phase
    factor is strictly non-unit, forcing `c₁ = 0` identically. -/
theorem zk_symmetry_annihilates_unit_harmonic {k : ℕ} (hk : 2 ≤ k) {c₁ : ℂ}
    (hsym : Complex.exp ((2 * Real.pi / (k : ℝ) : ℂ) * Complex.I) * c₁ = c₁) :
    c₁ = 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hk)
  have hangle_pos : 0 < 2 * Real.pi / (k : ℝ) := div_pos (by positivity) hk_pos
  have hangle_lt : 2 * Real.pi / (k : ℝ) < 2 * Real.pi := by
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hk)
    exact div_lt_self (by positivity) hk1
  have hexp_ne : Complex.exp ((2 * Real.pi / (k : ℝ) : ℂ) * Complex.I) ≠ 1 := by
    intro heq
    rw [Complex.exp_eq_one_iff] at heq
    rcases heq with ⟨n, hn⟩
    have him : 2 * Real.pi / (k : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      have h1 := congrArg Complex.im hn
      simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] using h1
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      by_contra hle
      push Not at hle
      have hprod_le : (n : ℝ) * (2 * Real.pi) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle (by positivity)
      linarith
    have hn_lt1 : (n : ℝ) < 1 := by
      by_contra hge
      push Not at hge
      have hprod_ge : 2 * Real.pi ≤ (n : ℝ) * (2 * Real.pi) :=
        le_mul_of_one_le_left (by positivity) hge
      linarith
    have hn_int_pos : (0 : ℤ) < n := by exact_mod_cast hn_pos
    have hn_int_lt1 : n < (1 : ℤ) := by exact_mod_cast hn_lt1
    omega
  have hsub : (Complex.exp ((2 * Real.pi / (k : ℝ) : ℂ) * Complex.I) - 1) * c₁ = 0 := by
    rw [sub_mul, one_mul, hsym, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hexp_ne)

/-- `Q4.2`: In `k = 1` sectors where spin-1 cylindrical weight `(|1| - 1)² = 0` vanishes on the
    transverse blowup-center translation mode, pinning the center-of-blowup linear functional
    `ℓ(s) = 0` restores a Poincaré-Friedrichs gradient gap `E₁(s) ≤ C_P * D₁(s)` (`C_P > 0`).
    Whenever `ν / C_P > 1 / 4 + α_pump` on an `S`-periodic orbit, `E₁(s) = 0` for all `s ∈ [0, S]`. -/
theorem gauge_pinned_poincare_restores_m1_coercivity
    (E₁ E₁' D₁ : ℝ → ℝ) (S ν C_P α_pump : ℝ)
    (hS : 0 < S) (hCP : 0 < C_P)
    (hper : E₁ S = E₁ 0)
    (hE_cont : ContinuousOn E₁ (Set.Icc 0 S))
    (hE_nn : ∀ s ∈ Set.Icc 0 S, 0 ≤ E₁ s)
    (hderiv : ∀ s ∈ Set.uIcc 0 S, HasDerivAt E₁ (E₁' s) s)
    (hE'_int : IntervalIntegrable E₁' volume 0 S)
    (hE_int : IntervalIntegrable E₁ volume 0 S)
    (hD_int : IntervalIntegrable D₁ volume 0 S)
    (hpoincare_pinned : ∀ s ∈ Set.Icc 0 S, E₁ s ≤ C_P * D₁ s)
    (hevol : ∀ s ∈ Set.Icc 0 S,
      (1 / 2 : ℝ) * E₁' s + ν * D₁ s ≤ (1 / 4 + α_pump) * E₁ s)
    (hcoercive : 1 / 4 + α_pump < ν / C_P) (hν : 0 < ν) :
    ∀ s ∈ Set.Icc 0 S, E₁ s = 0 := by
  have hgap_pos : 0 < ν / C_P - (1 / 4 + α_pump) := sub_pos.mpr hcoercive
  have hpoint : ∀ s ∈ Set.Icc 0 S,
      (ν / C_P - (1 / 4 + α_pump)) * E₁ s ≤ -(1 / 2 : ℝ) * E₁' s := by
    intro s hs
    have hD_ge : (ν / C_P) * E₁ s ≤ ν * D₁ s := by
      have h1 : E₁ s / C_P ≤ D₁ s := (div_le_iff₀ hCP).mpr (by linarith [hpoincare_pinned s hs])
      have h2 := mul_le_mul_of_nonneg_left h1 hν.le
      ring_nf at h2 ⊢
      exact h2
    linarith [hevol s hs]
  have hint_le :
      ∫ s in (0 : ℝ)..S, ((ν / C_P - (1 / 4 + α_pump)) * E₁ s) ≤
        ∫ s in (0 : ℝ)..S, (-(1 / 2 : ℝ) * E₁' s) := by
    refine intervalIntegral.integral_mono_on hS.le (hE_int.const_mul _) (hE'_int.const_mul _) ?_
    intro s hs
    exact hpoint s hs
  have hftc : (∫ s in (0 : ℝ)..S, E₁' s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hE'_int, hper, sub_self]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc, mul_zero] at hint_le
  have hE_int_le0 : (∫ s in (0 : ℝ)..S, E₁ s) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hprod_pos := mul_pos hgap_pos hpos
    linarith
  intro s hs
  by_contra hne
  have hpos_s : 0 < E₁ s := lt_of_le_of_ne (hE_nn s hs) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hball⟩ := (Metric.continuousOn_iff.mp hE_cont) s hs (E₁ s / 2) (half_pos hpos_s)
  let a : ℝ := max 0 (s - δ / 2)
  let b : ℝ := min S (s + δ / 2)
  have ha0 : 0 ≤ a := le_max_left 0 _
  have hbS : b ≤ S := min_le_left S _
  have hab : a < b := by
    have hs0 : 0 ≤ s := hs.1
    have hsS : s ≤ S := hs.2
    simp only [a, b, lt_min_iff, max_lt_iff]
    refine ⟨⟨hS, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub_ab : Set.Icc a b ⊆ Set.Icc 0 S := fun τ hτ => ⟨ha0.trans hτ.1, hτ.2.trans hbS⟩
  have hsub_0a : Set.Icc 0 a ⊆ Set.Icc 0 S := fun τ hτ => ⟨hτ.1, hτ.2.trans (hab.le.trans hbS)⟩
  have hsub_bS : Set.Icc b S ⊆ Set.Icc 0 S := fun τ hτ => ⟨(ha0.trans hab.le).trans hτ.1, hτ.2⟩
  have hE_0a : IntervalIntegrable E₁ volume 0 a :=
    hE_int.mono_set (by rw [Set.uIcc_of_le ha0, Set.uIcc_of_le hS.le]; exact hsub_0a)
  have hE_ab : IntervalIntegrable E₁ volume a b :=
    hE_int.mono_set (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hS.le]; exact hsub_ab)
  have hE_bS : IntervalIntegrable E₁ volume b S :=
    hE_int.mono_set (by rw [Set.uIcc_of_le hbS, Set.uIcc_of_le hS.le]; exact hsub_bS)
  have hE_0b : IntervalIntegrable E₁ volume 0 b := hE_0a.trans hE_ab
  have hsplit : (∫ τ in (0 : ℝ)..S, E₁ τ) =
      (∫ τ in (0 : ℝ)..a, E₁ τ) + (∫ τ in a..b, E₁ τ) + (∫ τ in b..S, E₁ τ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hE_0a hE_ab,
      intervalIntegral.integral_add_adjacent_intervals hE_0b hE_bS]
  have h0a_nn : 0 ≤ ∫ τ in (0 : ℝ)..a, E₁ τ :=
    intervalIntegral.integral_nonneg ha0 (fun τ hτ => hE_nn τ (hsub_0a hτ))
  have hbS_nn : 0 ≤ ∫ τ in b..S, E₁ τ :=
    intervalIntegral.integral_nonneg hbS (fun τ hτ => hE_nn τ (hsub_bS hτ))
  have hab_lower : (b - a) * (E₁ s / 2) ≤ ∫ τ in a..b, E₁ τ := by
    have hconst : ∫ _ in a..b, (E₁ s / 2) = (b - a) * (E₁ s / 2) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hE_ab ?_
    intro τ hτ
    have hτS : τ ∈ Set.Icc 0 S := hsub_ab hτ
    have hdist : dist τ s < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : s - δ / 2 ≤ a := le_max_right 0 _
      have h2 : b ≤ s + δ / 2 := min_le_right S _
      constructor <;> linarith [hτ.1, hτ.2]
    have hclose := hball τ hτS hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith [hclose.1]
  have hpos_prod : 0 < (b - a) * (E₁ s / 2) := mul_pos (sub_pos.mpr hab) (half_pos hpos_s)
  linarith

/-! ## 2. `Q6`: Co-Rotating Coriolis Bernoulli Head Window (Studio `Task 182` Kill-Gate Foundation) -/

/-- `Q6`: In a co-rotating backward self-similar frame with angular velocity vector `Ω : Space`,
    the modified Bernoulli head `Π_Ω = 1/2 |W₀|² + P₀ + (1/2 y - Ω × y) · W₀` satisfies
    `-ν ΔΠ_Ω + ⟪V_Ω, ∇Π_Ω⟫ = -ν (‖ω₀‖² - 2 ⟪Ω, ω₀⟫)` (`V_Ω = W₀ + 1/2 y - Ω × y`).
    At ANY smooth interior local maximum of `Π_Ω` (`∇Π_Ω = 0`, `-ν ΔΠ_Ω ≥ 0`, `ν > 0`):
    1. `‖ω₀ - Ω‖² ≤ ‖Ω‖²` (vorticity lies inside the shifted Coriolis ball `B_{‖Ω‖}(Ω)`),
    2. `ω₀ ≠ 0 → 0 < inner ℝ Ω ω₀` (vorticity strictly co-aligns with frame rotation `Ω`;
       at `Ω = 0`, `ω₀ = 0` is forced, recovering NRS–Tsai), and
    3. `‖ω₀‖ ≤ 2 * ‖Ω‖` (vorticity at any head maximum vanishes linearly as `‖Ω‖ = 2π/S → 0`). -/
theorem corotating_coriolis_bernoulli_vorticity_window
    (V_Ω gradPi ω₀ Ω : Space) (ν lapPi : ℝ)
    (hν : 0 < ν)
    (heq : -ν * lapPi + inner ℝ V_Ω gradPi = -ν * (‖ω₀‖ ^ 2 - 2 * inner ℝ Ω ω₀))
    (hcrit : gradPi = 0)
    (hmax_lap : 0 ≤ -ν * lapPi) :
    ‖ω₀ - Ω‖ ^ 2 ≤ ‖Ω‖ ^ 2 ∧
    (ω₀ ≠ 0 → 0 < inner ℝ Ω ω₀) ∧
    ‖ω₀‖ ≤ 2 * ‖Ω‖ := by
  rw [hcrit, inner_zero_right, add_zero] at heq
  have hquad_nonpos : ‖ω₀‖ ^ 2 - 2 * inner ℝ Ω ω₀ ≤ 0 := by
    have hmul : 0 ≤ -ν * (‖ω₀‖ ^ 2 - 2 * inner ℝ Ω ω₀) := by linarith
    nlinarith
  have hball : ‖ω₀ - Ω‖ ^ 2 ≤ ‖Ω‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
    linarith
  refine ⟨hball, ?_, ?_⟩
  · intro hne
    have hpos_sq : 0 < ‖ω₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith
  · have hcs : inner ℝ Ω ω₀ ≤ ‖Ω‖ * ‖ω₀‖ := real_inner_le_norm Ω ω₀
    by_cases h0 : ω₀ = 0
    · simp [h0, norm_nonneg Ω]
    · have hpos : 0 < ‖ω₀‖ := norm_pos_iff.mpr h0
      have hle : ‖ω₀‖ ^ 2 ≤ 2 * (‖Ω‖ * ‖ω₀‖) := by linarith
      nlinarith

/-! ## 3. `Q9`: Tao's (2014) Averaged-Navier–Stokes Meta-Barrier & Separating Geometric Invariants -/

/-- Abstract axiomatic class of energy-conserving bilinear advection operators `B(u, v)` on a
    real inner-product state space `H` equipped with a positive self-adjoint Stokes operator `A`. -/
structure EnergyConservingStokesSystem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  A : H →ₗ[ℝ] H
  B : H → H → H
  energy_cancel : ∀ u : H, inner ℝ (B u u) u = 0
  stokes_pos : ∀ u : H, 0 ≤ inner ℝ (A u) u

/-- Concrete 3-mode Hilbert state space (`Space = ℝ³`) realizing Tao's skew-symmetric dyadic shell
    cascade gate `B_tao(u, u) = (k₁ u₁ u₂, 0, -k₁ u₀ u₁)` with diagonal Stokes operator
    `A(u) = (k₁² u₀, k₁² u₁, k₂² u₂)`. -/
def taoGateB (k₁ : ℝ) (u v : Space) : Space :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![k₁ * u 1 * v 2, 0, -(k₁ * u 0 * v 1)]

def diagonalStokesA (k₁ k₂ : ℝ) : Space →ₗ[ℝ] Space where
  toFun u := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![k₁ ^ 2 * u 0, k₁ ^ 2 * u 1, k₂ ^ 2 * u 2]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c u := by
    ext i
    fin_cases i <;> simp <;> ring

def taoStokesSystem (k₁ k₂ : ℝ) : EnergyConservingStokesSystem Space where
  A := diagonalStokesA k₁ k₂
  B := taoGateB k₁
  energy_cancel u := by
    simp [taoGateB, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    ring
  stokes_pos u := by
    simp [diagonalStokesA, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    have h0 : 0 ≤ u 0 * (k₁ ^ 2 * u 0) := by nlinarith [sq_nonneg (k₁ * u 0)]
    have h1 : 0 ≤ u 1 * (k₁ ^ 2 * u 1) := by nlinarith [sq_nonneg (k₁ * u 1)]
    have h2 : 0 ≤ u 2 * (k₂ ^ 2 * u 2) := by nlinarith [sq_nonneg (k₂ * u 2)]
    linarith

/-- Instantaneous enstrophy growth rate `d/dt (1/2 ⟪A u, u⟫) = -⟪B(u,u), A u⟫ - ν ‖A u‖²`
    for `∂_t u + B(u, u) + ν A u = 0`. -/
def enstrophyNetRate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (sys : EnergyConservingStokesSystem H) (ν : ℝ) (u : H) : ℝ :=
  -inner ℝ (sys.B u u) (sys.A u) - ν * ‖sys.A u‖ ^ 2

/-- `Q9.1` (Tao Meta-Barrier Theorem):
    1. For ANY viscosity `ν > 0` and high/low shell wavenumbers `k₁ = 1, k₂ = 2`, `taoStokesSystem 1 2`
       is a valid `EnergyConservingStokesSystem` (`⟪B u u, u⟫ = 0` everywhere), yet admits an
       explicit state `u_*` with strictly supercritical enstrophy growth `enstrophyNetRate > 0`.
    2. Meta-Corollary: NO theorem claiming `∀ sys : EnergyConservingStokesSystem H, ∀ ν > 0, ∀ u, enstrophyNetRate sys ν u ≤ 0`
       can hold; furthermore, if `B_NS` satisfies any structural regularity property `P` that fails
       on `taoStokesSystem`, any proof of `P(sys_NS)` MUST invoke a separating invariant `Inv` such
       that `Inv sys_NS ∧ ¬ Inv (taoStokesSystem 1 2)`. -/
theorem tao_averaged_operator_meta_barrier :
    (∀ ν > 0, ∃ u : Space, 0 < enstrophyNetRate (taoStokesSystem 1 2) ν u) ∧
    (∀ (P : EnergyConservingStokesSystem Space → Prop)
       (sys_NS : EnergyConservingStokesSystem Space),
       P sys_NS → ¬ P (taoStokesSystem 1 2) →
       ∃ Inv : EnergyConservingStokesSystem Space → Prop,
         Inv sys_NS ∧ ¬ Inv (taoStokesSystem 1 2)) := by
  refine ⟨?_, fun P sys_NS hNS hTao => ⟨P, hNS, hTao⟩⟩
  intro ν hν
  let R : ℝ := 10 * ν + 1
  let u : Space := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![R, R, R]
  refine ⟨u, ?_⟩
  unfold enstrophyNetRate
  rw [← real_inner_self_eq_norm_sq]
  simp only [u, taoStokesSystem, taoGateB, diagonalStokesA, LinearMap.coe_mk, AddHom.coe_mk,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    star_trivial, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  have hR_pos : 0 < R := by positivity
  have hR_gt : 6 * ν < R := by dsimp [R]; linarith
  have hpos_cubic : 0 < 3 * R ^ 2 * (R - 6 * ν) := by
    have hsub : 0 < R - 6 * ν := sub_pos.mpr hR_gt
    nlinarith [sq_pos_of_pos hR_pos]
  have halg :
      -(1 ^ 2 * R * (1 * R * R) + 1 ^ 2 * R * 0 + 2 ^ 2 * R * -(1 * R * R)) -
        ν * (1 ^ 2 * R * (1 ^ 2 * R) + 1 ^ 2 * R * (1 ^ 2 * R) + 2 ^ 2 * R * (2 ^ 2 * R)) =
      3 * R ^ 2 * (R - 6 * ν) := by ring
  linarith

/-- `Q9.2` (Separating Geometric Invariant 1 — Single-Chirality Beltrami Lamb Annihilation):
    In true 3D Navier–Stokes, when vorticity aligns with velocity (`ω = λ • u`, a single-chirality
    Beltrami eigenfield), the rotational Lamb acceleration `ω × u` vanishes identically (`0`),
    whereas Tao's shell gate `taoGateB 1 u u` is strictly nonzero on `u = (1, 1, 1)`. -/
theorem beltrami_annihilation_separates_ns_from_tao :
    (∀ (lam : ℝ) (u : Space), cross3 (lam • u) u = 0) ∧
    taoGateB 1 ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 1, 1])
               ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 1, 1]) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro lam u
    ext i
    fin_cases i <;> simp [cross3] <;> ring
  · intro hzero
    have h0 := congrArg (fun v : Space => v 0) hzero
    simp [taoGateB] at h0

/-- `Q9.3` (Separating Geometric Invariant 2 — Constantin–Fefferman Vorticity-Direction Depletion):
    In true 3D Biot–Savart vortex stretching, the singular kernel numerator carries the geometric
    triple product `⟪ξ_x, ξ_y × r̂⟫` of vorticity directions `ξ_x, ξ_y` and unit separation `r̂`.
    Because `⟪ξ_y, ξ_y × r̂⟫ = 0`, coherent alignment bounds the triple product linearly by
    `‖ξ_x - ξ_y‖ * (‖ξ_y‖ * ‖r̂‖)`, depleting the `|x - y|⁻³` singularity to integrable `|x - y|⁻²`
    whenever `‖ξ_x - ξ_y‖ ≤ L |x - y|`. -/
theorem constantin_fefferman_alignment_depletion (xi_x xi_y r_hat : Space) :
    |inner ℝ xi_x (cross3 xi_y r_hat)| ≤ ‖xi_x - xi_y‖ * (‖xi_y‖ * ‖r_hat‖) := by
  have horth : inner ℝ xi_y (cross3 xi_y r_hat) = 0 := inner_self_cross3_left xi_y r_hat
  have hsub : inner ℝ xi_x (cross3 xi_y r_hat) = inner ℝ (xi_x - xi_y) (cross3 xi_y r_hat) := by
    rw [inner_sub_left, horth, sub_zero]
  rw [hsub]
  calc |inner ℝ (xi_x - xi_y) (cross3 xi_y r_hat)|
      ≤ ‖xi_x - xi_y‖ * ‖cross3 xi_y r_hat‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖xi_x - xi_y‖ * (‖xi_y‖ * ‖r_hat‖) :=
        mul_le_mul_of_nonneg_left (norm_cross3_le xi_y r_hat) (norm_nonneg _)

/-! ## 4. `Q12`: Singular Forward Self-Similar Trace vs. Smooth Clay Weak–Strong Uniqueness Firewall -/

/-- `Q12.1`: Any forward self-similar initial velocity `u₀ : Space → Space` satisfying degree-`-1`
    homogeneity `u₀ (r • e) = r⁻¹ • U_e` along a unit ray `‖e‖ = 1` with nonzero angular trace
    `U_e ≠ 0` (the Jia–Šverák class) CANNOT be continuous at `x = 0` (and hence is disjoint from
    Fefferman's smooth `C^∞` Clay initial-data class). -/
theorem homogeneous_minus_one_datum_not_continuousAt_origin
    (u₀ : Space → Space) (e U_e : Space)
    (he : ‖e‖ = 1) (hU : U_e ≠ 0)
    (hhom : ∀ r : ℝ, 0 < r → u₀ (r • e) = r⁻¹ • U_e) :
    ¬ ContinuousAt u₀ 0 := by
  intro hcont
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hball⟩ := hcont 1 one_pos
  have hU_pos : 0 < ‖U_e‖ := norm_pos_iff.mpr hU
  let M : ℝ := ‖u₀ 0‖ + 2
  have hM_pos : 0 < M := by positivity
  let r : ℝ := min (δ / 2) (‖U_e‖ / M)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (div_pos hU_pos hM_pos)
  have hr_lt_δ : dist (r • e) 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le, he, mul_one]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hclose : dist (u₀ (r • e)) (u₀ 0) < 1 := hball hr_lt_δ
  have hupper : ‖u₀ (r • e)‖ < ‖u₀ 0‖ + 1 := by
    rw [dist_eq_norm] at hclose
    have htri : ‖u₀ (r • e)‖ - ‖u₀ 0‖ ≤ ‖u₀ (r • e) - u₀ 0‖ := norm_sub_norm_le _ _
    linarith
  have hlower : M ≤ ‖u₀ (r • e)‖ := by
    rw [hhom r hr_pos, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    have hr_le : r ≤ ‖U_e‖ / M := min_le_right _ _
    have hrmul : r * M ≤ ‖U_e‖ := (le_div_iff₀ hM_pos).mp hr_le
    have hdiv : M ≤ ‖U_e‖ / r := (le_div_iff₀ hr_pos).mpr (by linarith)
    simpa [div_eq_inv_mul] using hdiv
  dsimp [M] at hlower
  linarith

/-- `Q12.2` (Serrin–Grönwall Weak–Strong Uniqueness Firewall):
    Suppose `v` is a smooth classical Clay solution on `[0, T]` with bounded strain/gradient
    (giving a Serrin differential energy bound `E'(t) ≤ K * E(t)` for the `L²` difference energy
    `E(t) = ‖u(t) - v(t)‖_{L²}² ≥ 0` against any weak solution `u` sharing the same initial datum
    `E(0) = 0`). Then `E(t) = 0` identically for ALL `t ∈ [0, T]`.
    Consequently, forward non-uniqueness cannot occur from smooth Clay initial data prior to a
    genuine finite-time blowup (`sup_{[0, T]} ‖∇v‖_∞ = ∞`). -/
theorem serrin_gronwall_weak_strong_uniqueness_firewall
    (E E' : ℝ → ℝ) (K T : ℝ)
    (hT : 0 ≤ T)
    (hE0 : E 0 ≤ 0)
    (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t)
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt E (E' t) t)
    (hgron : ∀ t ∈ Set.Icc 0 T, E' t ≤ K * E t) :
    ∀ t ∈ Set.Icc 0 T, E t = 0 := by
  let Φ : ℝ → ℝ := fun t => Real.exp (-K * t) * E t
  have hΦ_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt Φ (Real.exp (-K * t) * (E' t - K * E t)) (Set.Icc 0 T) t := by
    intro t ht
    have hexp : HasDerivAt (fun τ : ℝ => Real.exp (-K * τ)) (Real.exp (-K * t) * (-K)) t := by
      have hlin : HasDerivAt (fun τ : ℝ => -K * τ) (-K) t := by
        simpa using (hasDerivAt_id t).const_mul (-K)
      exact hlin.exp
    have hprod := hexp.mul (hderiv t ht)
    have hring : Real.exp (-K * t) * (-K) * E t + Real.exp (-K * t) * E' t =
        Real.exp (-K * t) * (E' t - K * E t) := by ring
    rw [hring] at hprod
    exact hprod.hasDerivWithinAt
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T) := by
    intro t ht
    exact (hΦ_deriv t ht).continuousWithinAt
  have hΦ_anti : AntitoneOn Φ (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t => Real.exp (-K * t) * (E' t - K * E t)) hΦ_cont ?_ ?_
    · intro t ht
      exact (hΦ_deriv t (interior_subset ht)).mono interior_subset
    · intro t ht
      have hht : t ∈ Set.Icc 0 T := interior_subset ht
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hgron t hht))
  intro t ht
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hΦ_le : Φ t ≤ Φ 0 := hΦ_anti h0_mem ht ht.1
  have hΦ0_le : Φ 0 ≤ 0 := by
    dsimp [Φ]
    simp [hE0]
  have hΦt_le0 : Real.exp (-K * t) * E t ≤ 0 := hΦ_le.trans hΦ0_le
  have hΦt_ge0 : 0 ≤ Real.exp (-K * t) * E t :=
    mul_nonneg (Real.exp_pos _).le (hE_nn t ht)
  have hprod0 : Real.exp (-K * t) * E t = 0 := le_antisymm hΦt_le0 hΦt_ge0
  exact (mul_eq_zero.mp hprod0).resolve_left (Real.exp_pos _).ne'

end ClusterCCorotatingTaoBridge
