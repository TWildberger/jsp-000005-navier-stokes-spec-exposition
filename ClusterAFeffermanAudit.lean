import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology BigOperators

noncomputable section

namespace ClusterAFeffermanAudit

/-!
# Cluster A (`Q1`–`Q3`): Machine-Checked Fefferman One-Way Implication & Operator-Totalization Audit

This module formally bridges the definitions in `tristanbuckmaster/navier-stokes` (`Challenge.lean`)
and the Clay Millennium / DeepMind `FormalConjectures` specification (`NavierStokes.lean`),
along with negative controls for partial/totalized real-analysis operators and
solenoidal vector-potential cutoff localization (`Cutoff.lean`).
-/

abbrev Space := EuclideanSpace ℝ (Fin 3)

def unitVec (i : Fin 3) : Space := EuclideanSpace.single i 1

def divergenceAt (v : Space → Space) (x : Space) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ v x (unitVec i)) i

def sumSecondPartialsAt (v : Space → Space) (x : Space) : Space :=
  ∑ i : Fin 3, iteratedFDeriv ℝ 2 v x ![unitVec i, unitVec i]

def gradientAt (p : Space → ℝ) (x : Space) : Space :=
  ∑ i : Fin 3, fderiv ℝ p x (unitVec i) • unitVec i

def advectionAt (v : Space → Space) (x : Space) : Space :=
  fderiv ℝ v x (v x)

def IsOnePeriodic {F : Type*} (g : Space → F) : Prop :=
  ∀ (i : Fin 3) (x : Space), g (x + unitVec i) = g x

/-! ## 1. Exact Specification Predicates: Buckmaster (`Challenge.lean`) vs. Fefferman (`NavierStokes.lean`) -/

/-- Buckmaster `Challenge.lean` smooth solution predicate (`t > 0` open-ray `deriv`). -/
structure IsSmoothSolutionBuckmaster (ν : ℝ) (u₀ : Space → Space)
    (u : ℝ → Space → Space) (p : ℝ → Space → ℝ) : Prop where
  smooth_velocity : ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (Set.Ici 0 ×ˢ Set.univ)
  smooth_pressure : ContDiffOn ℝ ∞ (fun z : ℝ × Space => p z.1 z.2) (Set.Ici 0 ×ˢ Set.univ)
  initial : ∀ x, u 0 x = u₀ x
  momentum : ∀ t > 0, ∀ x,
    deriv (fun τ => u τ x) t + advectionAt (u t) x =
      ν • sumSecondPartialsAt (u t) x - gradientAt (p t) x
  incompressible : ∀ t > 0, ∀ x, divergenceAt (u t) x = 0

/-- Buckmaster `Challenge.lean:35-39` whole-space breakdown statement. -/
def BreakdownOnSpaceBuckmaster : Prop :=
  ∀ ν > 0, ∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
    (∀ x, divergenceAt u₀ x = 0) ∧
    ¬ ∃ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ), IsSmoothSolutionBuckmaster ν u₀ u p ∧
      ∃ C : ℝ, ∀ t ≥ 0, ∫⁻ x, ENNReal.ofReal (‖u t x‖ ^ 2) ≤ ENNReal.ofReal C

/-- Buckmaster `Challenge.lean:41-45` periodic torus breakdown statement (unconstrained pressure `p`). -/
def BreakdownOnTorusBuckmaster : Prop :=
  ∀ ν > 0, ∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧
    IsOnePeriodic u₀ ∧ (∀ x, divergenceAt u₀ x = 0) ∧
    ¬ ∃ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ), IsSmoothSolutionBuckmaster ν u₀ u p ∧
      ∀ t ≥ 0, IsOnePeriodic (u t)

/-- Fefferman / `FormalConjectures` Condition (4) Schwartz initial-velocity predicate on `ℝ³`. -/
structure InitialVelocityConditionDecayFefferman (u₀ : Space → Space) : Prop where
  div_free : ∀ x, divergenceAt u₀ x = 0
  smooth : ContDiff ℝ ∞ u₀
  decay : ∀ (m : ℕ) (K : ℝ), ∃ C : ℝ, ∀ x : Space,
    ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

/-- Fefferman / `FormalConjectures` periodic initial-velocity predicate on `ℝ³/ℤ³`. -/
structure InitialVelocityConditionPeriodicFefferman (u₀ : Space → Space) : Prop where
  div_free : ∀ x, divergenceAt u₀ x = 0
  smooth : ContDiff ℝ ∞ u₀
  isOnePeriodic : IsOnePeriodic u₀

/-- Fefferman / `FormalConjectures` unforced (`f ≡ 0`) closed-ray `t ≥ 0` solution (`derivWithin`). -/
structure IsSmoothSolutionFeffermanUnforced (ν : ℝ) (u₀ : Space → Space)
    (u : ℝ → Space → Space) (p : ℝ → Space → ℝ) : Prop where
  smooth_velocity : ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (Set.Ici 0 ×ˢ Set.univ)
  smooth_pressure : ContDiffOn ℝ ∞ (fun z : ℝ × Space => p z.1 z.2) (Set.Ici 0 ×ˢ Set.univ)
  initial : ∀ x, u 0 x = u₀ x
  momentum : ∀ t ≥ 0, ∀ x,
    derivWithin (fun τ => u τ x) (Set.Ici 0) t + advectionAt (u t) x =
      ν • sumSecondPartialsAt (u t) x - gradientAt (p t) x
  incompressible : ∀ t ≥ 0, ∀ x, divergenceAt (u t) x = 0

/-- Fefferman / `FormalConjectures` unforced (`f ≡ 0`) whole-space breakdown (`MemLp` + Bochner `< E`). -/
def BreakdownOnSpaceFeffermanUnforced : Prop :=
  ∀ ν > 0, ∃ u₀ : Space → Space, InitialVelocityConditionDecayFefferman u₀ ∧
    ¬ ∃ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ),
      IsSmoothSolutionFeffermanUnforced ν u₀ u p ∧
      (∀ t ≥ 0, MemLp (fun x => ‖u t x‖) 2 volume) ∧
      (∃ E : ℝ, ∀ t ≥ 0, (∫ x : Space, ‖u t x‖ ^ 2) < E)

/-- Fefferman + Clay Periodic Pressure Erratum unforced (`f ≡ 0`) torus breakdown. -/
def BreakdownOnTorusFeffermanUnforced : Prop :=
  ∀ ν > 0, ∃ u₀ : Space → Space, InitialVelocityConditionPeriodicFefferman u₀ ∧
    ¬ ∃ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ),
      IsSmoothSolutionFeffermanUnforced ν u₀ u p ∧
      (∀ t ≥ 0, IsOnePeriodic (u t)) ∧
      (∀ t ≥ 0, IsOnePeriodic (p t))

/-! ## 2. `Q1.A`: Compact Support Strictly Strengthens Fefferman Schwartz Decay (`∀ m : ℕ, ∀ K : ℝ`) -/

/-- Outside `tsupport u₀`, `u₀` vanishes on a neighborhood so `iteratedFDeriv ℝ m u₀ x = 0`. -/
lemma iteratedFDeriv_eq_zero_of_notMem_tsupport {u₀ : Space → Space} (m : ℕ) {x : Space}
    (hx : x ∉ tsupport u₀) : iteratedFDeriv ℝ m u₀ x = 0 := by
  have hzero : u₀ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  exact (hzero.iteratedFDeriv ℝ m).eq_of_nhds.trans (by simp)

/-- Every smooth compactly supported divergence-free initial velocity `u₀ ∈ C^∞_c(ℝ³)` satisfies
    Fefferman's Schwartz decay condition (4) for all orders `m : ℕ` and all exponents `K : ℝ`
    (including `K ≤ 0` and arbitrarily large `K > 0`). -/
theorem compactSupport_implies_fefferman_decay {u₀ : Space → Space}
    (hsmooth : ContDiff ℝ ∞ u₀) (hcomp : HasCompactSupport u₀)
    (hdiv : ∀ x, divergenceAt u₀ x = 0) :
    InitialVelocityConditionDecayFefferman u₀ := by
  refine ⟨hdiv, hsmooth, ?_⟩
  intro m K
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : Space)
  let R' : ℝ := max R 0
  have hR'0 : 0 ≤ R' := le_max_right R 0
  have hsub : tsupport u₀ ⊆ Metric.closedBall (0 : Space) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  have hcont_m : Continuous (fun x : Space => ‖iteratedFDeriv ℝ m u₀ x‖) :=
    (hsmooth.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr le_top)).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) R').exists_bound_of_continuousOn
    hcont_m.continuousOn
  let M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right M 0
  let K' : ℝ := max K 0
  have hK'0 : 0 ≤ K' := le_max_right K 0
  refine ⟨M' * (1 + R') ^ K', fun x => ?_⟩
  have h1x_pos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hpow_pos : 0 < (1 + ‖x‖) ^ K := Real.rpow_pos_of_pos h1x_pos K
  by_cases hx : x ∈ tsupport u₀
  · have hxB : x ∈ Metric.closedBall (0 : Space) R' := hsub hx
    have hnorm_le : ‖x‖ ≤ R' := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
    have hfx_le : ‖iteratedFDeriv ℝ m u₀ x‖ ≤ M' := by
      have h1 : ‖‖iteratedFDeriv ℝ m u₀ x‖‖ ≤ M := hM x hxB
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left M 0)
    rw [le_div_iff₀ hpow_pos]
    have hpow_le : (1 + ‖x‖) ^ K ≤ (1 + R') ^ K' := by
      have h1x_ge1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
      have h1R_ge1 : (1 : ℝ) ≤ 1 + R' := by linarith [hR'0]
      calc (1 + ‖x‖) ^ K ≤ (1 + ‖x‖) ^ K' :=
            Real.rpow_le_rpow_of_exponent_le h1x_ge1 (le_max_left K 0)
        _ ≤ (1 + R') ^ K' :=
            Real.rpow_le_rpow h1x_pos.le (by linarith) hK'0
    exact mul_le_mul hfx_le hpow_le hpow_pos.le hM'0
  · rw [iteratedFDeriv_eq_zero_of_notMem_tsupport m hx, norm_zero]
    have h1R_pos : 0 < 1 + R' := by linarith [hR'0]
    exact div_nonneg (mul_nonneg hM'0 (Real.rpow_pos_of_pos h1R_pos K').le) hpow_pos.le

/-! ## 3. `Q2`: operator-totalization Energy Totalization Equivalence & Negative Controls -/

/-- For any continuous spatial velocity slice `w : Space → Space`, Buckmaster's `ENNReal.ofReal`
    lintegral energy bound `∃ C : ℝ, ∀ t ≥ 0, ∫⁻ x, ENNReal.ofReal (‖u t x‖^2) ≤ ENNReal.ofReal C`
    is logically equivalent to `FormalConjectures`'s paired `MemLp 2` + Bochner `< E` guard. -/
theorem ennreal_ofReal_energy_iff_memLp_bochner {u : ℝ → Space → Space}
    (hcont : ∀ t ≥ 0, Continuous (u t)) :
    (∃ C : ℝ, ∀ t ≥ 0, ∫⁻ x : Space, ENNReal.ofReal (‖u t x‖ ^ 2) ≤ ENNReal.ofReal C) ↔
      ((∀ t ≥ 0, MemLp (fun x : Space => ‖u t x‖) 2 volume) ∧
       (∃ E : ℝ, ∀ t ≥ 0, (∫ x : Space, ‖u t x‖ ^ 2) < E)) := by
  constructor
  · rintro ⟨C, hC⟩
    have hint : ∀ t ≥ 0, Integrable (fun x : Space => ‖u t x‖ ^ 2) volume := by
      intro t ht
      have hmeas : AEStronglyMeasurable (fun x : Space => ‖u t x‖ ^ 2) volume :=
        ((hcont t ht).norm.pow 2).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩
      unfold HasFiniteIntegral
      have heq : (fun a : Space => ‖‖u t a‖ ^ 2‖ₑ) =
          (fun a : Space => ENNReal.ofReal (‖u t a‖ ^ 2)) := by
        ext a
        exact Real.eNorm_eq_ofReal (sq_nonneg _)
      rw [heq]
      exact lt_of_le_of_lt (hC t ht) ENNReal.ofReal_lt_top
    refine ⟨?_, max C 0 + 1, ?_⟩
    · intro t ht
      rw [memLp_two_iff_integrable_sq_norm ((hcont t ht).norm.aestronglyMeasurable)]
      simpa using hint t ht
    · intro t ht
      have hnn : 0 ≤ᵐ[volume] (fun x : Space => ‖u t x‖ ^ 2) :=
        Eventually.of_forall (fun x => sq_nonneg _)
      have hboch : ENNReal.ofReal (∫ x : Space, ‖u t x‖ ^ 2) =
          ∫⁻ x : Space, ENNReal.ofReal (‖u t x‖ ^ 2) :=
        ofReal_integral_eq_lintegral_ofReal (hint t ht) hnn
      have hle : ENNReal.ofReal (∫ x : Space, ‖u t x‖ ^ 2) ≤ ENNReal.ofReal (max C 0) := by
        rw [hboch]
        exact (hC t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))
      have hreal_le : (∫ x : Space, ‖u t x‖ ^ 2) ≤ max C 0 :=
        (ENNReal.ofReal_le_ofReal_iff (le_max_right C 0)).mp hle
      linarith
  · rintro ⟨hmem, E, hE⟩
    refine ⟨max E 0, fun t ht => ?_⟩
    have hint_norm : Integrable (fun x : Space => ‖‖u t x‖‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm ((hcont t ht).norm.aestronglyMeasurable)).mp (hmem t ht)
    have hint : Integrable (fun x : Space => ‖u t x‖ ^ 2) volume := by
      simpa using hint_norm
    have hnn : 0 ≤ᵐ[volume] (fun x : Space => ‖u t x‖ ^ 2) :=
      Eventually.of_forall (fun x => sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact ENNReal.ofReal_le_ofReal ((hE t ht).le.trans (le_max_left E 0))

/-- `ℝ³` (`Space`) has infinite Lebesgue volume (`volume Set.univ = ⊤`). -/
lemma volume_space_univ_eq_top : (volume : Measure Space) Set.univ = ⊤ := by
  by_contra hne
  have hb_pos : 0 < (volume (Metric.ball (0 : Space) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Space) one_pos).ne' measure_ball_lt_top.ne
  set b : ℝ := (volume (Metric.ball (0 : Space) 1)).toReal
  set V : ℝ := ((volume : Measure Space) Set.univ).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  let r : ℝ := max 1 ((V + 1) / b)
  have hr1 : 1 ≤ r := le_max_left 1 _
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr1
  have hr_bound : (V + 1) / b ≤ r := le_max_right 1 _
  have hfin : Module.finrank ℝ Space = 3 := by simp [Space, finrank_euclideanSpace]
  have hball_le : volume (Metric.ball (0 : Space) r) ≤ (volume : Measure Space) Set.univ :=
    measure_mono (Set.subset_univ _)
  have hreal_le : (volume (Metric.ball (0 : Space) r)).toReal ≤ V :=
    ENNReal.toReal_mono hne hball_le
  rw [Measure.addHaar_ball volume (0 : Space) hr_pos.le, hfin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at hreal_le
  have hr2 : r ≤ r * r := by nlinarith [hr1]
  have hr3_ge : r ≤ r ^ 3 := by nlinarith [hr1, hr2]
  have hmul_ge : V + 1 ≤ r ^ 3 * b := by
    have h1 : V + 1 ≤ r * b := (div_le_iff₀ hb_pos).mp hr_bound
    have h2 : r * b ≤ r ^ 3 * b := mul_le_mul_of_nonneg_right hr3_ge hb_pos.le
    linarith
  linarith

/-- operator-totalization Negative Control 1 (`ENNReal.toReal` vs. `ENNReal.ofReal`):
    The constant nonzero velocity field `w(x) = e₀` on `ℝ³` has infinite `L²` energy (`∫⁻ = ⊤`).
    A naive `.toReal` energy guard `(∫⁻ x, ENNReal.ofReal (‖w x‖^2)).toReal ≤ 0` is SPOOFED (`0 ≤ 0`),
    whereas Buckmaster's `ENNReal.ofReal` guard `≤ ENNReal.ofReal C` is FALSE for every `C : ℝ`. -/
theorem lentSpec_toReal_spoof_vs_buckmaster_ofReal_guard :
    let w : Space → Space := fun _ => unitVec 0
    ((∫⁻ x : Space, ENNReal.ofReal (‖w x‖ ^ 2)).toReal ≤ 0) ∧
    ¬ (∃ C : ℝ, (∫⁻ x : Space, ENNReal.ofReal (‖w x‖ ^ 2)) ≤ ENNReal.ofReal C) := by
  dsimp only
  have hnorm : ‖unitVec 0‖ = 1 := by
    simp [unitVec]
  have htop : (∫⁻ _ : Space, ENNReal.ofReal (‖unitVec 0‖ ^ 2)) = ⊤ := by
    rw [hnorm, one_pow, ENNReal.ofReal_one, lintegral_const, one_mul]
    exact volume_space_univ_eq_top
  refine ⟨?_, ?_⟩
  · rw [htop, ENNReal.toReal_top]
  · rintro ⟨C, hC⟩
    rw [htop, top_le_iff] at hC
    exact ENNReal.ofReal_ne_top hC

/-- operator-totalization Negative Control 2 (Unguarded Bochner `∫` without `MemLp 2`):
    On `ℝ³`, the infinite-energy constant field `w(x) = e₀` is NOT integrable, so Mathlib's
    totalized Bochner integral returns `0` (`(∫ x, ‖w x‖^2) = 0 < 1`), proving that
    `FormalConjectures`'s separate `MemLp` hypothesis is essential against `integral_undef` spoofing. -/
theorem lentSpec_bochner_undef_spoof_without_memLp :
    let w : Space → Space := fun _ => unitVec 0
    ((∫ x : Space, ‖w x‖ ^ 2) < 1) ∧ ¬ MemLp (fun x : Space => ‖w x‖) 2 volume := by
  dsimp only
  have hnorm : ‖unitVec 0‖ = 1 := by simp [unitVec]
  have hnot_int : ¬ Integrable (fun _ : Space => (1 : ℝ)) (volume : Measure Space) := by
    intro hint
    have hlt := hint.hasFiniteIntegral
    unfold HasFiniteIntegral at hlt
    rw [lintegral_const, volume_space_univ_eq_top] at hlt
    simp at hlt
  have hnot_int_w : ¬ Integrable (fun x : Space => ‖unitVec 0‖ ^ 2) volume := by
    simpa [hnorm] using hnot_int
  refine ⟨?_, ?_⟩
  · rw [integral_undef hnot_int_w]
    norm_num
  · intro hmem
    have hmeas : AEStronglyMeasurable (fun _ : Space => ‖unitVec 0‖) volume :=
      aestronglyMeasurable_const
    have hint := (memLp_two_iff_integrable_sq_norm hmeas).mp hmem
    apply hnot_int
    simpa [hnorm] using hint

/-! ## 4. `Q1.B` & `Q1.C`: Boundary Time `t = 0` (`deriv` vs `derivWithin`) & Periodic Pressure Errata -/

/-- Any Fefferman closed-ray `[0, ∞)` solution restricts immediately to Buckmaster's open-ray `(0, ∞)`
    `IsSmoothSolution` because `Set.Ici 0 ∈ 𝓝 t` for every `t > 0`. -/
theorem fefferman_solution_implies_buckmaster {ν : ℝ} {u₀ : Space → Space}
    {u : ℝ → Space → Space} {p : ℝ → Space → ℝ}
    (hF : IsSmoothSolutionFeffermanUnforced ν u₀ u p) :
    IsSmoothSolutionBuckmaster ν u₀ u p := by
  refine ⟨hF.smooth_velocity, hF.smooth_pressure, hF.initial, ?_, ?_⟩
  · intro t ht x
    have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
    rw [← derivWithin_of_mem_nhds hnhds]
    exact hF.momentum t ht.le x
  · intro t ht x
    exact hF.incompressible t ht.le x

lemma contDiff_slice_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Space → F}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Space => f z.1 z.2) (Set.Ici 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ ∞ (f t) := by
  have h : ContDiffOn ℝ ∞ ((fun z : ℝ × Space => f z.1 z.2) ∘ (fun x : Space => (t, x))) Set.univ :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht, mem_univ _⟩)
  exact contDiffOn_univ.mp h

/-- Exact Master Bridge Theorem 1 (`Q1` Whole-Space `ℝ³`):
    Buckmaster's `BreakdownOnSpace` (`Challenge.lean:35-39`) logically implies Fefferman's
    official Clay Millennium unforced (`f ≡ 0`) whole-space breakdown statement. -/
theorem buckmaster_space_breakdown_implies_fefferman_unforced :
    BreakdownOnSpaceBuckmaster → BreakdownOnSpaceFeffermanUnforced := by
  intro hBuck ν hν
  obtain ⟨u₀, hsmooth, hcomp, hdiv, hno⟩ := hBuck ν hν
  refine ⟨u₀, compactSupport_implies_fefferman_decay hsmooth hcomp hdiv, ?_⟩
  rintro ⟨u, p, hF, hmem, hE⟩
  apply hno
  have hB : IsSmoothSolutionBuckmaster ν u₀ u p := fefferman_solution_implies_buckmaster hF
  have hcont : ∀ t ≥ 0, Continuous (u t) := fun t ht =>
    (contDiff_slice_of_contDiffOn hF.smooth_velocity ht).continuous
  have hC := (ennreal_ofReal_energy_iff_memLp_bochner hcont).mpr ⟨hmem, hE⟩
  exact ⟨u, p, hB, hC⟩

/-- Exact Master Bridge Theorem 2 (`Q1` Periodic Torus `ℝ³/ℤ³`):
    Buckmaster's `BreakdownOnTorus` (`Challenge.lean:41-45`) logically implies Fefferman's
    official Clay Millennium + Periodic Pressure Erratum unforced (`f ≡ 0`) torus breakdown. -/
theorem buckmaster_torus_breakdown_implies_fefferman_unforced :
    BreakdownOnTorusBuckmaster → BreakdownOnTorusFeffermanUnforced := by
  intro hBuck ν hν
  obtain ⟨u₀, hsmooth, hper₀, hdiv, hno⟩ := hBuck ν hν
  refine ⟨u₀, ⟨hdiv, hsmooth, hper₀⟩, ?_⟩
  rintro ⟨u, p, hF, hper_u, _hper_p⟩
  exact hno ⟨u, p, fefferman_solution_implies_buckmaster hF, hper_u⟩

/-! ## 5. `Q3`: Solenoidal Vector-Potential Cutoff vs. Naive Scalar Cutoff & Proof-Cone Factorization -/

def partialAt (A : Space → Space) (i j : Fin 3) (x : Space) : ℝ :=
  (fderiv ℝ A x (unitVec i)) j

def curlAt (A : Space → Space) (x : Space) : Space :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![partialAt A 1 2 x - partialAt A 2 1 x,
      partialAt A 2 0 x - partialAt A 0 2 x,
      partialAt A 0 1 x - partialAt A 1 0 x]

/-- Why naive scalar multiplication `χ • g` breaks incompressibility (`∇ · (χ g) = ∇χ · g`),
    requiring either a nonlocal Bogovskii solver or Buckmaster's local Poincaré homotopy curl
    `∇ × (χ Ψ) = χ g + ∇χ × Ψ`. -/
theorem scalar_cutoff_divergence_defect {χ : Space → ℝ} {g : Space → Space} {x : Space}
    (hχ : DifferentiableAt ℝ χ x) (hg : DifferentiableAt ℝ g x)
    (hdiv : divergenceAt g x = 0) :
    divergenceAt (fun y => χ y • g y) x = inner ℝ (gradientAt χ x) (g x) := by
  unfold divergenceAt at hdiv ⊢
  unfold gradientAt
  have hprod : ∀ i : Fin 3,
      (fderiv ℝ (fun y => χ y • g y) x (unitVec i)) i =
        fderiv ℝ χ x (unitVec i) * g x i + χ x * (fderiv ℝ g x (unitVec i)) i := by
    intro i
    have hd : HasFDerivAt (fun y => χ y • g y)
        (χ x • fderiv ℝ g x + (fderiv ℝ χ x).smulRight (g x)) x :=
      hχ.hasFDerivAt.smul hg.hasFDerivAt
    rw [hd.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  simp_rw [hprod]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdiv, mul_zero, add_zero]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, unitVec,
    EuclideanSpace.single, Pi.single_apply]
  ring

/-- Architectural Proof-Cone Factorization (`Solution.lean` & `CertTorus/Main.lean` vs `Weak/OrbitBreakdown.lean`):
    Both `BreakdownOnSpace` and `BreakdownOnTorus` consume the exact same finite `CellSystemCondition`
    via `WeakPeriodicSimilarityProfileExists`, while `BreakdownOnSpace` strictly bypasses the
    `PeriodicSimilarityProfileExists` smooth far-field bootstrap (`CertTorus`). -/
structure UpstreamLocalizationDAG where
  CellSystemCondition : Prop
  WeakProfile : Prop
  SmoothFarFieldProfile : Prop
  SpaceBreakdown : Prop
  TorusBreakdown : Prop
  cell_to_weak : CellSystemCondition → WeakProfile
  weak_to_space_direct : WeakProfile → SpaceBreakdown
  weak_to_smooth_bootstrap : WeakProfile → SmoothFarFieldProfile
  smooth_to_torus_cutoff : SmoothFarFieldProfile → TorusBreakdown

theorem single_cell_witness_closes_both_clay_unforced_targets (dag : UpstreamLocalizationDAG)
    (hSpaceEq : dag.SpaceBreakdown = BreakdownOnSpaceBuckmaster)
    (hTorusEq : dag.TorusBreakdown = BreakdownOnTorusBuckmaster)
    (hCert : dag.CellSystemCondition) :
    BreakdownOnSpaceFeffermanUnforced ∧ BreakdownOnTorusFeffermanUnforced := by
  have hWeak : dag.WeakProfile := dag.cell_to_weak hCert
  have hSp : BreakdownOnSpaceBuckmaster := hSpaceEq ▸ dag.weak_to_space_direct hWeak
  have hTor : BreakdownOnTorusBuckmaster :=
    hTorusEq ▸ dag.smooth_to_torus_cutoff (dag.weak_to_smooth_bootstrap hWeak)
  exact ⟨buckmaster_space_breakdown_implies_fefferman_unforced hSp,
         buckmaster_torus_breakdown_implies_fefferman_unforced hTor⟩

end ClusterAFeffermanAudit
