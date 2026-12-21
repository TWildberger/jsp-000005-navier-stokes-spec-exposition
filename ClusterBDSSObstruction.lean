import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal Topology BigOperators

noncomputable section

namespace ClusterBDSSObstruction

/-!
# Cluster B (`Q4`–`Q5` & `Q8` Bridge): Machine-Checked Backward-DSS Obstruction & Packet-Arrest Suite

Companion backward-DSS obstruction suite motivated by low-azimuthal-wavenumber (`k = 2, 3`) meridian diagnostics.

Formalizes eight zero-`sorry`, zero-`native_decide` theorems establishing:
1. **`O(3)`-Twisted Periodic Ball-Energy Invariance (`so3_twisted_ball_energy_periodic`):**
   Any twisted-periodic backward-DSS profile `W (s + S) y = R (W s (R.symm y))` (`R ∈ O(3)`) has
   strictly `S`-periodic local ball kinetic energy on `B_ρ(0)` for every `ρ` and `S`.
2. **Exact Period-Averaged Backward-Leray Energy-Flux Balance (`periodic_leray_ball_energy_flux_balance`):**
   Integrating `1/2 E'(s) + ν D_R(s) - 1/4 E(s) = Φ_R(s)` over `[0, S]` with `E(S) = E(0)` kills
   `E'` identically for *every* `S > 0`, proving `∫_0^S (ν D_R - 1/4 E) = ∫_0^S Φ_R` (with the
   exact `-1/4 E` bulk sign from `∇ · (y |W|²/2)`).
3. **Quantitative Tsai–NRS Bernoulli Maximum-Principle Obstruction
   (`bernoulli_interior_max_requires_temporal_acceleration`):**
   In `-ν ΔΠ + b · ∇Π = -ν ‖ω‖² - ⟪b, W_s⟫` (`b = W + 1/2 y`), any interior local-maximum point
   (`∇Π = 0`, `-ν ΔΠ ≥ 0`) satisfies `ν ‖ω‖² ≤ ‖b‖ * ‖W_s‖`; hence `‖b‖ * ‖W_s‖ < ν ‖ω‖²` forbids
   interior Bernoulli-head peaks with `ω ≠ 0`.
4. **Spin-1 Vector Azimuthal Eigenvalue Spectrum (`vector_spin1_azimuthal_gap_spectrum`):**
   `λ(m) = (|m| - 1)² = min {(m - 1)², m², (m + 1)²}` for `|m| ≥ 1`, certifying `λ(±1) = 0`
   (zero universal `|m| = 1` angular gap) vs. `λ(m) ≥ 1` for `|m| ≥ 2` (`λ(±2) = 1`, `λ(±3) = 4`,
   `λ(±19) = 324`).
5. **Repaired `Q4` Azimuthal Coercive Damping Theorem (`repaired_azimuthal_coercivity_vanishing`):**
   Accounting for the backward-Leray `+1/4 E_m` bulk pumping term, if `S`-periodic `E_m ≥ 0`
   satisfies `(ν - α) M_m + (ν (|m| - 1)² - Λ) H_m ≥ (1/4 + δ) E_m` (`δ > 0`), then `E_m(s) = 0`
   for all `s ∈ [0, S]`.
6. **Astra Intermittent Temporal-Burst Counterexample (`astra_intermittent_burst_counterexample`):**
   The `C¹` compactly supported pulse `burstPulse s = 32 s² (1 - s)²` on `[0, 1]` and `0` on
   `[1, S]` (`S ≥ 2`) has period mean `16 / (15 S)` and mean-square derivative `2048 / (105 S) → 0`
   as `S → ∞`, yet peak deviation `burstPulse (1/2) - mean ≥ 22/15 > 1` for all `S ≥ 2`—proving
   that naive `S → ∞` or `(1/S) ∫ |∂_s W|² → 0` does NOT force stationarity.
7. **Sharp `√S · ‖g'‖_{L²(0,S)}` Uniform Stationarity Criterion
   (`uniform_stationarity_of_sqrt_period_l2_deriv`):**
   For every `C¹` function `g : ℝ → ℝ` on `[0, S]` (`S > 0`) with mean `gBar = (1/S) ∫_0^S g`,
   `(g s - gBar)² ≤ S * ∫_0^S (g' τ)² dτ` for all `s ∈ [0, S]`.
8. **Scale-Critical Weighted Packet Recurrence & Duhamel-Refill Lower Bound
   (`weighted_packet_recurrence_telescope_and_refill_bound`):**
   For `E(n+1) ≤ ρ E(n) + η(n)` (`0 ≤ ρ < 1`, `E, η ≥ 0`), proves both the geometric partial-sum
   telescope `(1 - ρ) ∑_{n < N} E(n+1) ≤ ρ E(0) + ∑_{n < N} η(n)` and the contrapositive refill
   threshold `η_max ≥ ((1 - ρ) / 2) * c` required to sustain `E(N) ≥ c` once `ρ^N E(0) ≤ c / 2`.
-/

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-! ## 1. `O(3)`-Twisted Periodic Ball-Energy Invariance & Repaired `B_R` Energy-Flux Telescoping -/

private lemma preimage_symm_ball_eq (R : Space ≃ₗᵢ[ℝ] Space) (ρ : ℝ) :
    (R.symm : Space → Space) ⁻¹' Metric.ball (0 : Space) ρ = Metric.ball (0 : Space) ρ := by
  ext y
  simp [Metric.mem_ball, dist_zero_right]

/-- `Q5A.1`: Any `O(3)`-twisted periodic similarity profile `W (s + S) y = R (W s (R.symm y))`
    (including rigid axial rotation `∂_s W = ω G W` with `R = R_{ω S}`) has strictly `S`-periodic
    local `L²(B_ρ(0))` energy on every ball `B_ρ(0)`. -/
theorem so3_twisted_ball_energy_periodic
    (W : ℝ → Space → Space) (R : Space ≃ₗᵢ[ℝ] Space) (S ρ : ℝ)
    (htwist : ∀ s y, W (s + S) y = R (W s (R.symm y))) (s : ℝ) :
    (∫⁻ y in Metric.ball (0 : Space) ρ, ENNReal.ofReal (‖W (s + S) y‖ ^ 2)) =
      (∫⁻ y in Metric.ball (0 : Space) ρ, ENNReal.ofReal (‖W s y‖ ^ 2)) := by
  have hcongr : ∀ y : Space,
      ENNReal.ofReal (‖W (s + S) y‖ ^ 2) = ENNReal.ofReal (‖W s (R.symm y)‖ ^ 2) := by
    intro y
    rw [htwist s y, R.norm_map]
  simp_rw [hcongr]
  have hmp : MeasurePreserving (R.symm : Space → Space)
      (volume.restrict (Metric.ball (0 : Space) ρ))
      (volume.restrict (Metric.ball (0 : Space) ρ)) := by
    have h1 := (R.symm.measurePreserving).restrict_preimage
      (s := Metric.ball (0 : Space) ρ) Metric.isOpen_ball.measurableSet
    rwa [preimage_symm_ball_eq R ρ] at h1
  have hemb : MeasurableEmbedding (R.symm : Space → Space) :=
    R.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  exact hmp.lintegral_comp_emb hemb (fun y : Space => ENNReal.ofReal (‖W s y‖ ^ 2))

/-- `Q5A.2` (`T2` Repaired): Exact period-averaged backward-Leray local ball energy balance.
    When `1/2 E'(s) + ν D_R(s) - 1/4 E(s) = Φ_R(s)` on `[0, S]` with `E(S) = E(0)`, periodicity
    annihilates `E'` for *every* `S > 0`, yielding `∫_0^S (ν D_R - 1/4 E) = ∫_0^S Φ_R`. -/
theorem periodic_leray_ball_energy_flux_balance
    (E E' D_R Φ_R : ℝ → ℝ) (ν S : ℝ)
    (hS : 0 ≤ S) (hper : E S = E 0)
    (hderiv : ∀ s ∈ Set.uIcc 0 S, HasDerivAt E (E' s) s)
    (hE'_int : IntervalIntegrable E' volume 0 S)
    (hE_int : IntervalIntegrable E volume 0 S)
    (hD_int : IntervalIntegrable D_R volume 0 S)
    (hΦ_int : IntervalIntegrable Φ_R volume 0 S)
    (hbal : ∀ s ∈ Set.Icc 0 S, (1 / 2 : ℝ) * E' s + ν * D_R s - (1 / 4 : ℝ) * E s = Φ_R s) :
    (∫ s in (0 : ℝ)..S, (ν * D_R s - (1 / 4 : ℝ) * E s)) = (∫ s in (0 : ℝ)..S, Φ_R s) := by
  have hftc : (∫ s in (0 : ℝ)..S, E' s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hE'_int, hper, sub_self]
  have hcongr : ∫ s in (0 : ℝ)..S, Φ_R s =
      ∫ s in (0 : ℝ)..S, ((1 / 2 : ℝ) * E' s + (ν * D_R s - (1 / 4 : ℝ) * E s)) := by
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le hS] at hs
    linarith [hbal s hs]
  have hnet_int : IntervalIntegrable (fun s => ν * D_R s - (1 / 4 : ℝ) * E s) volume 0 S :=
    (hD_int.const_mul ν).sub (hE_int.const_mul (1 / 4 : ℝ))
  rw [hcongr, intervalIntegral.integral_add (hE'_int.const_mul (1 / 2 : ℝ)) hnet_int,
    intervalIntegral.integral_const_mul, hftc, mul_zero, zero_add]

/-- `Q5A.3` (`T2` Tsai–NRS Bernoulli Head Obstruction):
    In `-ν ΔΠ + ⟪b, ∇Π⟫ = -ν ‖ω‖² - ⟪b, W_s⟫` (`b = W + 1/2 y`), at any interior critical point
    with `∇Π = 0` and `-ν ΔΠ ≥ 0` (necessary at any smooth interior local maximum of `Π`),
    `ν ‖ω‖² ≤ ‖b‖ * ‖W_s‖`; hence `‖b‖ * ‖W_s‖ < ν ‖ω‖²` strictly rules out interior maxima! -/
theorem bernoulli_interior_max_requires_temporal_acceleration
    (b gradPi omega Ws : Space) (nu lapPi : ℝ)
    (heq : -nu * lapPi + inner ℝ b gradPi = -nu * ‖omega‖ ^ 2 - inner ℝ b Ws)
    (hcrit : gradPi = 0)
    (hmax_lap : 0 ≤ -nu * lapPi) :
    nu * ‖omega‖ ^ 2 ≤ ‖b‖ * ‖Ws‖ := by
  rw [hcrit, inner_zero_right, add_zero] at heq
  have hle1 : nu * ‖omega‖ ^ 2 ≤ -inner ℝ b Ws := by linarith
  have hcs : -inner ℝ b Ws ≤ ‖b‖ * ‖Ws‖ := by
    have h1 : |-inner ℝ b Ws| ≤ ‖b‖ * ‖Ws‖ := by
      rw [abs_neg]
      exact abs_real_inner_le_norm b Ws
    exact (le_abs_self _).trans h1
  exact hle1.trans hcs

/-! ## 2. Spin-1 Vector Azimuthal Spectrum & Repaired `Q4` Azimuthal Coercive Damping -/

/-- Effective cylindrical spin-1 vector angular Dirichlet weight `λ(m) = (|m| - 1)²`. -/
def spin1AzimuthalGap (m : ℤ) : ℤ := (|m| - 1) ^ 2

/-- `Q4.1` (`T1` Spin-1 Gap Spectrum):
    For `|m| ≥ 1`, `spin1AzimuthalGap m` equals the minimum of `(m - 1)²`, `m²`, and `(m + 1)²`;
    it vanishes at `m = ±1` and satisfies `1 ≤ spin1AzimuthalGap m` for all `|m| ≥ 2`
    (with `λ(2) = 1`, `λ(3) = 4`, `λ(19) = 324`). -/
theorem vector_spin1_azimuthal_gap_spectrum :
    (spin1AzimuthalGap 1 = 0 ∧ spin1AzimuthalGap (-1) = 0) ∧
    (spin1AzimuthalGap 2 = 1 ∧ spin1AzimuthalGap 3 = 4 ∧ spin1AzimuthalGap 19 = 324) ∧
    (∀ m : ℤ, 1 ≤ |m| →
      spin1AzimuthalGap m ≤ (m - 1) ^ 2 ∧
      spin1AzimuthalGap m ≤ m ^ 2 ∧
      spin1AzimuthalGap m ≤ (m + 1) ^ 2) ∧
    (∀ m : ℤ, 2 ≤ |m| → 1 ≤ spin1AzimuthalGap m) := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro m hm
    unfold spin1AzimuthalGap
    rcases le_or_gt 0 m with h0 | h0
    · rw [abs_of_nonneg h0]
      have hm1 : 1 ≤ m := by rwa [abs_of_nonneg h0] at hm
      refine ⟨le_rfl, ?_, ?_⟩ <;> nlinarith
    · rw [abs_of_neg h0]
      have hm1 : m ≤ -1 := by
        have : 1 ≤ -m := by rwa [abs_of_neg h0] at hm
        linarith
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · intro m hm
    unfold spin1AzimuthalGap
    have h1 : 1 ≤ |m| - 1 := by linarith
    nlinarith

/-- `Q4.2` (`T1` Repaired with `+1/4 E_m` Bulk Drift):
    If an `S`-periodic non-axisymmetric modal energy `E_m ≥ 0` (`S > 0`, `E_m(S) = E_m(0)`)
    satisfies the backward-Leray modal inequality with `+1/4 E_m` linear pumping and the repaired
    coercivity bound `(ν - α) M_m + (ν (|m| - 1)² - Λ) H_m ≥ (1/4 + δ) E_m` (`δ > 0`),
    then `E_m(s) = 0` identically for every `s ∈ [0, S]`. -/
theorem repaired_azimuthal_coercivity_vanishing
    (Em Em' Mm Hm : ℝ → ℝ) (nu alpha Lambda delta S : ℝ) (m : ℤ)
    (hS : 0 < S) (hdelta : 0 < delta) (hper : Em S = Em 0)
    (hEm_cont : ContinuousOn Em (Set.Icc 0 S))
    (hEm_nonneg : ∀ s ∈ Set.Icc 0 S, 0 ≤ Em s)
    (hderiv : ∀ s ∈ Set.uIcc 0 S, HasDerivAt Em (Em' s) s)
    (hEm'_int : IntervalIntegrable Em' volume 0 S)
    (hEm_int : IntervalIntegrable Em volume 0 S)
    (hpde : ∀ s ∈ Set.Icc 0 S,
      (1 / 2 : ℝ) * Em' s + nu * (Mm s + (spin1AzimuthalGap m : ℝ) * Hm s) ≤
        (1 / 4 : ℝ) * Em s + alpha * Mm s + Lambda * Hm s)
    (hcoercive : ∀ s ∈ Set.Icc 0 S,
      ((1 / 4 : ℝ) + delta) * Em s ≤
        (nu - alpha) * Mm s + (nu * (spin1AzimuthalGap m : ℝ) - Lambda) * Hm s) :
    ∀ s ∈ Set.Icc 0 S, Em s = 0 := by
  have hpt : ∀ s ∈ Set.Icc 0 S, delta * Em s ≤ -(1 / 2 : ℝ) * Em' s := by
    intro s hs
    have h1 := hpde s hs
    have h2 := hcoercive s hs
    linarith
  have hint_le : ∫ s in (0 : ℝ)..S, (delta * Em s) ≤ ∫ s in (0 : ℝ)..S, (-(1 / 2 : ℝ) * Em' s) := by
    refine intervalIntegral.integral_mono_on hS.le (hEm_int.const_mul delta)
      (hEm'_int.const_mul (-(1 / 2 : ℝ))) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hEm'_int, hper, sub_self, mul_zero] at hint_le
  have hint_ge : 0 ≤ ∫ s in (0 : ℝ)..S, Em s :=
    intervalIntegral.integral_nonneg hS.le hEm_nonneg
  have hint_zero : ∫ s in (0 : ℝ)..S, Em s = 0 := by
    have hle0 : ∫ s in (0 : ℝ)..S, Em s ≤ 0 := by nlinarith
    linarith
  -- Deduce pointwise vanishing on `[0, S]` from continuity, nonnegativity, and zero integral.
  intro s₀ hs₀
  by_contra hne
  have hpos₀ : 0 < Em s₀ := lt_of_le_of_ne (hEm_nonneg s₀ hs₀) (Ne.symm hne)
  have hnhds : ∀ᶠ s in 𝓝[Set.Icc 0 S] s₀, Em s₀ / 2 < Em s :=
    (hEm_cont s₀ hs₀).eventually (Ioi_mem_nhds (half_lt_self hpos₀))
  rw [eventually_nhdsWithin_iff] at hnhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  let a : ℝ := max 0 (s₀ - ε / 2)
  let b : ℝ := min S (s₀ + ε / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hbS : b ≤ S := min_le_left _ _
  have hab : a < b := by
    rcases hs₀ with ⟨hs0_ge, hs0_le⟩
    dsimp [a, b]
    apply max_lt <;> apply lt_min <;> linarith
  have hsub_lower : ∀ s ∈ Set.Icc a b, Em s₀ / 2 ≤ Em s := by
    intro s hs
    have hsIcc : s ∈ Set.Icc 0 S := ⟨ha0.trans hs.1, hs.2.trans hbS⟩
    have hdist : dist s s₀ < ε := by
      rw [Real.dist_eq, abs_lt]
      have h1 : s₀ - ε / 2 ≤ a := le_max_right _ _
      have h2 : b ≤ s₀ + ε / 2 := min_le_right _ _
      constructor <;> linarith [hs.1, hs.2]
    exact (hball hdist hsIcc).le
  have hEm_ab : IntervalIntegrable Em volume a b :=
    hEm_int.mono_set (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hS.le]; exact Set.Icc_subset_Icc ha0 hbS)
  have hEm_0a : IntervalIntegrable Em volume 0 a :=
    hEm_int.mono_set (by rw [Set.uIcc_of_le ha0, Set.uIcc_of_le hS.le]; exact Set.Icc_subset_Icc le_rfl (hab.le.trans hbS))
  have hEm_bS : IntervalIntegrable Em volume b S :=
    hEm_int.mono_set (by rw [Set.uIcc_of_le hbS, Set.uIcc_of_le hS.le]; exact Set.Icc_subset_Icc (ha0.trans hab.le) le_rfl)
  have hpos_ab : (b - a) * (Em s₀ / 2) ≤ ∫ s in a..b, Em s := by
    have hconst : ∫ _ in a..b, (Em s₀ / 2) = (b - a) * (Em s₀ / 2) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hEm_ab hsub_lower
  have h0a_nn : 0 ≤ ∫ s in (0 : ℝ)..a, Em s :=
    intervalIntegral.integral_nonneg ha0 (fun s hs => hEm_nonneg s ⟨hs.1, hs.2.trans (hab.le.trans hbS)⟩)
  have hbS_nn : 0 ≤ ∫ s in b..S, Em s :=
    intervalIntegral.integral_nonneg hbS (fun s hs => hEm_nonneg s ⟨(ha0.trans hab.le).trans hs.1, hs.2⟩)
  have hsplit : (∫ s in (0 : ℝ)..S, Em s) =
      (∫ s in (0 : ℝ)..a, Em s) + (∫ s in a..b, Em s) + (∫ s in b..S, Em s) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals hEm_0a hEm_ab).symm
    have h0b : IntervalIntegrable Em volume 0 b := hEm_0a.trans hEm_ab
    have h2 := (intervalIntegral.integral_add_adjacent_intervals h0b hEm_bS).symm
    linarith
  have hstrict : 0 < (b - a) * (Em s₀ / 2) := mul_pos (sub_pos.mpr hab) (half_pos hpos₀)
  linarith

/-! ## 3. `T3` (`Q5B`): Intermittent Temporal-Burst Counterexample vs. `√S · ‖g'‖_{L²}` Stationarity -/

/-- Explicit `C¹` compactly supported pulse `burstPulse s = 32 s² (1 - s)²` on `[0, 1]` and `0`
    outside `(0, 1)`. Satisfies `burstPulse 0 = burstPulse 1 = 0` and `burstPulse (1/2) = 2`. -/
def burstPulse (s : ℝ) : ℝ :=
  if s ∈ Set.Icc (0 : ℝ) 1 then 32 * s ^ 2 * (1 - s) ^ 2 else 0

/-- Exact derivative of `burstPulse`: `64 s (1 - s) (1 - 2 s)` on `[0, 1]` and `0` outside. -/
def burstPulseDeriv (s : ℝ) : ℝ :=
  if s ∈ Set.Icc (0 : ℝ) 1 then 64 * s * (1 - s) * (1 - 2 * s) else 0

/-- `Q5B.1` (`T3` Negative Control — Astra's Temporal-Burst Trap):
    For every period `S ≥ 2`, `burstPulse` vanishes at `0` and `S` (hence extends `S`-periodically),
    its period average `(1/S) ∫_0^S burstPulse = 16 / (15 S)` and mean-square derivative
    `(1/S) ∫_0^S (burstPulseDeriv)² = 2048 / (105 S)` both decay as `O(1/S) → 0`,
    YET its peak deviation from the period mean stays `≥ 22/15 > 1` for all `S ≥ 2`! -/
theorem astra_intermittent_burst_counterexample (S : ℝ) (hS : 2 ≤ S) :
    burstPulse 0 = 0 ∧
    burstPulse S = 0 ∧
    (1 / S) * (∫ s in (0 : ℝ)..S, burstPulse s) = 16 / (15 * S) ∧
    (1 / S) * (∫ s in (0 : ℝ)..S, (burstPulseDeriv s) ^ 2) = 2048 / (105 * S) ∧
    (22 / 15 : ℝ) ≤ burstPulse (1 / 2) - (1 / S) * (∫ s in (0 : ℝ)..S, burstPulse s) := by
  have hS_pos : 0 < S := by linarith
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have h0 : burstPulse 0 = 0 := by
    unfold burstPulse
    have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    simp only [hmem, ↓reduceIte]
    norm_num
  have hS0 : burstPulse S = 0 := by
    unfold burstPulse
    have hnot : S ∉ Set.Icc (0 : ℝ) 1 := by
      rintro ⟨_, hle1⟩
      linarith
    simp only [hnot, ↓reduceIte]
  -- Evaluate `∫_0^1 burstPulse` and `∫_1^S burstPulse`
  have hint_p01 : (∫ s in (0 : ℝ)..1, burstPulse s) = 16 / 15 := by
    have hcongr : ∫ s in (0 : ℝ)..1, burstPulse s =
        ∫ s in (0 : ℝ)..1, (32 * s ^ 2 - 64 * s ^ 3 + 32 * s ^ 4) := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [Set.uIcc_of_le zero_le_one] at hs
      unfold burstPulse
      simp only [hs, ↓reduceIte]
      ring
    rw [hcongr]
    let F : ℝ → ℝ := fun s => (32 / 3 : ℝ) * s ^ 3 - 16 * s ^ 4 + (32 / 5 : ℝ) * s ^ 5
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (32 * s ^ 2 - 64 * s ^ 3 + 32 * s ^ 4) s := by
      intro s _
      dsimp [F]
      convert (((hasDerivAt_pow 3 s).const_mul (32 / 3 : ℝ)).sub
        ((hasDerivAt_pow 4 s).const_mul 16)).add
        ((hasDerivAt_pow 5 s).const_mul (32 / 5 : ℝ)) using 1
      ring
    have hcont : Continuous (fun s : ℝ => 32 * s ^ 2 - 64 * s ^ 3 + 32 * s ^ 4) := by continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 1)]
    dsimp [F]
    norm_num
  have hint_p1S : (∫ s in (1 : ℝ)..S, burstPulse s) = 0 := by
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (1 : ℝ) S → burstPulse s = 0 := by
      refine Eventually.of_forall (fun s hs => ?_)
      rw [Set.uIoc_of_le (by linarith)] at hs
      unfold burstPulse
      have hnot : s ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [hs.1, h.2]
      simp only [hnot, ↓reduceIte]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hint_p0S : (∫ s in (0 : ℝ)..S, burstPulse s) = 16 / 15 := by
    have hi01 : IntervalIntegrable burstPulse volume 0 1 := by
      have hc : ContinuousOn (fun s : ℝ => 32 * s ^ 2 * (1 - s) ^ 2) (Set.uIcc 0 1) :=
        (by continuity : Continuous _).continuousOn
      refine hc.intervalIntegrable.congr (fun s hs => ?_)
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hmem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      unfold burstPulse
      simp only [hmem, ↓reduceIte]
    have hi1S : IntervalIntegrable burstPulse volume 1 S := by
      have hzero_int : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 1 S :=
        intervalIntegrable_const
      refine hzero_int.congr (fun s hs => ?_)
      rw [Set.uIoc_of_le (by linarith)] at hs
      unfold burstPulse
      have hnot : s ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [hs.1, h.2]
      simp only [hnot, ↓reduceIte]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi01 hi1S, hint_p01, hint_p1S, add_zero]
  -- Evaluate `∫_0^S (burstPulseDeriv s)²`
  have hint_d01 : (∫ s in (0 : ℝ)..1, (burstPulseDeriv s) ^ 2) = 2048 / 105 := by
    have hcongr : ∫ s in (0 : ℝ)..1, (burstPulseDeriv s) ^ 2 =
        ∫ s in (0 : ℝ)..1,
          (4096 * s ^ 2 - 24576 * s ^ 3 + 53248 * s ^ 4 - 49152 * s ^ 5 + 16384 * s ^ 6) := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [Set.uIcc_of_le zero_le_one] at hs
      unfold burstPulseDeriv
      simp only [hs, ↓reduceIte]
      ring
    rw [hcongr]
    let G : ℝ → ℝ := fun s =>
      (4096 / 3 : ℝ) * s ^ 3 - 6144 * s ^ 4 + (53248 / 5 : ℝ) * s ^ 5
        - 8192 * s ^ 6 + (16384 / 7 : ℝ) * s ^ 7
    have hG : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G
        (4096 * s ^ 2 - 24576 * s ^ 3 + 53248 * s ^ 4 - 49152 * s ^ 5 + 16384 * s ^ 6) s := by
      intro s _
      dsimp [G]
      convert (((((hasDerivAt_pow 3 s).const_mul (4096 / 3 : ℝ)).sub
        ((hasDerivAt_pow 4 s).const_mul 6144)).add
        ((hasDerivAt_pow 5 s).const_mul (53248 / 5 : ℝ))).sub
        ((hasDerivAt_pow 6 s).const_mul 8192)).add
        ((hasDerivAt_pow 7 s).const_mul (16384 / 7 : ℝ)) using 1
      ring
    have hcont : Continuous (fun s : ℝ =>
        4096 * s ^ 2 - 24576 * s ^ 3 + 53248 * s ^ 4 - 49152 * s ^ 5 + 16384 * s ^ 6) := by
      continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 1)]
    dsimp [G]
    norm_num
  have hint_d1S : (∫ s in (1 : ℝ)..S, (burstPulseDeriv s) ^ 2) = 0 := by
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (1 : ℝ) S → (burstPulseDeriv s) ^ 2 = 0 := by
      refine Eventually.of_forall (fun s hs => ?_)
      rw [Set.uIoc_of_le (by linarith)] at hs
      unfold burstPulseDeriv
      have hnot : s ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [hs.1, h.2]
      simp only [hnot, ↓reduceIte]
      norm_num
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hint_d0S : (∫ s in (0 : ℝ)..S, (burstPulseDeriv s) ^ 2) = 2048 / 105 := by
    have hi01 : IntervalIntegrable (fun s => (burstPulseDeriv s) ^ 2) volume 0 1 := by
      have hc : ContinuousOn (fun s : ℝ => (64 * s * (1 - s) * (1 - 2 * s)) ^ 2) (Set.uIcc 0 1) :=
        (by continuity : Continuous _).continuousOn
      refine hc.intervalIntegrable.congr (fun s hs => ?_)
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hmem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      unfold burstPulseDeriv
      simp only [hmem, ↓reduceIte]
    have hi1S : IntervalIntegrable (fun s => (burstPulseDeriv s) ^ 2) volume 1 S := by
      have hzero_int : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 1 S :=
        intervalIntegrable_const
      refine hzero_int.congr (fun s hs => ?_)
      rw [Set.uIoc_of_le (by linarith)] at hs
      unfold burstPulseDeriv
      have hnot : s ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [hs.1, h.2]
      simp only [hnot, ↓reduceIte]
      norm_num
    rw [← intervalIntegral.integral_add_adjacent_intervals hi01 hi1S, hint_d01, hint_d1S, add_zero]
  have hpeak : burstPulse (1 / 2) = 2 := by
    unfold burstPulse
    have hmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    simp only [hmem, ↓reduceIte]
    norm_num
  refine ⟨h0, hS0, ?_, ?_, ?_⟩
  · rw [hint_p0S]; ring
  · rw [hint_d0S]; ring
  · rw [hpeak, hint_p0S]
    have hinv : (1 / S) * (16 / 15) ≤ (1 / 2 : ℝ) * (16 / 15) := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      rw [one_div_le_one_div hS_pos zero_lt_two]
      exact hS
    linarith

/-- Elementary Cauchy–Schwarz on `[a, b]` (`a ≤ b`) proved via square-completion `(f - I / (b-a))² ≥ 0`. -/
private lemma sq_intervalIntegral_le (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Set.Icc a b)) :
    (∫ τ in a..b, f τ) ^ 2 ≤ (b - a) * (∫ τ in a..b, (f τ) ^ 2) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · set L : ℝ := b - a
    have hL : 0 < L := sub_pos.mpr hlt
    set I : ℝ := ∫ τ in a..b, f τ
    set c : ℝ := I / L
    have hf_int : IntervalIntegrable f volume a b :=
      (hf_cont.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
    have hf2_int : IntervalIntegrable (fun τ => (f τ) ^ 2) volume a b :=
      ((hf_cont.pow 2).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
    have hnn : 0 ≤ ∫ τ in a..b, (f τ - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun τ _ => sq_nonneg _)
    have hexpand : (∫ τ in a..b, (f τ - c) ^ 2) =
        (∫ τ in a..b, (f τ) ^ 2) - 2 * c * I + c ^ 2 * L := by
      have hcongr : (fun τ => (f τ - c) ^ 2) =
          (fun τ => ((f τ) ^ 2 - 2 * c * f τ) + c ^ 2) := by
        ext τ; ring
      rw [hcongr,
        intervalIntegral.integral_add (hf2_int.sub (hf_int.const_mul (2 * c))) intervalIntegrable_const,
        intervalIntegral.integral_sub hf2_int (hf_int.const_mul (2 * c)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      dsimp [I, L]
      ring
    rw [hexpand] at hnn
    have hmul : 0 ≤ L * ((∫ τ in a..b, (f τ) ^ 2) - 2 * c * I + c ^ 2 * L) :=
      mul_nonneg hL.le hnn
    have hsimp : L * ((∫ τ in a..b, (f τ) ^ 2) - 2 * c * I + c ^ 2 * L) =
        L * (∫ τ in a..b, (f τ) ^ 2) - I ^ 2 := by
      dsimp [c]
      field_simp [hL.ne']
      ring
    linarith

/-- `Q5B.2` (`T3` Positive Criterion):
    For any `C¹` profile component `g : ℝ → ℝ` on `[0, S]` (`S > 0`) with period mean
    `gBar = (1 / S) ∫_0^S g(u) du`, every `s ∈ [0, S]` satisfies
    `(g(s) - gBar)² ≤ S * ∫_0^S (g'(τ))² dτ` (`|g(s) - gBar| ≤ √S · ‖g'‖_{L²(0,S)}`). -/
theorem uniform_stationarity_of_sqrt_period_l2_deriv
    (g g' : ℝ → ℝ) (S : ℝ) (hS : 0 < S)
    (hg_cont : ContinuousOn g (Set.Icc 0 S))
    (hg'_cont : ContinuousOn g' (Set.Icc 0 S))
    (hderiv : ∀ τ ∈ Set.Icc 0 S, HasDerivAt g (g' τ) τ) :
    ∀ s ∈ Set.Icc 0 S,
      (g s - (1 / S) * (∫ u in (0 : ℝ)..S, g u)) ^ 2 ≤
        S * (∫ τ in (0 : ℝ)..S, (g' τ) ^ 2) := by
  intro s hs
  set J : ℝ := ∫ τ in (0 : ℝ)..S, (g' τ) ^ 2
  have hg'_int0S : IntervalIntegrable (fun τ => (g' τ) ^ 2) volume 0 S :=
    ((hg'_cont.pow 2).mono (by rw [Set.uIcc_of_le hS.le])).intervalIntegrable
  -- Pairwise oscillation bound `(g s - g u)² ≤ S * J` for all `u ∈ [0, S]`.
  have hpair : ∀ u ∈ Set.Icc 0 S, (g s - g u) ^ 2 ≤ S * J := by
    intro u hu
    rcases le_total u s with hus | hsu
    · have hsub : Set.Icc u s ⊆ Set.Icc 0 S := fun τ hτ => ⟨hu.1.trans hτ.1, hτ.2.trans hs.2⟩
      have hd : ∀ τ ∈ Set.uIcc u s, HasDerivAt g (g' τ) τ := by
        rw [Set.uIcc_of_le hus]; exact fun τ hτ => hderiv τ (hsub hτ)
      have hi : IntervalIntegrable g' volume u s :=
        ((hg'_cont.mono hsub).mono (by rw [Set.uIcc_of_le hus])).intervalIntegrable
      have hftc : g s - g u = ∫ τ in u..s, g' τ :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi).symm
      rw [hftc]
      have hcs := sq_intervalIntegral_le g' hus (hg'_cont.mono hsub)
      have hleJ : (∫ τ in u..s, (g' τ) ^ 2) ≤ J := by
        have hi0u : IntervalIntegrable (fun τ => (g' τ) ^ 2) volume 0 u :=
          hg'_int0S.mono_set (by rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le hS.le]; exact Set.Icc_subset_Icc le_rfl hu.2)
        have hius : IntervalIntegrable (fun τ => (g' τ) ^ 2) volume u s :=
          hg'_int0S.mono_set (by rw [Set.uIcc_of_le hus, Set.uIcc_of_le hS.le]; exact Set.Icc_subset_Icc hu.1 hs.2)
        have hisS : IntervalIntegrable (fun τ => (g' τ) ^ 2) volume s S :=
          hg'_int0S.mono_set (by rw [Set.uIcc_of_le hs.2, Set.uIcc_of_le hS.le]; exact Set.Icc_subset_Icc hs.1 le_rfl)
        have h0u_nn : 0 ≤ ∫ τ in (0 : ℝ)..u, (g' τ) ^ 2 :=
          intervalIntegral.integral_nonneg hu.1 (fun _ _ => sq_nonneg _)
        have hsS_nn : 0 ≤ ∫ τ in s..S, (g' τ) ^ 2 :=
          intervalIntegral.integral_nonneg hs.2 (fun _ _ => sq_nonneg _)
        have hsplit : J = (∫ τ in (0 : ℝ)..u, (g' τ) ^ 2) + (∫ τ in u..s, (g' τ) ^ 2) +
            (∫ τ in s..S, (g' τ) ^ 2) := by
          dsimp [J]
          have h1 := (intervalIntegral.integral_add_adjacent_intervals hi0u hius).symm
          have h2 := (intervalIntegral.integral_add_adjacent_intervals (hi0u.trans hius) hisS).symm
          linarith
        linarith
      have hsu_le : s - u ≤ S := by linarith [hu.1, hs.2]
      have hJ_nn : 0 ≤ ∫ τ in u..s, (g' τ) ^ 2 :=
        intervalIntegral.integral_nonneg hus (fun _ _ => sq_nonneg _)
      calc (∫ τ in u..s, g' τ) ^ 2 ≤ (s - u) * (∫ τ in u..s, (g' τ) ^ 2) := hcs
        _ ≤ S * (∫ τ in u..s, (g' τ) ^ 2) := mul_le_mul_of_nonneg_right hsu_le hJ_nn
        _ ≤ S * J := mul_le_mul_of_nonneg_left hleJ hS.le
    · have hsub : Set.Icc s u ⊆ Set.Icc 0 S := fun τ hτ => ⟨hs.1.trans hτ.1, hτ.2.trans hu.2⟩
      have hd : ∀ τ ∈ Set.uIcc s u, HasDerivAt g (g' τ) τ := by
        rw [Set.uIcc_of_le hsu]; exact fun τ hτ => hderiv τ (hsub hτ)
      have hi : IntervalIntegrable g' volume s u :=
        ((hg'_cont.mono hsub).mono (by rw [Set.uIcc_of_le hsu])).intervalIntegrable
      have hftc : g u - g s = ∫ τ in s..u, g' τ :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi).symm
      have hneg_sq : (g s - g u) ^ 2 = (g u - g s) ^ 2 := by ring
      rw [hneg_sq, hftc]
      have hcs := sq_intervalIntegral_le g' hsu (hg'_cont.mono hsub)
      have hleJ : (∫ τ in s..u, (g' τ) ^ 2) ≤ J := by
        have hi0s : IntervalIntegrable (fun τ => (g' τ) ^ 2) volume 0 s :=
          hg'_int0S.mono_set (by rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le hS.le]; exact Set.Icc_subset_Icc le_rfl hs.2)
        have hisu : IntervalIntegrable (fun τ => (g' τ) ^ 2) volume s u :=
          hg'_int0S.mono_set (by rw [Set.uIcc_of_le hsu, Set.uIcc_of_le hS.le]; exact Set.Icc_subset_Icc hs.1 hu.2)
        have hiuS : IntervalIntegrable (fun τ => (g' τ) ^ 2) volume u S :=
          hg'_int0S.mono_set (by rw [Set.uIcc_of_le hu.2, Set.uIcc_of_le hS.le]; exact Set.Icc_subset_Icc hu.1 le_rfl)
        have h0s_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, (g' τ) ^ 2 :=
          intervalIntegral.integral_nonneg hs.1 (fun _ _ => sq_nonneg _)
        have huS_nn : 0 ≤ ∫ τ in u..S, (g' τ) ^ 2 :=
          intervalIntegral.integral_nonneg hu.2 (fun _ _ => sq_nonneg _)
        have hsplit : J = (∫ τ in (0 : ℝ)..s, (g' τ) ^ 2) + (∫ τ in s..u, (g' τ) ^ 2) +
            (∫ τ in u..S, (g' τ) ^ 2) := by
          dsimp [J]
          have h1 := (intervalIntegral.integral_add_adjacent_intervals hi0s hisu).symm
          have h2 := (intervalIntegral.integral_add_adjacent_intervals (hi0s.trans hisu) hiuS).symm
          linarith
        linarith
      have hus_le : u - s ≤ S := by linarith [hs.1, hu.2]
      have hJ_nn : 0 ≤ ∫ τ in s..u, (g' τ) ^ 2 :=
        intervalIntegral.integral_nonneg hsu (fun _ _ => sq_nonneg _)
      calc (∫ τ in s..u, g' τ) ^ 2 ≤ (u - s) * (∫ τ in s..u, (g' τ) ^ 2) := hcs
        _ ≤ S * (∫ τ in s..u, (g' τ) ^ 2) := mul_le_mul_of_nonneg_right hus_le hJ_nn
        _ ≤ S * J := mul_le_mul_of_nonneg_left hleJ hS.le
  -- Average `g(s) - g(u)` over `u ∈ [0, S]`.
  have hg_int : IntervalIntegrable g volume 0 S :=
    (hg_cont.mono (by rw [Set.uIcc_of_le hS.le])).intervalIntegrable
  have hdiff_cont : ContinuousOn (fun u => g s - g u) (Set.Icc 0 S) :=
    continuousOn_const.sub hg_cont
  have hmean_eq : g s - (1 / S) * (∫ u in (0 : ℝ)..S, g u) =
      (1 / S) * (∫ u in (0 : ℝ)..S, (g s - g u)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hg_int,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hS.ne']
    ring
  rw [hmean_eq, mul_pow]
  have hcs_outer := sq_intervalIntegral_le (fun u => g s - g u) hS.le hdiff_cont
  rw [sub_zero] at hcs_outer
  have hdiff2_int : IntervalIntegrable (fun u => (g s - g u) ^ 2) volume 0 S :=
    ((hdiff_cont.pow 2).mono (by rw [Set.uIcc_of_le hS.le])).intervalIntegrable
  have hint_pair : (∫ u in (0 : ℝ)..S, (g s - g u) ^ 2) ≤ S * (S * J) := by
    have hc : ∫ _ in (0 : ℝ)..S, (S * J) = S * (S * J) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc]
    exact intervalIntegral.integral_mono_on hS.le hdiff2_int intervalIntegrable_const hpair
  have h2 : (∫ u in (0 : ℝ)..S, (g s - g u)) ^ 2 ≤ S * (S * (S * J)) :=
    hcs_outer.trans (mul_le_mul_of_nonneg_left hint_pair hS.le)
  calc (1 / S) ^ 2 * (∫ u in (0 : ℝ)..S, (g s - g u)) ^ 2
      ≤ (1 / S) ^ 2 * (S * (S * (S * J))) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = S * J := by field_simp [hS.ne']

/-! ## 4. `T4` (Stage 3B / `Q8`): Scale-Critical Weighted Packet Recurrence & Refill Lower Bound -/

/-- `Q8` (`T4` Stage 3B Recurrence Bridge):
    For any non-negative scale-critical weighted packet sequence `E(n+1) ≤ ρ E(n) + η(n)` with
    contraction factor `0 ≤ ρ < 1` (e.g. once super-exponential viscous ratio `Σ_n / (ν k_n²) ≤ ρ`),
    proves:
    (1) Partial-sum summability telescope: `(1 - ρ) ∑_{n < N} E(n+1) ≤ ρ E(0) + ∑_{n < N} η(n)`, and
    (2) Necessary Duhamel-refill lower bound: if `η(n) ≤ η_max` for all `n < N`, `ρ^N E(0) ≤ c / 2`,
        and `c ≤ E(N)`, then `((1 - ρ) / 2) * c ≤ η_max`. -/
theorem weighted_packet_recurrence_telescope_and_refill_bound
    (E eta : ℕ → ℝ) (rho : ℝ)
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hE_nn : ∀ n, 0 ≤ E n)
    (hrec : ∀ n, E (n + 1) ≤ rho * E n + eta n) :
    (∀ N : ℕ,
      (1 - rho) * (∑ n ∈ Finset.range N, E (n + 1)) ≤
        rho * E 0 + (∑ n ∈ Finset.range N, eta n)) ∧
    (∀ (N : ℕ) (etaMax c : ℝ),
      0 < c →
      (∀ n < N, eta n ≤ etaMax) →
      rho ^ N * E 0 ≤ c / 2 →
      c ≤ E N →
      ((1 - rho) / 2) * c ≤ etaMax) := by
  refine ⟨?_, ?_⟩
  · intro N
    suffices hstrong :
        (1 - rho) * (∑ n ∈ Finset.range N, E (n + 1)) + rho * E N ≤
          rho * E 0 + (∑ n ∈ Finset.range N, eta n) by
      linarith [mul_nonneg hrho0 (hE_nn N)]
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hk := hrec k
      nlinarith
  · intro N etaMax c hc_pos heta htrans hc
    have hgeom : ∀ k ≤ N, (1 - rho) * E k ≤ (1 - rho) * (rho ^ k * E 0) + (1 - rho ^ k) * etaMax := by
      intro k hk
      induction k with
      | zero => simp
      | succ m ihm =>
        have hm_lt : m < N := Nat.lt_of_succ_le hk
        have hm_le : m ≤ N := hm_lt.le
        have h1 := ihm hm_le
        have h2 := hrec m
        have h3 := heta m hm_lt
        have hsub : 0 < 1 - rho := by linarith
        have hmul2 : (1 - rho) * E (m + 1) ≤ (1 - rho) * (rho * E m + etaMax) :=
          mul_le_mul_of_nonneg_left (by linarith) hsub.le
        have hmul1 : rho * ((1 - rho) * E m) ≤
            rho * ((1 - rho) * (rho ^ m * E 0) + (1 - rho ^ m) * etaMax) :=
          mul_le_mul_of_nonneg_left h1 hrho0
        have hpow : rho ^ (m + 1) = rho * rho ^ m := pow_succ' rho m
        rw [hpow]
        nlinarith
    have hN := hgeom N le_rfl
    have hrhoN_nn : 0 ≤ rho ^ N := pow_nonneg hrho0 N
    have hsub_pos : 0 < 1 - rho := by linarith
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · simp only [pow_zero, one_mul] at htrans
      linarith
    · have hrhoN_lt1 : rho ^ N < 1 := pow_lt_one₀ hrho0 hrho1 hN_pos.ne'
      have h1sub_pos : 0 < 1 - rho ^ N := by linarith
      have h1sub_le1 : 1 - rho ^ N ≤ 1 := by linarith
      have hgap : (1 - rho) * (c / 2) ≤ (1 - rho ^ N) * etaMax := by nlinarith
      have heta_pos : 0 < etaMax := by
        have hpos_lhs : 0 < (1 - rho) * (c / 2) := mul_pos hsub_pos (half_pos hc_pos)
        exact pos_of_mul_pos_right (hpos_lhs.trans_le hgap) h1sub_pos.le
      have hup : (1 - rho ^ N) * etaMax ≤ 1 * etaMax :=
        mul_le_mul_of_nonneg_right h1sub_le1 heta_pos.le
      linarith

end ClusterBDSSObstruction
