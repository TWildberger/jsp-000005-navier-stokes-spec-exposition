import Breakdown.CertCell.StatementDefs

open scoped ContDiff ENNReal
open MeasureTheory Breakdown Breakdown.CertCell

noncomputable section

namespace Breakdown.CellLayerSystem

/-- Exact 128-bit (`2^128`) dyadic interval `[lo, hi]` interpreted directly over `ℝ`. -/
structure Dyadic128Iv where
  lo : ℤ
  hi : ℤ

def Dyadic128Iv.memReal (x : ℝ) (I : Dyadic128Iv) : Prop :=
  (I.lo : ℝ) / ((2 : ℝ) ^ (128 : ℕ)) ≤ x ∧ x ≤ (I.hi : ℝ) / ((2 : ℝ) ^ (128 : ℕ))

/-- Soundness of scaled integer enclosure `I.lo ≤ x * 2^128 ≤ I.hi` over Mathlib's `ℝ`. -/
theorem dyadic128_mem_real_of_scaled (x : ℝ) (I : Dyadic128Iv)
    (hLo : (I.lo : ℝ) ≤ x * ((2 : ℝ) ^ (128 : ℕ)))
    (hHi : x * ((2 : ℝ) ^ (128 : ℕ)) ≤ (I.hi : ℝ)) :
    I.memReal x := by
  have hScalePos : (0 : ℝ) < (2 : ℝ) ^ (128 : ℕ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hScalePos]; linarith
  · rw [le_div_iff₀ hScalePos]; linarith

/-- Fourth-power root-clearing identity on Alpöge–Buckmaster's literal `Breakdown.supBoundFactor`:
    `(supBoundFactor w₀)^4 = 1 / (16 * π^2 * w₀)` for `0 < w₀`, eliminating transcendental
    external FLINT/Arb square-root and `π` evaluation from `CertificateClauses.small_first`. -/
theorem supBoundFactor_pow_four (w₀ : ℝ) (hw : 0 < w₀) :
    (Breakdown.supBoundFactor w₀) ^ (4 : ℕ) = 1 / (16 * Real.pi ^ (2 : ℕ) * w₀) := by
  unfold Breakdown.supBoundFactor
  have hSqrtWPos : 0 < Real.sqrt w₀ := Real.sqrt_pos.2 hw
  have hInnerNonneg : 0 ≤ 2 * Real.pi * (2 * Real.sqrt w₀) := by positivity
  rw [div_pow, one_pow]
  have hPow4 : (Real.sqrt (2 * Real.pi * (2 * Real.sqrt w₀))) ^ (4 : ℕ) =
      ((Real.sqrt (2 * Real.pi * (2 * Real.sqrt w₀))) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
  rw [hPow4, Real.sq_sqrt hInnerNonneg]
  have hExpand : (2 * Real.pi * (2 * Real.sqrt w₀)) ^ (2 : ℕ) =
      16 * Real.pi ^ (2 : ℕ) * (Real.sqrt w₀) ^ (2 : ℕ) := by ring
  rw [hExpand, Real.sq_sqrt (le_of_lt hw)]

/-- Direct in-Lean bridge discharging `CertificateClauses.small_first`
    (`2 * d.coerciveTotal * supBoundFactor d.weight * d.supBound < 1`) over `ℝ`
    from a root-cleared fourth-power inequality `(2 * d.coerciveTotal * d.supBound)^4 < 16 * π^2 * d.weight`. -/
theorem small_first_of_fourth_power_cleared {k : ℕ} (d : Breakdown.ExtendedCertificateData k)
    (hw : 0 < d.weight) (hc : 0 ≤ d.coerciveTotal) (hs : 0 ≤ d.supBound)
    (hCleared : (2 * d.coerciveTotal * d.supBound) ^ (4 : ℕ) <
      16 * Real.pi ^ (2 : ℕ) * d.weight) :
    2 * d.coerciveTotal * Breakdown.supBoundFactor d.weight * d.supBound < 1 := by
  have hFactorNonneg : 0 ≤ Breakdown.supBoundFactor d.weight := by
    unfold Breakdown.supBoundFactor
    positivity
  set X : ℝ := 2 * d.coerciveTotal * Breakdown.supBoundFactor d.weight * d.supBound
  have hXNonneg : 0 ≤ X := by positivity
  have hDenPos : 0 < 16 * Real.pi ^ (2 : ℕ) * d.weight := by
    have hPiPos : 0 < Real.pi := Real.pi_pos
    positivity
  have hX4 : X ^ (4 : ℕ) =
      (2 * d.coerciveTotal * d.supBound) ^ (4 : ℕ) / (16 * Real.pi ^ (2 : ℕ) * d.weight) := by
    have hRearr : X ^ (4 : ℕ) =
        (2 * d.coerciveTotal * d.supBound) ^ (4 : ℕ) * (Breakdown.supBoundFactor d.weight) ^ (4 : ℕ) := by
      dsimp [X]
      ring
    rw [hRearr, supBoundFactor_pow_four d.weight hw]
    ring
  have hX4Lt1 : X ^ (4 : ℕ) < 1 := by
    rw [hX4]
    exact (div_lt_one hDenPos).2 hCleared
  by_contra hNotLt
  have hGe1 : 1 ≤ X := le_of_not_gt hNotLt
  have hPowGe1 : (1 : ℝ) ≤ X ^ (4 : ℕ) := one_le_pow₀ hGe1
  linarith

/-- Concrete in-Lean verification over `ℝ` (using Mathlib's `Real.pi_gt_three`, zero external binaries)
    that Alpöge–Buckmaster's page-70 `CertificateClauses.small_first` threshold
    (`w_* = 39/50`, `c_total = 98.31`, `supBound = 74/10000 < 0.0075`)
    satisfies `2 * c_total * supBoundFactor w_* * supBound < 1`. -/
theorem page70_small_first_real_certified :
    2 * (9831 / 100 : ℝ) * Breakdown.supBoundFactor (39 / 50 : ℝ) * (74 / 10000 : ℝ) < 1 := by
  have hw : (0 : ℝ) < (39 / 50 : ℝ) := by norm_num
  have hPi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hPiSq : (9 : ℝ) < Real.pi ^ (2 : ℕ) := by
    nlinarith [Real.pi_pos]
  have hCleared : (2 * (9831 / 100 : ℝ) * (74 / 10000 : ℝ)) ^ (4 : ℕ) <
      16 * Real.pi ^ (2 : ℕ) * (39 / 50 : ℝ) := by
    have hRat : (2 * (9831 / 100 : ℝ) * (74 / 10000 : ℝ)) ^ (4 : ℕ) <
        16 * (9 : ℝ) * (39 / 50 : ℝ) := by
      norm_num
    nlinarith
  set X : ℝ := 2 * (9831 / 100 : ℝ) * Breakdown.supBoundFactor (39 / 50 : ℝ) * (74 / 10000 : ℝ)
  have hDenPos : (0 : ℝ) < 16 * Real.pi ^ (2 : ℕ) * (39 / 50 : ℝ) := by
    have hPiPos : 0 < Real.pi := Real.pi_pos
    positivity
  have hX4 : X ^ (4 : ℕ) =
      (2 * (9831 / 100 : ℝ) * (74 / 10000 : ℝ)) ^ (4 : ℕ) /
      (16 * Real.pi ^ (2 : ℕ) * (39 / 50 : ℝ)) := by
    have hRearr : X ^ (4 : ℕ) =
        (2 * (9831 / 100 : ℝ) * (74 / 10000 : ℝ)) ^ (4 : ℕ) *
        (Breakdown.supBoundFactor (39 / 50 : ℝ)) ^ (4 : ℕ) := by
      dsimp [X]
      ring
    rw [hRearr, supBoundFactor_pow_four (39 / 50 : ℝ) hw]
    ring
  have hX4Lt1 : X ^ (4 : ℕ) < 1 := by
    rw [hX4]
    exact (div_lt_one hDenPos).2 hCleared
  by_contra hNotLt
  have hGe1 : 1 ≤ X := le_of_not_gt hNotLt
  have hPowGe1 : (1 : ℝ) ≤ X ^ (4 : ℕ) := one_le_pow₀ hGe1
  linarith

/-- Root-cleared discharge of `CellSystemCondition.coercivePin_ge`
    (`Real.sqrt (D.pinWeight / D.coercivity) ≤ D.cert.coercivePin`) directly on `CellLayerData`. -/
theorem coercivePin_ge_of_sq_cleared {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM)
    (hCoerPos : 0 < D.coercivity)
    (hPinNonneg : 0 ≤ D.cert.coercivePin)
    (hCleared : D.pinWeight ≤ D.cert.coercivePin ^ (2 : ℕ) * D.coercivity) :
    Real.sqrt (D.pinWeight / D.coercivity) ≤ D.cert.coercivePin := by
  rw [← Real.sqrt_sq hPinNonneg]
  apply Real.sqrt_le_sqrt
  exact (div_le_iff₀ hCoerPos).2 hCleared

/-- Type-level end-to-end composition connecting in-Lean root-cleared `coercivePin_ge`
    and `CellSystemCondition` directly to `Breakdown.BreakdownOnSpace ∧ Breakdown.BreakdownOnTorus`. -/
theorem in_lean_dyadic_bridge_to_space_and_torus_breakdown
    {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM)
    (R : CellCalculus.CellCalculusEntry D)
    (T : TreeEntry D R)
    (Y : CellLayerEntries D R T)
    (N : CoerciveNumbers)
    (B : ReductionEntries k)
    (hMain : CellSystemCondition D X R T Y N B → BreakdownOnSpace ∧ BreakdownOnTorus)
    (hCoerPos : 0 < D.coercivity)
    (hPinCleared : D.pinWeight ≤ D.cert.coercivePin ^ (2 : ℕ) * D.coercivity)
    (hCell : CellHypothesis D X R T N.globalError)
    (hShape : GivenShape.ShapeValuesFacts D)
    (hEntry : CellLayerEntryConditions D R T N.globalError Y)
    (hEncl : ∀ q ∈ D.cert.params, InstanceSplit.EnclosureAdmissibleClauses (D.pieces q) (D.cert.period q)
      (D.bounds q) D.given D.givenHess N.epsSup N.epsGradSup N.ratio)
    (hCoerL2 : Real.sqrt ((1 + N.epsSup + N.epsGradSup / Real.sqrt D.cert.weight) ^ 2 / D.coercivity
      + N.ratio / (D.pieces 0).cμ) / Real.sqrt D.coercivity ≤ D.cert.coerciveL2)
    (hCert : CertificateClauses D.cert)
    (hInst : CellReduction.Instantiation.InstantiationBounded D B.profile B.pressure B.adjointFields)
    (hOff : CellReduction.Instantiation.IsOffsetExpansionEntry D B.profile B.pressure B.adjointFields B.offset)
    (hShift : ShiftNumbersBounded D B.profile B.shift)
    (hFrozen : CertReduction.FrozenFormBounded D.cert B.modelForm)
    (hAdjQ : CertReduction.AdjointQuadraticBounded D.cert B.adjointQuad)
    (hAdjL : CellReduction.Instantiation.AdjointEntryLinks D B.profile B.adjointFields B.offset B.adjointDefect)
    (hPot : PotentialEntriesBounded D B.potentials B.adjointDefect)
    (hAdjD : ∀ j ∈ D.cert.adjointSet, AdjointDefect.AdjointDefectBounded D.cert j (B.adjointDefect j)) :
    BreakdownOnSpace ∧ BreakdownOnTorus := by
  apply hMain
  exact
    { cell := hCell
      shape_valueSets := hShape
      entry_conditions := hEntry
      enclosure_numbers := hEncl
      coerciveL2_ge := hCoerL2
      coercivePin_ge := coercivePin_ge_of_sq_cleared D hCoerPos hCert.coercivePin_nonneg hPinCleared
      certificate := hCert
      instantiation := hInst
      offset_expansion := hOff
      shift_numbers := hShift
      frozen_form := hFrozen
      adjoint_quadratic := hAdjQ
      adjoint_links := hAdjL
      potential_entries := hPot
      adjoint_defect := hAdjD }

end Breakdown.CellLayerSystem

end
