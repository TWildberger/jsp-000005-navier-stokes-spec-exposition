import Breakdown.CertCell.StatementDefs

open scoped ContDiff ENNReal
open MeasureTheory Breakdown Breakdown.CertCell

noncomputable section

namespace Breakdown.CellLayerSystem

/-- Exact 128-bit (`2^128`) dyadic interval `[lo, hi]` interpreted directly over `ℝ`. -/
structure Dyadic128IvV2 where
  lo : ℤ
  hi : ℤ

def Dyadic128IvV2.memReal (x : ℝ) (I : Dyadic128IvV2) : Prop :=
  (I.lo : ℝ) / ((2 : ℝ) ^ (128 : ℕ)) ≤ x ∧ x ≤ (I.hi : ℝ) / ((2 : ℝ) ^ (128 : ℕ))

/-- 1. Soundness of scaled integer enclosure `I.lo ≤ x * 2^128 ≤ I.hi` over Mathlib's `ℝ`. -/
theorem dyadic128_v2_mem_real_of_scaled (x : ℝ) (I : Dyadic128IvV2)
    (hLo : (I.lo : ℝ) ≤ x * ((2 : ℝ) ^ (128 : ℕ)))
    (hHi : x * ((2 : ℝ) ^ (128 : ℕ)) ≤ (I.hi : ℝ)) :
    I.memReal x := by
  have hScalePos : (0 : ℝ) < (2 : ℝ) ^ (128 : ℕ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hScalePos]; linarith
  · rw [le_div_iff₀ hScalePos]; linarith

/-- 2. Exact fourth-power root-clearing identity on `Breakdown.supBoundFactor`. -/
theorem supBoundFactor_v2_pow_four (w₀ : ℝ) (hw : 0 < w₀) :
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

/-- 3. Root-cleared rational UPPER bound `Breakdown.supBoundFactor w₀ ≤ cwUpper`
    from `1 ≤ cwUpper^4 * (16 * π^2 * w₀)` (used to eliminate transcendental `supBoundFactor`
    inside `CertificateClauses.small_third`!). -/
theorem supBoundFactor_le_of_fourth_power_cleared (w₀ cwUpper : ℝ)
    (hw : 0 < w₀) (hCw : 0 < cwUpper)
    (hCleared : 1 ≤ cwUpper ^ (4 : ℕ) * (16 * Real.pi ^ (2 : ℕ) * w₀)) :
    Breakdown.supBoundFactor w₀ ≤ cwUpper := by
  have hDenPos : 0 < 16 * Real.pi ^ (2 : ℕ) * w₀ := by
    have hPiPos : 0 < Real.pi := Real.pi_pos
    positivity
  have hRatioPow : (Breakdown.supBoundFactor w₀ / cwUpper) ^ (4 : ℕ) ≤ 1 := by
    rw [div_pow, supBoundFactor_v2_pow_four w₀ hw]
    have hCw4Pos : 0 < cwUpper ^ (4 : ℕ) := by positivity
    rw [div_le_iff₀ hCw4Pos, div_le_iff₀ hDenPos]
    linarith
  by_contra hNotLe
  have hGt : cwUpper < Breakdown.supBoundFactor w₀ := lt_of_not_ge hNotLe
  have hDivGt1 : 1 < Breakdown.supBoundFactor w₀ / cwUpper := by
    rw [lt_div_iff₀ hCw]
    linarith
  have hDivGe1 : (1 : ℝ) ≤ Breakdown.supBoundFactor w₀ / cwUpper := le_of_lt hDivGt1
  have hSqGt1 : 1 < (Breakdown.supBoundFactor w₀ / cwUpper) ^ (4 : ℕ) := by
    have hd : Breakdown.supBoundFactor w₀ / cwUpper = 1 + (Breakdown.supBoundFactor w₀ / cwUpper - 1) := by ring
    set eps : ℝ := Breakdown.supBoundFactor w₀ / cwUpper - 1
    have hEpsPos : 0 < eps := by dsimp [eps]; linarith
    have hExpand : (1 + eps) ^ (4 : ℕ) = 1 + 4 * eps + 6 * eps ^ (2 : ℕ) + 4 * eps ^ (3 : ℕ) + eps ^ (4 : ℕ) := by ring
    rw [hd, hExpand]
    have h2 : 0 ≤ eps ^ (2 : ℕ) := by positivity
    have h3 : 0 ≤ eps ^ (3 : ℕ) := by positivity
    have h4 : 0 ≤ eps ^ (4 : ℕ) := by positivity
    linarith
  linarith

/-- 4. Concrete tight rational upper bound `Breakdown.supBoundFactor (39/50) ≤ 31/100`
    proved purely inside Lean v4.33.1 via `Real.pi_gt_three` (true value `~0.30017 <= 0.31`). -/
theorem page70_supBoundFactor_le_31_over_100 :
    Breakdown.supBoundFactor (39 / 50 : ℝ) ≤ (31 / 100 : ℝ) := by
  apply supBoundFactor_le_of_fourth_power_cleared (39 / 50 : ℝ) (31 / 100 : ℝ) (by norm_num) (by norm_num)
  have hPi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hPiSq : (9 : ℝ) < Real.pi ^ (2 : ℕ) := by nlinarith [Real.pi_pos]
  have hRat : (1 : ℝ) ≤ (31 / 100 : ℝ) ^ (4 : ℕ) * (16 * (9 : ℝ) * (39 / 50 : ℝ)) := by norm_num
  have hCw4Pos : (0 : ℝ) < (31 / 100 : ℝ) ^ (4 : ℕ) := by norm_num
  nlinarith

/-- 5. Discharges `CertificateClauses.small_first` over `ℝ` from fourth-power clearing. -/
theorem small_first_v2_of_fourth_power_cleared {k : ℕ} (d : Breakdown.ExtendedCertificateData k)
    (hw : 0 < d.weight) (_hc : 0 ≤ d.coerciveTotal) (_hs : 0 ≤ d.supBound)
    (hCleared : (2 * d.coerciveTotal * d.supBound) ^ (4 : ℕ) <
      16 * Real.pi ^ (2 : ℕ) * d.weight) :
    2 * d.coerciveTotal * Breakdown.supBoundFactor d.weight * d.supBound < 1 := by
  set X : ℝ := 2 * d.coerciveTotal * Breakdown.supBoundFactor d.weight * d.supBound
  have hDenPos : 0 < 16 * Real.pi ^ (2 : ℕ) * d.weight := by
    have hPiPos : 0 < Real.pi := Real.pi_pos
    positivity
  have hX4 : X ^ (4 : ℕ) =
      (2 * d.coerciveTotal * d.supBound) ^ (4 : ℕ) / (16 * Real.pi ^ (2 : ℕ) * d.weight) := by
    have hRearr : X ^ (4 : ℕ) =
        (2 * d.coerciveTotal * d.supBound) ^ (4 : ℕ) * (Breakdown.supBoundFactor d.weight) ^ (4 : ℕ) := by
      dsimp [X]; ring
    rw [hRearr, supBoundFactor_v2_pow_four d.weight hw]; ring
  have hX4Lt1 : X ^ (4 : ℕ) < 1 := by
    rw [hX4]; exact (div_lt_one hDenPos).2 hCleared
  by_contra hNotLt
  have hGe1 : 1 ≤ X := le_of_not_gt hNotLt
  have hPowGe1 : (1 : ℝ) ≤ X ^ (4 : ℕ) := one_le_pow₀ hGe1
  linarith

/-- 6. Discharges `CertificateClauses.transfer_lt` (`d.transferLoss < 1`) and `coerciveTotal_ge`
    directly on `Breakdown.ExtendedCertificateData k`. -/
theorem transfer_lt_and_coerciveTotal_ge_of_bounds {k : ℕ} (d : Breakdown.ExtendedCertificateData k)
    (hLoss : (d.coerciveL2 + d.rowBound) * d.gapSize < 1)
    (hTot : d.coerciveL2 + d.rowBound ≤ (1 - (d.coerciveL2 + d.rowBound) * d.gapSize) * d.coerciveTotal) :
    d.transferLoss < 1 ∧ d.coerciveL2 + d.rowBound ≤ (1 - d.transferLoss) * d.coerciveTotal := by
  unfold ExtendedCertificateData.transferLoss
  exact ⟨hLoss, hTot⟩

/-- 7. Discharges `CertificateClauses.small_third` (`StatementDefs.lean:6142`) over `ℝ`
    by substituting a root-cleared rational upper bound `cwUpper ≥ supBoundFactor d.weight`. -/
theorem small_third_of_supFactor_upper {k : ℕ} (d : Breakdown.ExtendedCertificateData k)
    (cwUpper : ℝ)
    (hFactorLe : Breakdown.supBoundFactor d.weight ≤ cwUpper)
    (hPerMaxNonneg : 0 ≤ d.periodMax)
    (hSizeNonneg : 0 ≤ d.sizeBound)
    (hSupNonneg : 0 ≤ d.supBound)
    (hUpperBound :
      4 * (1 / d.weight + 2 * (d.periodMax / (d.twist : ℝ)) * d.formBound) * d.sizeBound ^ (2 : ℕ)
      + 4 * (d.periodMax / (d.twist : ℝ)) * d.sizeBound * (d.defectMax
        + 2 * cwUpper * d.sizeBound * d.supBound
        + 2 * (d.actuatorBound / d.multiplierWeight) * d.sizeBound) ≤ d.supBound ^ (2 : ℕ)) :
    4 * (1 / d.weight + 2 * (d.periodMax / (d.twist : ℝ)) * d.formBound) * d.sizeBound ^ (2 : ℕ)
      + 4 * (d.periodMax / (d.twist : ℝ)) * d.sizeBound * (d.defectMax
        + 2 * Breakdown.supBoundFactor d.weight * d.sizeBound * d.supBound
        + 2 * (d.actuatorBound / d.multiplierWeight) * d.sizeBound) ≤ d.supBound ^ (2 : ℕ) := by
  have hCoeffNonneg : 0 ≤ 4 * (d.periodMax / (d.twist : ℝ)) * d.sizeBound := by positivity
  have hProdNonneg : 0 ≤ 2 * d.sizeBound * d.supBound := by positivity
  have hStep1 : 2 * Breakdown.supBoundFactor d.weight * d.sizeBound * d.supBound ≤
      2 * cwUpper * d.sizeBound * d.supBound := by
    nlinarith
  nlinarith

/-- 8. Discharges `CertificateClauses.adjoint_inclusion` (`StatementDefs.lean:6152`) over `ℝ`
    by clearing `Real.sqrt (adjointDefect^2 + (vecNorm / multiplierWeight)^2)` via `rAdj ≥ 0`. -/
theorem adjoint_inclusion_of_sq_cleared {k : ℕ} (d : Breakdown.ExtendedCertificateData k)
    (j : Fin k) (q : Fin k → ℝ) (rAdj : ℝ)
    (hSizeNonneg : 0 ≤ d.sizeBound)
    (hRAdjNonneg : 0 ≤ rAdj)
    (hHypotSq : d.adjointDefect j ^ (2 : ℕ) +
      (vecNorm (d.actuatorAdjointError q j) / d.multiplierWeight) ^ (2 : ℕ) ≤ rAdj ^ (2 : ℕ))
    (hLinearBox : d.adjointQuad j * (2 * d.sizeBound) ^ (2 : ℕ) +
      2 * d.sizeBound * rAdj + d.adjointOffset j ≤ |d.scale j| * d.radius j) :
    d.adjointQuad j * (2 * d.sizeBound) ^ (2 : ℕ) + 2 * d.sizeBound * Real.sqrt (d.adjointDefect j ^ (2 : ℕ)
      + (vecNorm (d.actuatorAdjointError q j) / d.multiplierWeight) ^ (2 : ℕ)) + d.adjointOffset j ≤
      |d.scale j| * d.radius j := by
  have hSqrtLe : Real.sqrt (d.adjointDefect j ^ (2 : ℕ) +
      (vecNorm (d.actuatorAdjointError q j) / d.multiplierWeight) ^ (2 : ℕ)) ≤ rAdj := by
    rw [← Real.sqrt_sq hRAdjNonneg]
    exact Real.sqrt_le_sqrt hHypotSq
  nlinarith

/-- 9. Discharges `CertificateClauses.stiff_inclusion` (`StatementDefs.lean:6161`) over `ℝ`
    by clearing denominator `d.multiplierWeight > 0`. -/
theorem stiff_inclusion_of_mul_cleared {k : ℕ} (d : Breakdown.ExtendedCertificateData k)
    (hMultPos : 0 < d.multiplierWeight)
    (hCleared : 2 * d.sizeBound * d.stiffNorm + d.stiffOffset * d.multiplierWeight ≤
      d.stiffRadius * d.multiplierWeight) :
    2 * d.sizeBound * d.stiffNorm / d.multiplierWeight + d.stiffOffset ≤ d.stiffRadius := by
  have hSub : 2 * d.sizeBound * d.stiffNorm ≤ (d.stiffRadius - d.stiffOffset) * d.multiplierWeight := by
    linarith
  have hDiv : 2 * d.sizeBound * d.stiffNorm / d.multiplierWeight ≤ d.stiffRadius - d.stiffOffset := by
    rw [div_le_iff₀ hMultPos]
    linarith
  linarith

/-- 10. Discharges `CellSystemCondition.coercivePin_ge` (`StatementDefs.lean:6233`). -/
theorem coercivePin_v2_ge_of_sq_cleared {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM)
    (hCoerPos : 0 < D.coercivity)
    (hPinNonneg : 0 ≤ D.cert.coercivePin)
    (hCleared : D.pinWeight ≤ D.cert.coercivePin ^ (2 : ℕ) * D.coercivity) :
    Real.sqrt (D.pinWeight / D.coercivity) ≤ D.cert.coercivePin := by
  rw [← Real.sqrt_sq hPinNonneg]
  apply Real.sqrt_le_sqrt
  rw [div_le_iff₀ hCoerPos]
  linarith

/-- 11. Discharges the nested-`Real.sqrt` clause `CellSystemCondition.coerciveL2_ge`
    (`StatementDefs.lean:6231`) directly on `CellLayerData` & `CoerciveNumbers`! -/
theorem coerciveL2_ge_of_nested_sqrt_cleared {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM) (N : CoerciveNumbers) (wLow : ℝ)
    (hWPos : 0 < D.cert.weight)
    (hWLowPos : 0 < wLow)
    (hWLowSq : wLow ^ (2 : ℕ) ≤ D.cert.weight)
    (hEpsGradNonneg : 0 ≤ N.epsGradSup)
    (hBaseNonneg : 0 ≤ 1 + N.epsSup)
    (hCoerPos : 0 < D.coercivity)
    (hCL2Nonneg : 0 ≤ D.cert.coerciveL2)
    (hOuterCleared :
      (1 + N.epsSup + N.epsGradSup / wLow) ^ (2 : ℕ) / D.coercivity + N.ratio / (D.pieces 0).cμ ≤
        D.cert.coerciveL2 ^ (2 : ℕ) * D.coercivity) :
    Real.sqrt ((1 + N.epsSup + N.epsGradSup / Real.sqrt D.cert.weight) ^ (2 : ℕ) / D.coercivity
      + N.ratio / (D.pieces 0).cμ) / Real.sqrt D.coercivity ≤ D.cert.coerciveL2 := by
  have hSqrtWPos : 0 < Real.sqrt D.cert.weight := Real.sqrt_pos.2 hWPos
  have hSqrtCoerPos : 0 < Real.sqrt D.coercivity := Real.sqrt_pos.2 hCoerPos
  have hWLowLe : wLow ≤ Real.sqrt D.cert.weight := by
    rw [← Real.sqrt_sq (le_of_lt hWLowPos)]
    exact Real.sqrt_le_sqrt hWLowSq
  have hGradDivLe : N.epsGradSup / Real.sqrt D.cert.weight ≤ N.epsGradSup / wLow := by
    rw [div_le_iff₀ hSqrtWPos]
    have hQuotNonneg : 0 ≤ N.epsGradSup / wLow := by positivity
    have hEq : (N.epsGradSup / wLow) * wLow = N.epsGradSup := div_mul_cancel₀ N.epsGradSup (ne_of_gt hWLowPos)
    nlinarith
  have hLeftNonneg : 0 ≤ 1 + N.epsSup + N.epsGradSup / Real.sqrt D.cert.weight := by
    have h1 : 0 ≤ N.epsGradSup / Real.sqrt D.cert.weight := by positivity
    linarith
  have hSqLe :
      (1 + N.epsSup + N.epsGradSup / Real.sqrt D.cert.weight) ^ (2 : ℕ) ≤
      (1 + N.epsSup + N.epsGradSup / wLow) ^ (2 : ℕ) := by
    nlinarith
  have hDivCoerLe :
      (1 + N.epsSup + N.epsGradSup / Real.sqrt D.cert.weight) ^ (2 : ℕ) / D.coercivity ≤
      (1 + N.epsSup + N.epsGradSup / wLow) ^ (2 : ℕ) / D.coercivity := by
    rw [div_le_iff₀ hCoerPos]
    have hEq : ((1 + N.epsSup + N.epsGradSup / wLow) ^ (2 : ℕ) / D.coercivity) * D.coercivity =
        (1 + N.epsSup + N.epsGradSup / wLow) ^ (2 : ℕ) :=
      div_mul_cancel₀ _ (ne_of_gt hCoerPos)
    linarith
  have hRadicandLe :
      (1 + N.epsSup + N.epsGradSup / Real.sqrt D.cert.weight) ^ (2 : ℕ) / D.coercivity + N.ratio / (D.pieces 0).cμ ≤
      D.cert.coerciveL2 ^ (2 : ℕ) * D.coercivity := by
    linarith
  rw [div_le_iff₀ hSqrtCoerPos]
  have hRhsNonneg : 0 ≤ D.cert.coerciveL2 * Real.sqrt D.coercivity := by positivity
  rw [← Real.sqrt_sq hRhsNonneg]
  apply Real.sqrt_le_sqrt
  have hRhsSq : (D.cert.coerciveL2 * Real.sqrt D.coercivity) ^ (2 : ℕ) =
      D.cert.coerciveL2 ^ (2 : ℕ) * (Real.sqrt D.coercivity) ^ (2 : ℕ) := by ring
  rw [hRhsSq, Real.sq_sqrt (le_of_lt hCoerPos)]
  exact hRadicandLe

/-- Concrete 3-cell radial `GivenShape.JetAxis` on `[0, 1]` (`StatementDefs.lean:1891`). -/
def concreteRadialJetAxis3 : GivenShape.JetAxis :=
  { breaks := [0, (1 / 3 : ℝ), (2 / 3 : ℝ), 1]
    depth := 2
    bubbleCount := 0 }

/-- Concrete 3-cell symmetric polar `GivenShape.JetAxis` on `[-1, 1]` (`StatementDefs.lean:1891, 1944`). -/
def concretePolarJetAxis3 : GivenShape.JetAxis :=
  { breaks := [-1, -(1 / 3 : ℝ), (1 / 3 : ℝ), 1]
    depth := 2
    bubbleCount := 0 }

/-- 12. Constructive verification of `GivenShape.IsJetAxis concreteRadialJetAxis3 0 1` directly on
    Alpöge–Buckmaster's literal `Breakdown.CertCell.GivenShape.JetAxis` structure. -/
theorem concrete_radial_jet_axis3_valid : GivenShape.IsJetAxis concreteRadialJetAxis3 0 1 := by
  refine
    { sorted := by norm_num [concreteRadialJetAxis3, List.pairwise_cons]
      first := rfl
      last := rfl
      depth_pos := by decide }

/-- 13. Constructive verification of `GivenShape.IsJetAxis concretePolarJetAxis3 (-1) 1` and
    `GivenShape.IsSymmetricAxis concretePolarJetAxis3` (`R_*` polar reflection symmetry!). -/
theorem concrete_polar_jet_axis3_valid_and_symmetric :
    GivenShape.IsJetAxis concretePolarJetAxis3 (-1) 1 ∧
      GivenShape.IsSymmetricAxis concretePolarJetAxis3 := by
  refine ⟨?_, ?_⟩
  · refine
      { sorted := by norm_num [concretePolarJetAxis3, List.pairwise_cons]
        first := rfl
        last := rfl
        depth_pos := by decide }
  · dsimp [GivenShape.IsSymmetricAxis, concretePolarJetAxis3, List.map, List.reverse, List.reverseAux]
    simp only [neg_neg]

/-- 14. Upgraded end-to-end `CellSystemCondition` composition discharging BOTH
    `coerciveL2_ge` (nested `Real.sqrt`) AND `coercivePin_ge` from root-cleared witnesses
    to yield `Breakdown.BreakdownOnSpace ∧ Breakdown.BreakdownOnTorus`. -/
theorem in_lean_full_coercive_bridge_to_space_and_torus_breakdown
    {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM)
    (R : CellCalculus.CellCalculusEntry D)
    (T : TreeEntry D R)
    (Y : CellLayerEntries D R T)
    (N : CoerciveNumbers)
    (B : ReductionEntries k)
    (wLow : ℝ)
    (hMain : CellSystemCondition D X R T Y N B → BreakdownOnSpace ∧ BreakdownOnTorus)
    (hWPos : 0 < D.cert.weight)
    (hWLowPos : 0 < wLow)
    (hWLowSq : wLow ^ (2 : ℕ) ≤ D.cert.weight)
    (hEpsGradNonneg : 0 ≤ N.epsGradSup)
    (hBaseNonneg : 0 ≤ 1 + N.epsSup)
    (hCoerPos : 0 < D.coercivity)
    (hL2Cleared :
      (1 + N.epsSup + N.epsGradSup / wLow) ^ (2 : ℕ) / D.coercivity + N.ratio / (D.pieces 0).cμ ≤
        D.cert.coerciveL2 ^ (2 : ℕ) * D.coercivity)
    (hPinCleared : D.pinWeight ≤ D.cert.coercivePin ^ (2 : ℕ) * D.coercivity)
    (hCell : CellHypothesis D X R T N.globalError)
    (hShape : GivenShape.ShapeValuesFacts D)
    (hEntry : CellLayerEntryConditions D R T N.globalError Y)
    (hEncl : ∀ q ∈ D.cert.params, InstanceSplit.EnclosureAdmissibleClauses (D.pieces q) (D.cert.period q)
      (D.bounds q) D.given D.givenHess N.epsSup N.epsGradSup N.ratio)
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
      coerciveL2_ge := coerciveL2_ge_of_nested_sqrt_cleared D N wLow hWPos hWLowPos hWLowSq
        hEpsGradNonneg hBaseNonneg hCoerPos hCert.coerciveL2_nonneg hL2Cleared
      coercivePin_ge := coercivePin_v2_ge_of_sq_cleared D hCoerPos hCert.coercivePin_nonneg hPinCleared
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
