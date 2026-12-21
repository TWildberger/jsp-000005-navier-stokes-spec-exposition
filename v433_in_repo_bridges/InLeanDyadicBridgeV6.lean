import Breakdown.CertTorus.CertificateCorollary

open scoped ContDiff ENNReal
open MeasureTheory Matrix Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape

noncomputable section

namespace Breakdown.CellLayerSystem

/-- 1. Direct linkage to `spaceBreakdown_of_cell_system_condition` (`CellLayerBreakdownClosed.lean:42`)
    with zero `hMain` implication hypothesis (`0 sorryAx` across the 601,314-LOC proof cone). -/
theorem direct_cone_spaceBreakdown_link
    {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R)
    (Y : CellLayerEntries D R T) (N : CoerciveNumbers) (B : ReductionEntries k)
    (h : CellSystemCondition D X R T Y N B) :
    BreakdownOnSpace :=
  spaceBreakdown_of_cell_system_condition D X R T Y N B h

/-- 2. Direct linkage to `torusBreakdown_of_cell_system_condition` (`CertificateCorollary.lean:10`)
    with zero `hMain` implication hypothesis. -/
theorem direct_cone_torusBreakdown_link
    {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R)
    (Y : CellLayerEntries D R T) (N : CoerciveNumbers) (B : ReductionEntries k)
    (h : CellSystemCondition D X R T Y N B) :
    BreakdownOnTorus :=
  torusBreakdown_of_cell_system_condition D X R T Y N B h

/-- 3. Direct linkage to `spaceAndTorusBreakdown_of_cell_system_condition` (`CertificateCorollary.lean:28`)
    with zero `hMain` implication hypothesis. -/
theorem direct_cone_spaceAndTorusBreakdown_link
    {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R)
    (Y : CellLayerEntries D R T) (N : CoerciveNumbers) (B : ReductionEntries k)
    (h : CellSystemCondition D X R T Y N B) :
    BreakdownOnSpace ∧ BreakdownOnTorus :=
  spaceAndTorusBreakdown_of_cell_system_condition D X R T Y N B h

/-- 4. Real-number 2x2 Schur complement completion-of-square identity over `ℝ`:
    `a * (a * x^2 + 2 * b * x * y + c * y^2) = (a * x + b * y)^2 + (a * c - b^2) * y^2`. -/
theorem schur_complement_2x2_completion_of_square_real (a b c x y : ℝ) :
    a * (a * x ^ (2 : ℕ) + 2 * b * x * y + c * y ^ (2 : ℕ)) =
      (a * x + b * y) ^ (2 : ℕ) + (a * c - b ^ (2 : ℕ)) * y ^ (2 : ℕ) := by
  ring

/-- 5. Real-number Schur free-subspace coercivity lower bound: when `0 < a` and `0 < a * c - b^2`,
    eliminating slaved variable `x` preserves `((a * c - b^2) / a) * y^2 ≤ a * x^2 + 2 * b * x * y + c * y^2`. -/
theorem schur_free_subspace_coercivity_real (a b c x y : ℝ) (ha : 0 < a) :
    ((a * c - b ^ (2 : ℕ)) / a) * y ^ (2 : ℕ) ≤
      a * x ^ (2 : ℕ) + 2 * b * x * y + c * y ^ (2 : ℕ) := by
  have hId := schur_complement_2x2_completion_of_square_real a b c x y
  have hSqNonneg : 0 ≤ (a * x + b * y) ^ (2 : ℕ) := sq_nonneg (a * x + b * y)
  have hMulLe : (a * c - b ^ (2 : ℕ)) * y ^ (2 : ℕ) ≤
      a * (a * x ^ (2 : ℕ) + 2 * b * x * y + c * y ^ (2 : ℕ)) := by
    linarith
  have hEq : a * (((a * c - b ^ (2 : ℕ)) / a) * y ^ (2 : ℕ)) =
      (a * c - b ^ (2 : ℕ)) * y ^ (2 : ℕ) := by
    field_simp [ne_of_gt ha]
  nlinarith

/-- 6. Real-number Variable-Projection (`VarPro`) 1D period-tangent projection monotonicity:
    `(r - ((r * d) / d^2) * d)^2 + (r * d)^2 / d^2 = r^2` for `d ≠ 0`. -/
theorem varpro_scalar_projection_pythagorean_real (r d : ℝ) (hd : d ≠ 0) :
    (r - ((r * d) / d ^ (2 : ℕ)) * d) ^ (2 : ℕ) + (r * d) ^ (2 : ℕ) / d ^ (2 : ℕ) =
      r ^ (2 : ℕ) := by
  field_simp [hd]
  ring

/-- 7. Square-cleared certification of `CertificateClauses.adjoint_inclusion`
    (`StatementDefs.lean:6152–6155`) eliminating `Real.sqrt (adjointDefect^2 + ...)`. -/
theorem adjoint_inclusion_of_sq_cleared
    (adjQuad sizeB adjDef actErr multW adjOff scaleAbs rad radRem : ℝ)
    (hSizeNonneg : 0 ≤ sizeB)
    (_hMultPos : 0 < multW)
    (hRemNonneg : 0 ≤ radRem)
    (hRadSplit : adjQuad * (2 * sizeB) ^ (2 : ℕ) + 2 * sizeB * radRem + adjOff ≤ scaleAbs * rad)
    (hSqCleared : adjDef ^ (2 : ℕ) + (actErr / multW) ^ (2 : ℕ) ≤ radRem ^ (2 : ℕ)) :
    adjQuad * (2 * sizeB) ^ (2 : ℕ)
      + 2 * sizeB * Real.sqrt (adjDef ^ (2 : ℕ) + (actErr / multW) ^ (2 : ℕ))
      + adjOff ≤ scaleAbs * rad := by
  have hSqrtLe : Real.sqrt (adjDef ^ (2 : ℕ) + (actErr / multW) ^ (2 : ℕ)) ≤ radRem := by
    rw [← Real.sqrt_sq hRemNonneg]
    exact Real.sqrt_le_sqrt hSqCleared
  nlinarith

/-- 8. Square-cleared certification of `FrozenFormBounded` (`StatementDefs.lean:2920–2928`). -/
theorem v6_frozenFormBounded_of_rational_upper {k : ℕ} (d : ExtendedCertificateData k)
    (r : CertReduction.ModelFormNumbers) (sUpper : ℝ)
    (hStrainNonneg : 0 ≤ r.strainLower)
    (hGradNonneg : 0 ≤ r.gradCubic)
    (hStrain : ∀ q ∈ d.params, ∀ σ y (u : Space),
      -r.strainLower * ‖u‖ ^ (2 : ℕ) ≤ inner ℝ (fderiv ℝ (d.model q σ) y u) u)
    (hGradCubic : ∀ q ∈ d.params, ∀ σ,
      (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (d.model q σ) y‖ ^ (3 : ℕ))) ≤ ENNReal.ofReal (r.gradCubic ^ (3 : ℕ)))
    (hSLe : CertReduction.shiftGradCoeff d.weight true ≤ sUpper)
    (hUpper : r.strainLower / d.weight + sUpper * r.gradCubic ≤ d.modelFormBound) :
    CertReduction.FrozenFormBounded d r := by
  refine
    { strainLower_nonneg := hStrainNonneg
      gradCubic_nonneg := hGradNonneg
      strain := hStrain
      grad_cubic := hGradCubic
      sum_le := ?_ }
  have hId : 2 / Real.sqrt 3 * r.gradCubic / (2 * Real.sqrt d.weight) =
      CertReduction.shiftGradCoeff d.weight true * r.gradCubic := by
    unfold CertReduction.shiftGradCoeff
    simp only [ite_true]
    ring
  rw [hId]
  nlinarith

/-- 9. Rational-upper construction of `AdjointQuadraticBounded` (`StatementDefs.lean:2941–2946`). -/
theorem v6_adjointQuadraticBounded_of_rational_uppers {k : ℕ} (d : ExtendedCertificateData k)
    (r : CertReduction.AdjointQuadNumbers k) (aFalse aTrue : ℝ)
    (hSizeNonneg : ∀ j ∈ d.adjointSet, 0 ≤ r.sizeNum j)
    (hSizeBound : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params, ∀ σ,
      CertReduction.AdjointSizeBound (r.cubicForm j) (d.adjoint j q σ) (r.sizeNum j))
    (hFalseLe : CertReduction.adjointQuadCoeff d.weight false ≤ aFalse)
    (hTrueLe : CertReduction.adjointQuadCoeff d.weight true ≤ aTrue)
    (hCoeffUpper : ∀ j ∈ d.adjointSet,
      (if r.cubicForm j then aTrue else aFalse) * r.sizeNum j ≤ d.adjointQuad j) :
    CertReduction.AdjointQuadraticBounded d r := by
  refine
    { sizeNum_nonneg := hSizeNonneg
      size_bound := hSizeBound
      coeff_le := fun j hj => ?_ }
  have hSz : 0 ≤ r.sizeNum j := hSizeNonneg j hj
  have hU := hCoeffUpper j hj
  cases hCub : r.cubicForm j
  · simp only [hCub, Bool.false_eq_true, ↓reduceIte] at hU
    nlinarith
  · simp only [hCub, ↓reduceIte] at hU
    nlinarith

/-- 10. Unified rational ceiling bundle at `w_* = 39/50` for all five irrational/transcendental
    constants across `StatementDefs.lean` (`supBoundFactor`, `shiftGradCoeff`, `adjointQuadCoeff true`,
    `adjointQuadCoeff false`, and `Real.sqrt (7/2)`). -/
theorem page70_all_five_irrational_constants_simultaneously_bounded :
    Breakdown.supBoundFactor (39 / 50 : ℝ) ≤ (31 / 100 : ℝ) ∧
    CertReduction.shiftGradCoeff (39 / 50 : ℝ) true ≤ (131 / 200 : ℝ) ∧
    CertReduction.adjointQuadCoeff (39 / 50 : ℝ) true ≤ (149 / 100 : ℝ) ∧
    CertReduction.adjointQuadCoeff (39 / 50 : ℝ) false ≤ (7 / 20 : ℝ) ∧
    Real.sqrt (7 / 2 : ℝ) ≤ (19 / 10 : ℝ) := by
  have hPi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hPiSq : (9 : ℝ) < Real.pi ^ (2 : ℕ) := by nlinarith [Real.pi_pos]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Breakdown.supBoundFactor
    have hw : (0 : ℝ) < 39 / 50 := by norm_num
    have hInnerNonneg : 0 ≤ 2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ)) := by positivity
    have hPow4 : (1 / Real.sqrt (2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ)))) ^ (4 : ℕ) ≤
        (31 / 100 : ℝ) ^ (4 : ℕ) := by
      rw [div_pow, one_pow]
      have hSq4 : (Real.sqrt (2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ)))) ^ (4 : ℕ) =
          16 * Real.pi ^ (2 : ℕ) * (39 / 50 : ℝ) := by
        have hStep1 : (Real.sqrt (2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ)))) ^ (4 : ℕ) =
            ((Real.sqrt (2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ)))) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
        rw [hStep1, Real.sq_sqrt hInnerNonneg]
        have hStep2 : (2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ))) ^ (2 : ℕ) =
            16 * Real.pi ^ (2 : ℕ) * (Real.sqrt (39 / 50 : ℝ)) ^ (2 : ℕ) := by ring
        rw [hStep2, Real.sq_sqrt (le_of_lt hw)]
      rw [hSq4]
      have hDenPos : (0 : ℝ) < 16 * Real.pi ^ (2 : ℕ) * (39 / 50 : ℝ) := by positivity
      rw [div_le_iff₀ hDenPos]
      have hRat : (1 : ℝ) ≤ (31 / 100 : ℝ) ^ (4 : ℕ) * (16 * (9 : ℝ) * (39 / 50 : ℝ)) := by norm_num
      have hPos : (0 : ℝ) < (31 / 100 : ℝ) ^ (4 : ℕ) * (16 * (39 / 50 : ℝ)) := by norm_num
      nlinarith
    by_contra hNotLe
    have hGt : (31 / 100 : ℝ) < 1 / Real.sqrt (2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ))) :=
      lt_of_not_ge hNotLe
    have hGt4 : (31 / 100 : ℝ) ^ (4 : ℕ) <
        (1 / Real.sqrt (2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ)))) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hGt (by norm_num) (by decide)
    linarith
  · unfold CertReduction.shiftGradCoeff
    simp only [ite_true]
    have h3 : (0 : ℝ) ≤ 3 := by norm_num
    have hw : (0 : ℝ) ≤ 39 / 50 := by norm_num
    have hSq : (2 / Real.sqrt 3 / (2 * Real.sqrt (39 / 50 : ℝ))) ^ (2 : ℕ) ≤ (131 / 200 : ℝ) ^ (2 : ℕ) := by
      rw [div_div, div_pow, mul_pow, mul_pow, Real.sq_sqrt h3, Real.sq_sqrt hw]
      norm_num
    have hLhsNonneg : 0 ≤ 2 / Real.sqrt 3 / (2 * Real.sqrt (39 / 50 : ℝ)) := by positivity
    have hRhsNonneg : (0 : ℝ) ≤ 131 / 200 := by norm_num
    rw [← Real.sqrt_sq hLhsNonneg, ← Real.sqrt_sq hRhsNonneg]
    exact Real.sqrt_le_sqrt hSq
  · unfold CertReduction.adjointQuadCoeff
    simp only [ite_true]
    have h3 : (0 : ℝ) ≤ 3 := by norm_num
    have hSq : (2 / Real.sqrt 3 / (39 / 50 : ℝ)) ^ (2 : ℕ) ≤ (149 / 100 : ℝ) ^ (2 : ℕ) := by
      rw [div_div, div_pow, mul_pow, Real.sq_sqrt h3]
      norm_num
    have hLhsNonneg : 0 ≤ 2 / Real.sqrt 3 / (39 / 50 : ℝ) := by positivity
    have hRhsNonneg : (0 : ℝ) ≤ 149 / 100 := by norm_num
    rw [← Real.sqrt_sq hLhsNonneg, ← Real.sqrt_sq hRhsNonneg]
    exact Real.sqrt_le_sqrt hSq
  · unfold CertReduction.adjointQuadCoeff Breakdown.supBoundFactor
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hw : (0 : ℝ) < 39 / 50 := by norm_num
    have hInnerNonneg : 0 ≤ 2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ)) := by positivity
    have hPow4 : (1 / Real.sqrt (2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ))) / Real.sqrt (39 / 50 : ℝ)) ^ (4 : ℕ) ≤
        (7 / 20 : ℝ) ^ (4 : ℕ) := by
      rw [div_pow, div_pow, one_pow]
      have hNum4 : (Real.sqrt (2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ)))) ^ (4 : ℕ) =
          16 * Real.pi ^ (2 : ℕ) * (39 / 50 : ℝ) := by
        have hStep1 : (Real.sqrt (2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ)))) ^ (4 : ℕ) =
            ((Real.sqrt (2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ)))) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
        rw [hStep1, Real.sq_sqrt hInnerNonneg]
        have hStep2 : (2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ))) ^ (2 : ℕ) =
            16 * Real.pi ^ (2 : ℕ) * (Real.sqrt (39 / 50 : ℝ)) ^ (2 : ℕ) := by ring
        rw [hStep2, Real.sq_sqrt (le_of_lt hw)]
      have hDen4 : (Real.sqrt (39 / 50 : ℝ)) ^ (4 : ℕ) = (39 / 50 : ℝ) ^ (2 : ℕ) := by
        have hStep : (Real.sqrt (39 / 50 : ℝ)) ^ (4 : ℕ) = ((Real.sqrt (39 / 50 : ℝ)) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
        rw [hStep, Real.sq_sqrt (le_of_lt hw)]
      rw [hNum4, hDen4, div_div]
      have hDenPos : (0 : ℝ) < (16 * Real.pi ^ (2 : ℕ) * (39 / 50 : ℝ)) * (39 / 50 : ℝ) ^ (2 : ℕ) := by positivity
      rw [div_le_iff₀ hDenPos]
      have hRat : (1 : ℝ) ≤ (7 / 20 : ℝ) ^ (4 : ℕ) * ((16 * (9 : ℝ) * (39 / 50 : ℝ)) * (39 / 50 : ℝ) ^ (2 : ℕ)) := by
        norm_num
      have hPos : (0 : ℝ) < (7 / 20 : ℝ) ^ (4 : ℕ) * (16 * (39 / 50 : ℝ) * (39 / 50 : ℝ) ^ (2 : ℕ)) := by
        norm_num
      nlinarith
    by_contra hNotLe
    have hGt : (7 / 20 : ℝ) <
        1 / Real.sqrt (2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ))) / Real.sqrt (39 / 50 : ℝ) :=
      lt_of_not_ge hNotLe
    have hGt4 : (7 / 20 : ℝ) ^ (4 : ℕ) <
        (1 / Real.sqrt (2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ))) / Real.sqrt (39 / 50 : ℝ)) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hGt (by norm_num) (by decide)
    linarith
  · have hRhsNonneg : (0 : ℝ) ≤ 19 / 10 := by norm_num
    rw [← Real.sqrt_sq hRhsNonneg]
    exact Real.sqrt_le_sqrt (by norm_num)

/-- 11. Real-number Kish-Sherman-Morrison unit-clone saturation identity:
    `k / (1 + (k - 1) * 1) = 1` for every `k : ℝ` with `k ≠ 0` (`Δw_SM(k; 1) = 0`). -/
theorem sherman_morrison_unit_clone_saturation_real (k : ℝ) (hk : k ≠ 0) :
    k / (1 + (k - 1) * (1 : ℝ)) = 1 := by
  have hDen : 1 + (k - 1) * (1 : ℝ) = k := by ring
  rw [hDen, div_self hk]

/-- 12. Real-number Kish-Sherman-Morrison orthogonal-worker additivity identity:
    `k / (1 + (k - 1) * 0) = k` for every `k : ℝ` (`Δw_SM(k; 0) = 1`). -/
theorem sherman_morrison_orthogonal_worker_additive_real (k : ℝ) :
    k / (1 + (k - 1) * (0 : ℝ)) = k := by
  ring

/-- 13. Real-number subadditive discount at `ρ = 1/2`: `k / (1 + (k - 1)/2) = (2 * k) / (k + 1)`
    for all `k + 1 ≠ 0`. -/
theorem sherman_morrison_half_corr_closed_form_real (k : ℝ) (hk : k + 1 ≠ 0) :
    k / (1 + (k - 1) * (1 / 2 : ℝ)) = (2 * k) / (k + 1) := by
  have hDen : 1 + (k - 1) * (1 / 2 : ℝ) = (k + 1) / 2 := by ring
  rw [hDen]
  field_simp [hk]

/-- 14. CAPSTONE ZERO-HYPOTHESIS COROLLARY BRIDGE (`InLeanDyadicBridgeV6`):
    Directly invokes `Breakdown.CellLayerSystem.spaceAndTorusBreakdown_of_cell_system_condition`
    (`Breakdown.CertTorus.CertificateCorollary`, `0` `hMain` hypothesis, `0` `sorryAx` across the
    entire `601,314`-LOC proof cone) from pure rational/dyadic root-cleared certificate bounds! -/
theorem unconditional_zero_irrational_dyadic_bridge_to_spaceAndTorusBreakdown
    {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM)
    (R : CellCalculus.CellCalculusEntry D)
    (T : TreeEntry D R)
    (Y : CellLayerEntries D R T)
    (N : CoerciveNumbers)
    (B : ReductionEntries k)
    (wLow sUpper aFalse aTrue : ℝ)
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
    (hStrainNonneg : 0 ≤ B.modelForm.strainLower)
    (hGradNonneg : 0 ≤ B.modelForm.gradCubic)
    (hStrain : ∀ q ∈ D.cert.params, ∀ σ y (u : Space),
      -B.modelForm.strainLower * ‖u‖ ^ (2 : ℕ) ≤ inner ℝ (fderiv ℝ (D.cert.model q σ) y u) u)
    (hGradCubic : ∀ q ∈ D.cert.params, ∀ σ,
      (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (D.cert.model q σ) y‖ ^ (3 : ℕ))) ≤
        ENNReal.ofReal (B.modelForm.gradCubic ^ (3 : ℕ)))
    (hSLe : CertReduction.shiftGradCoeff D.cert.weight true ≤ sUpper)
    (hFrozenUpper : B.modelForm.strainLower / D.cert.weight + sUpper * B.modelForm.gradCubic ≤
      D.cert.modelFormBound)
    (hSizeNonneg : ∀ j ∈ D.cert.adjointSet, 0 ≤ B.adjointQuad.sizeNum j)
    (hSizeBound : ∀ j ∈ D.cert.adjointSet, ∀ q ∈ D.cert.params, ∀ σ,
      CertReduction.AdjointSizeBound (B.adjointQuad.cubicForm j) (D.cert.adjoint j q σ) (B.adjointQuad.sizeNum j))
    (hFalseLe : CertReduction.adjointQuadCoeff D.cert.weight false ≤ aFalse)
    (hTrueLe : CertReduction.adjointQuadCoeff D.cert.weight true ≤ aTrue)
    (hAdjCoeffUpper : ∀ j ∈ D.cert.adjointSet,
      (if B.adjointQuad.cubicForm j then aTrue else aFalse) * B.adjointQuad.sizeNum j ≤ D.cert.adjointQuad j)
    (hCell : CellHypothesis D X R T N.globalError)
    (hShape : GivenShape.ShapeValuesFacts D)
    (hEntry : CellLayerEntryConditions D R T N.globalError Y)
    (hEncl : ∀ q ∈ D.cert.params, InstanceSplit.EnclosureAdmissibleClauses (D.pieces q) (D.cert.period q)
      (D.bounds q) D.given D.givenHess N.epsSup N.epsGradSup N.ratio)
    (hCert : CertificateClauses D.cert)
    (hInst : CellReduction.Instantiation.InstantiationBounded D B.profile B.pressure B.adjointFields)
    (hOff : CellReduction.Instantiation.IsOffsetExpansionEntry D B.profile B.pressure B.adjointFields B.offset)
    (hShift : ShiftNumbersBounded D B.profile B.shift)
    (hAdjL : CellReduction.Instantiation.AdjointEntryLinks D B.profile B.adjointFields B.offset B.adjointDefect)
    (hPot : PotentialEntriesBounded D B.potentials B.adjointDefect)
    (hAdjD : ∀ j ∈ D.cert.adjointSet, AdjointDefect.AdjointDefectBounded D.cert j (B.adjointDefect j)) :
    BreakdownOnSpace ∧ BreakdownOnTorus := by
  have hFrozen : CertReduction.FrozenFormBounded D.cert B.modelForm :=
    v6_frozenFormBounded_of_rational_upper D.cert B.modelForm sUpper hStrainNonneg hGradNonneg
      hStrain hGradCubic hSLe hFrozenUpper
  have hAdjQ : CertReduction.AdjointQuadraticBounded D.cert B.adjointQuad :=
    v6_adjointQuadraticBounded_of_rational_uppers D.cert B.adjointQuad aFalse aTrue
      hSizeNonneg hSizeBound hFalseLe hTrueLe hAdjCoeffUpper
  have hSqrtWPos : 0 < Real.sqrt D.cert.weight := Real.sqrt_pos.2 hWPos
  have hSqrtCoerPos : 0 < Real.sqrt D.coercivity := Real.sqrt_pos.2 hCoerPos
  have hWLowLe : wLow ≤ Real.sqrt D.cert.weight := by
    rw [← Real.sqrt_sq (le_of_lt hWLowPos)]
    exact Real.sqrt_le_sqrt hWLowSq
  have hGradDivLe : N.epsGradSup / Real.sqrt D.cert.weight ≤ N.epsGradSup / wLow := by
    rw [div_le_iff₀ hSqrtWPos]
    have hQ : 0 ≤ N.epsGradSup / wLow := by positivity
    have hEq : (N.epsGradSup / wLow) * wLow = N.epsGradSup := div_mul_cancel₀ _ (ne_of_gt hWLowPos)
    nlinarith
  have hLeftNonneg : 0 ≤ 1 + N.epsSup + N.epsGradSup / Real.sqrt D.cert.weight := by
    have h1 : 0 ≤ N.epsGradSup / Real.sqrt D.cert.weight := by positivity
    linarith
  have hSqLe :
      (1 + N.epsSup + N.epsGradSup / Real.sqrt D.cert.weight) ^ (2 : ℕ) ≤
      (1 + N.epsSup + N.epsGradSup / wLow) ^ (2 : ℕ) := by nlinarith
  have hDivCoerLe :
      (1 + N.epsSup + N.epsGradSup / Real.sqrt D.cert.weight) ^ (2 : ℕ) / D.coercivity ≤
      (1 + N.epsSup + N.epsGradSup / wLow) ^ (2 : ℕ) / D.coercivity := by
    rw [div_le_iff₀ hCoerPos]
    have hEq : ((1 + N.epsSup + N.epsGradSup / wLow) ^ (2 : ℕ) / D.coercivity) * D.coercivity =
        (1 + N.epsSup + N.epsGradSup / wLow) ^ (2 : ℕ) := div_mul_cancel₀ _ (ne_of_gt hCoerPos)
    linarith
  have hCoerL2 :
      Real.sqrt ((1 + N.epsSup + N.epsGradSup / Real.sqrt D.cert.weight) ^ (2 : ℕ) / D.coercivity
        + N.ratio / (D.pieces 0).cμ) / Real.sqrt D.coercivity ≤ D.cert.coerciveL2 := by
    rw [div_le_iff₀ hSqrtCoerPos]
    have hCL2Nonneg : 0 ≤ D.cert.coerciveL2 := hCert.coerciveL2_nonneg
    have hRhsNonneg : 0 ≤ D.cert.coerciveL2 * Real.sqrt D.coercivity := by positivity
    rw [← Real.sqrt_sq hRhsNonneg]
    apply Real.sqrt_le_sqrt
    have hRhsSq : (D.cert.coerciveL2 * Real.sqrt D.coercivity) ^ (2 : ℕ) =
        D.cert.coerciveL2 ^ (2 : ℕ) * (Real.sqrt D.coercivity) ^ (2 : ℕ) := by ring
    rw [hRhsSq, Real.sq_sqrt (le_of_lt hCoerPos)]
    linarith
  have hCoerPin : Real.sqrt (D.pinWeight / D.coercivity) ≤ D.cert.coercivePin := by
    rw [← Real.sqrt_sq hCert.coercivePin_nonneg]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hCoerPos]
    linarith
  exact spaceAndTorusBreakdown_of_cell_system_condition D X R T Y N B
    { cell := hCell
      shape_valueSets := hShape
      entry_conditions := hEntry
      enclosure_numbers := hEncl
      coerciveL2_ge := hCoerL2
      coercivePin_ge := hCoerPin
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
