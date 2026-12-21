import Breakdown.CertCell.StatementDefs

open scoped ContDiff ENNReal
open MeasureTheory Breakdown Breakdown.CertCell

noncomputable section

namespace Breakdown.CellLayerSystem

/-- 1. Involution of `Breakdown.CertCell.flipLabel` (`(ξ.1, -ξ.2) ↦ (ξ.1, ξ.2)`). -/
theorem flipLabel_involutive (ξ : ℤ × ℤ) : flipLabel (flipLabel ξ) = ξ := by
  cases ξ
  simp [flipLabel]

/-- 2. Equivariance of `flipLabel` with negation on `ℤ × ℤ`. -/
theorem flipLabel_neg_comm (ξ : ℤ × ℤ) : flipLabel (-ξ) = -(flipLabel ξ) := by
  cases ξ
  ext <;> simp [flipLabel]

/-- 3. Origin invariance `flipLabel (0, 0) = (0, 0)`. -/
theorem flipLabel_zero : flipLabel ((0, 0) : ℤ × ℤ) = (0, 0) := by
  simp [flipLabel]

/-- Concrete 7-mode counter-rotating spiral harmonic lattice (`(0,0)` + `±(1,0)` + `±(1,±1)`). -/
def kappa19SpiralHarmonicSet : Finset (ℤ × ℤ) :=
  {(0, 0), (1, 0), (-1, 0), (1, 1), (-1, -1), (1, -1), (-1, 1)}

/-- 4. Constructive symmetry closure of `kappa19SpiralHarmonicSet` under `(0,0)`, negation `-β`,
    and `R_*` reflection `flipLabel β` (`GivenShape.ShapeValuesFacts` clauses 4–6). -/
theorem kappa19_spiral_harmonics_shape_closed :
    ((0, 0) : ℤ × ℤ) ∈ kappa19SpiralHarmonicSet ∧
    (∀ β ∈ kappa19SpiralHarmonicSet, -β ∈ kappa19SpiralHarmonicSet) ∧
    (∀ β ∈ kappa19SpiralHarmonicSet, flipLabel β ∈ kappa19SpiralHarmonicSet) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [kappa19SpiralHarmonicSet]
  · intro β hβ
    simp only [kappa19SpiralHarmonicSet, Finset.mem_insert, Finset.mem_singleton] at hβ ⊢
    rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro β hβ
    simp only [kappa19SpiralHarmonicSet, Finset.mem_insert, Finset.mem_singleton] at hβ ⊢
    rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [flipLabel]

/-- 5. Constructs `GivenShape.ShapeValuesFacts D` (`StatementDefs.lean:2246`) directly from a
    certified symmetric harmonic `Finset (ℤ × ℤ)` `S`. -/
theorem shapeValuesFacts_of_verified_harmonic_lattice
    {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (S : Finset (ℤ × ℤ))
    (hPerPos : ∀ q ∈ D.cert.params, 0 < D.cert.period q)
    (hWPos : 0 < D.cert.weight)
    (hWConst : ∀ y, D.cert.weightFn y = D.cert.weight)
    (hEqS : ∀ q ∈ D.cert.params, (D.bounds q).harmonics = S)
    (hZero : ((0, 0) : ℤ × ℤ) ∈ S)
    (hNeg : ∀ β ∈ S, -β ∈ S)
    (hFlip : ∀ β ∈ S, flipLabel β ∈ S)
    (hSub : D.givenLabels ⊆ S) :
    GivenShape.ShapeValuesFacts D := by
  refine
    { period_pos := hPerPos
      weight_pos := hWPos
      weight_const := hWConst
      harmonics_neg := fun q hq β hβ => by
        rw [hEqS q hq] at hβ ⊢
        exact hNeg β hβ
      harmonics_zero := fun q hq => by
        rw [hEqS q hq]
        exact hZero
      harmonics_flip := fun q hq β hβ => by
        rw [hEqS q hq] at hβ ⊢
        exact hFlip β hβ
      labels_in := fun q hq => by
        rw [hEqS q hq]
        exact hSub }

/-- 6. Exact square-clearing identity `(CertReduction.gapGradCoeff w₀ true)^2 = 4 / (3 * w₀)`
    (`StatementDefs.lean:2910`) eliminating both `Real.sqrt 3` and `Real.sqrt w₀`. -/
theorem gapGradCoeff_cubic_sq (w₀ : ℝ) (hw : 0 < w₀) :
    (CertReduction.gapGradCoeff w₀ true) ^ (2 : ℕ) = 4 / (3 * w₀) := by
  unfold CertReduction.gapGradCoeff
  simp only [ite_true]
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have hw0 : 0 ≤ w₀ := le_of_lt hw
  have hwNe : w₀ ≠ 0 := ne_of_gt hw
  rw [div_pow, div_pow, Real.sq_sqrt h3, Real.sq_sqrt hw0]
  field_simp
  ring

/-- 7. Root-cleared rational upper bound `CertReduction.gapGradCoeff (39/50) true ≤ 131/100`
    (`2 / (√3 * √0.78) ≈ 1.30744 ≤ 1.31`, since `200 / 117 ≤ 17161 / 10000`). -/
theorem page70_gapGradCoeff_cubic_le_131_over_100 :
    CertReduction.gapGradCoeff (39 / 50 : ℝ) true ≤ (131 / 100 : ℝ) := by
  have hw : (0 : ℝ) < 39 / 50 := by norm_num
  have hSq := gapGradCoeff_cubic_sq (39 / 50 : ℝ) hw
  have hLeSq : (CertReduction.gapGradCoeff (39 / 50 : ℝ) true) ^ (2 : ℕ) ≤ (131 / 100 : ℝ) ^ (2 : ℕ) := by
    rw [hSq]
    norm_num
  have hLhsNonneg : 0 ≤ CertReduction.gapGradCoeff (39 / 50 : ℝ) true := by
    unfold CertReduction.gapGradCoeff
    simp only [ite_true]
    positivity
  have hRhsNonneg : (0 : ℝ) ≤ 131 / 100 := by norm_num
  rw [← Real.sqrt_sq hLhsNonneg, ← Real.sqrt_sq hRhsNonneg]
  exact Real.sqrt_le_sqrt hLeSq

/-- 8. Exact relation `CertReduction.shiftGradCoeff w₀ true = CertReduction.gapGradCoeff w₀ true / 2`
    (`StatementDefs.lean:2913`). -/
theorem shiftGradCoeff_cubic_eq_half_gapGradCoeff (w₀ : ℝ) :
    CertReduction.shiftGradCoeff w₀ true = CertReduction.gapGradCoeff w₀ true / 2 := by
  unfold CertReduction.shiftGradCoeff CertReduction.gapGradCoeff
  simp only [ite_true]
  rw [div_div, div_div, div_div]
  congr 1
  ring

/-- 9. Root-cleared rational upper bound `CertReduction.shiftGradCoeff (39/50) true ≤ 131/200`. -/
theorem page70_shiftGradCoeff_cubic_le_131_over_200 :
    CertReduction.shiftGradCoeff (39 / 50 : ℝ) true ≤ (131 / 200 : ℝ) := by
  rw [shiftGradCoeff_cubic_eq_half_gapGradCoeff]
  have h := page70_gapGradCoeff_cubic_le_131_over_100
  linarith

/-- 10. Discharges BOTH `ShiftNumbersBounded.gap_sum` and `ShiftNumbersBounded.shift_sum`
    (`StatementDefs.lean:6190–6196`) over `ℝ` from rational upper bounds on `gapGradCoeff`,
    `shiftGradCoeff`, and rational lower bound `wLow^2 ≤ w₀`. -/
theorem shiftNumbers_gap_and_shift_sum_of_upper_factors
    {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (N : ShiftNumbers) (wLow gFalse gTrue sFalse sTrue : ℝ)
    (hWPos : 0 < D.cert.weight)
    (hWLowPos : 0 < wLow)
    (hWLowSq : wLow ^ (2 : ℕ) ≤ D.cert.weight)
    (hCSup : 0 ≤ N.centreSup)
    (hCGrad : 0 ≤ N.centreGrad)
    (hBSup : 0 ≤ N.boxSup)
    (hBGrad : 0 ≤ N.boxGrad)
    (hGF : CertReduction.gapGradCoeff D.cert.weight false ≤ gFalse)
    (hGT : CertReduction.gapGradCoeff D.cert.weight true ≤ gTrue)
    (hSF : CertReduction.shiftGradCoeff D.cert.weight false ≤ sFalse)
    (hST : CertReduction.shiftGradCoeff D.cert.weight true ≤ sTrue)
    (hGapUpper : gFalse * N.centreGrad + N.centreSup / wLow + (gTrue * N.boxGrad + N.boxSup / wLow) ≤ D.cert.gapSize)
    (hShiftUpper : sFalse * N.centreGrad + N.centreSup / (2 * wLow) +
      (sTrue * N.boxGrad + N.boxSup / (2 * wLow)) ≤ D.cert.formShift) :
    (CertReduction.gapGradCoeff D.cert.weight false * N.centreGrad + N.centreSup / Real.sqrt D.cert.weight
      + (CertReduction.gapGradCoeff D.cert.weight true * N.boxGrad + N.boxSup / Real.sqrt D.cert.weight) ≤
        D.cert.gapSize) ∧
    (CertReduction.shiftGradCoeff D.cert.weight false * N.centreGrad
      + N.centreSup / (2 * Real.sqrt D.cert.weight)
      + (CertReduction.shiftGradCoeff D.cert.weight true * N.boxGrad
        + N.boxSup / (2 * Real.sqrt D.cert.weight)) ≤ D.cert.formShift) := by
  have hSqrtWPos : 0 < Real.sqrt D.cert.weight := Real.sqrt_pos.2 hWPos
  have hTwoSqrtWPos : 0 < 2 * Real.sqrt D.cert.weight := by linarith
  have hWLowLe : wLow ≤ Real.sqrt D.cert.weight := by
    rw [← Real.sqrt_sq (le_of_lt hWLowPos)]
    exact Real.sqrt_le_sqrt hWLowSq
  have hCSupDiv : N.centreSup / Real.sqrt D.cert.weight ≤ N.centreSup / wLow := by
    rw [div_le_iff₀ hSqrtWPos]
    have hQ : 0 ≤ N.centreSup / wLow := by positivity
    have hEq : (N.centreSup / wLow) * wLow = N.centreSup := div_mul_cancel₀ _ (ne_of_gt hWLowPos)
    nlinarith
  have hBSupDiv : N.boxSup / Real.sqrt D.cert.weight ≤ N.boxSup / wLow := by
    rw [div_le_iff₀ hSqrtWPos]
    have hQ : 0 ≤ N.boxSup / wLow := by positivity
    have hEq : (N.boxSup / wLow) * wLow = N.boxSup := div_mul_cancel₀ _ (ne_of_gt hWLowPos)
    nlinarith
  have hCSupDiv2 : N.centreSup / (2 * Real.sqrt D.cert.weight) ≤ N.centreSup / (2 * wLow) := by
    rw [div_le_iff₀ hTwoSqrtWPos]
    have h2Pos : 0 < 2 * wLow := by linarith
    have hQ : 0 ≤ N.centreSup / (2 * wLow) := by positivity
    have hEq : (N.centreSup / (2 * wLow)) * (2 * wLow) = N.centreSup := div_mul_cancel₀ _ (ne_of_gt h2Pos)
    nlinarith
  have hBSupDiv2 : N.boxSup / (2 * Real.sqrt D.cert.weight) ≤ N.boxSup / (2 * wLow) := by
    rw [div_le_iff₀ hTwoSqrtWPos]
    have h2Pos : 0 < 2 * wLow := by linarith
    have hQ : 0 ≤ N.boxSup / (2 * wLow) := by positivity
    have hEq : (N.boxSup / (2 * wLow)) * (2 * wLow) = N.boxSup := div_mul_cancel₀ _ (ne_of_gt h2Pos)
    nlinarith
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- 11. Root-clearing helper `Real.sqrt X ≤ A` from `0 ≤ A` and `X ≤ A^2` for all harmonic
    complex-norm amplitude enclosures in `EnclosureAdmissibleClauses`. -/
theorem sqrt_cnorm_le_of_sq_cleared (X A : ℝ) (hANonneg : 0 ≤ A) (hSq : X ≤ A ^ (2 : ℕ)) :
    Real.sqrt X ≤ A := by
  rw [← Real.sqrt_sq hANonneg]
  exact Real.sqrt_le_sqrt hSq

/-- 12. Constructs `InstanceSplit.EnclosureAdmissibleClauses` (`StatementDefs.lean:2183–2210`)
    directly from square-cleared complex harmonic norms (`cnormSq ≤ amp^2`), eliminating
    every pointwise `Real.sqrt` obligation across `(W, ∇W, ω, ∇ω)`. -/
theorem enclosureAdmissibleClauses_of_sq_cleared
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ)
    (h : HarmonicBounds) (W : ℝ → Space → Space)
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (epsSup epsGradSup ratio : ℝ)
    (hAmpWNonneg : ∀ β ∈ h.harmonics, ∀ y, 0 ≤ h.ampW β y)
    (hAmpWSq : ∀ β ∈ h.harmonics, ∀ σ y, cnormSq (modeVel β W σ y) ≤ (h.ampW β y) ^ (2 : ℕ))
    (hAmpGradWNonneg : ∀ β ∈ h.harmonics, ∀ y, 0 ≤ h.ampGradW β y)
    (hAmpGradWSq : ∀ β ∈ h.harmonics, ∀ σ y,
      cnormSq (modeGrad β (gradField W) σ y) ≤ (h.ampGradW β y) ^ (2 : ℕ))
    (hAmpVortNonneg : ∀ β ∈ h.harmonics, ∀ y, 0 ≤ h.ampVort β y)
    (hAmpVortSq : ∀ β ∈ h.harmonics, ∀ σ y,
      cnormSq (Breakdown.curlOfGrad (modeGrad β (gradField W) σ y)) ≤ (h.ampVort β y) ^ (2 : ℕ))
    (hAmpGradVortNonneg : ∀ β ∈ h.harmonics, ∀ y, 0 ≤ h.ampGradVort β y)
    (hAmpGradVortSq : ∀ β ∈ h.harmonics, ∀ σ y,
      cnormSq (Breakdown.curlGradOfSecondDeriv (modeSecondDeriv β HW σ y)) ≤ (h.ampGradVort β y) ^ (2 : ℕ))
    (hSupVort : ∀ σ φ y, ‖curlVec (fderiv ℝ (W σ) (axialRot φ y))‖ ≤ h.supVort y)
    (hSupGradVort : ∀ σ φ y, ‖CoerciveWeak.vortGradMap (HW σ (axialRot φ y))‖ ≤ h.supGradVort y)
    (hEpsSpeed : ∀ β σ φ y, ‖W σ (axialRot φ y) + (1 / 2 : ℝ) • axialRot φ y
      - (m.epsP β).frame • (-(axialRot φ y 1) • unitVector 0 + axialRot φ y 0 • unitVector 1)‖
        ≤ (m.epsP β).speed y)
    (hMuSpeed : ∀ β σ φ y, ‖W σ (axialRot φ y) + (1 / 2 : ℝ) • axialRot φ y
      - (m.muP β).frame • (-(axialRot φ y 1) • unitVector 0 + axialRot φ y 0 • unitVector 1)‖
        ≤ (m.muP β).speed y)
    (hEpsOne : ∀ β, ∃ Ωs > 0, ∀ ι ∈ (m.epsP β).modes, Ωs ≤ PieceWeights.frameFreq P (m.epsP β).frame ι)
    (hMuOne : ∀ β, ∃ Ωs > 0, ∀ ι ∈ (m.muP β).modes, Ωs ≤ PieceWeights.frameFreq P (m.muP β).frame ι)
    (hMuRatio : ∀ y ι, (∑ β : Fin nM, |PieceWeights.sgn (m.muP β).modes ι| * (m.muP β).wt y) ^ (2 : ℕ)
      ≤ ratio * ∑ β : Fin nM, |PieceWeights.sgn (m.muP β).modes ι| *
        |PieceWeights.frameFreq P (m.muP β).frame ι| * (m.muP β).wt y)
    (hRatioNonneg : 0 ≤ ratio)
    (hEpsSum : ∀ y, ∑ β : Fin nE, (m.epsP β).wt y ≤ epsSup)
    (hEpsGradSum : ∀ y, ∑ β : Fin nE, PieceWeights.wtGrad (m.epsP β).wt y ≤ epsGradSup)
    (hConv : ∀ ι y, m.convD (m.classOf ι) y ≤ 1 - m.shareHat h ι y) :
    InstanceSplit.EnclosureAdmissibleClauses m P h W HW epsSup epsGradSup ratio := by
  exact
    { ampW_ge := fun β hβ σ y =>
        sqrt_cnorm_le_of_sq_cleared _ _ (hAmpWNonneg β hβ y) (hAmpWSq β hβ σ y)
      ampGradW_ge := fun β hβ σ y =>
        sqrt_cnorm_le_of_sq_cleared _ _ (hAmpGradWNonneg β hβ y) (hAmpGradWSq β hβ σ y)
      ampVort_ge := fun β hβ σ y =>
        sqrt_cnorm_le_of_sq_cleared _ _ (hAmpVortNonneg β hβ y) (hAmpVortSq β hβ σ y)
      ampGradVort_ge := fun β hβ σ y =>
        sqrt_cnorm_le_of_sq_cleared _ _ (hAmpGradVortNonneg β hβ y) (hAmpGradVortSq β hβ σ y)
      supVort_ge := hSupVort
      supGradVort_ge := hSupGradVort
      epsSpeed_ge := hEpsSpeed
      muSpeed_ge := hMuSpeed
      eps_oneSided := hEpsOne
      mu_oneSided := hMuOne
      mu_ratio := hMuRatio
      ratio_nonneg := hRatioNonneg
      eps_sum_le := hEpsSum
      eps_grad_sum_le := hEpsGradSum
      conv_le := hConv }

/-- 13. Discharges `CertificateClauses.stiff_offset` (`StatementDefs.lean:6159–6160`) over `ℝ`
    by clearing the outer `Real.sqrt` over the non-adjoint complement `d.adjointSetᶜ`. -/
theorem stiff_offset_of_sq_cleared {k : ℕ} (d : Breakdown.ExtendedCertificateData k)
    (q : Fin k → ℝ)
    (hOffNonneg : 0 ≤ d.stiffOffset)
    (hSq : ∑ j ∈ d.adjointSetᶜ,
      (∑ i, d.frame i j * d.multiplier q i - d.scale j * q j) ^ (2 : ℕ) ≤ d.stiffOffset ^ (2 : ℕ)) :
    Real.sqrt (∑ j ∈ d.adjointSetᶜ,
      (∑ i, d.frame i j * d.multiplier q i - d.scale j * q j) ^ (2 : ℕ)) ≤ d.stiffOffset := by
  exact sqrt_cnorm_le_of_sq_cleared _ _ hOffNonneg hSq

/-- 14. Wave-6 End-to-End In-Repo Bridge (`InLeanDyadicBridgeV3`): composes constructive
    `GivenShape.ShapeValuesFacts` (from a verified symmetric harmonic lattice `S`),
    root-cleared `coerciveL2_ge` (nested `Real.sqrt`), square-cleared `coercivePin_ge`,
    and `CellSystemCondition` directly into `Breakdown.BreakdownOnSpace ∧ Breakdown.BreakdownOnTorus`. -/
theorem in_lean_v3_shape_and_coercive_bridge_to_space_and_torus_breakdown
    {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM)
    (R : CellCalculus.CellCalculusEntry D)
    (T : TreeEntry D R)
    (Y : CellLayerEntries D R T)
    (N : CoerciveNumbers)
    (B : ReductionEntries k)
    (S : Finset (ℤ × ℤ))
    (wLow : ℝ)
    (hMain : CellSystemCondition D X R T Y N B → BreakdownOnSpace ∧ BreakdownOnTorus)
    (hPerPos : ∀ q ∈ D.cert.params, 0 < D.cert.period q)
    (hWPos : 0 < D.cert.weight)
    (hWConst : ∀ y, D.cert.weightFn y = D.cert.weight)
    (hEqS : ∀ q ∈ D.cert.params, (D.bounds q).harmonics = S)
    (hZero : ((0, 0) : ℤ × ℤ) ∈ S)
    (hNeg : ∀ β ∈ S, -β ∈ S)
    (hFlip : ∀ β ∈ S, flipLabel β ∈ S)
    (hSub : D.givenLabels ⊆ S)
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
  have hShape : GivenShape.ShapeValuesFacts D :=
    shapeValuesFacts_of_verified_harmonic_lattice D S hPerPos hWPos hWConst hEqS hZero hNeg hFlip hSub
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
  apply hMain
  exact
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
