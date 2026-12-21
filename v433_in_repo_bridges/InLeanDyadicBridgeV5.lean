import Breakdown.CertCell.StatementDefs

open scoped ContDiff ENNReal
open MeasureTheory Matrix Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape

noncomputable section

namespace Breakdown.CellLayerSystem

/-- 1. Square-cleared elimination of the irrational square root `Real.sqrt (7 / 2)` in
    `CellLayerEntryConditions.exterior_stretch_const` (`StatementDefs.lean:5884`). -/
theorem exterior_stretch_const_of_sq_cleared (c : ℝ) (hc : 0 ≤ c)
    (hSq : (7 / 2 : ℝ) ≤ c ^ (2 : ℕ)) :
    Real.sqrt (7 / 2 : ℝ) ≤ c := by
  rw [← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt hSq

/-- 2. Concrete rational witness `Real.sqrt (7 / 2) ≤ 19 / 10` (`1.87082869... ≤ 1.9`). -/
theorem exterior_stretch_sqrt_7_over_2_le_19_over_10 :
    Real.sqrt (7 / 2 : ℝ) ≤ (19 / 10 : ℝ) :=
  exterior_stretch_const_of_sq_cleared (19 / 10 : ℝ) (by norm_num) (by norm_num)

/-- 3. Exact dyadic-to-rational normalization of `CellHypothesis.rowWeightMax_eq`
    (`StatementDefs.lean:4391`: `400 * (1 + 2^(-18)) = 6553625 / 16384`). -/
theorem rowWeightMax_dyadic_eq_rational :
    (400 : ℝ) * (1 + (2 : ℝ) ^ (-18 : ℤ)) = (6553625 / 16384 : ℝ) := by
  norm_num

/-- 4. Positivity and unit-interval bounds on the canonical `CellHypothesis` constants
    `weightFn = 39/50`, `coercivity = 3/50`, `pinWeight = 1000` (`StatementDefs.lean:4395–4397`). -/
theorem cell_hypothesis_canonical_constants_exact :
    (0 : ℝ) < (39 / 50 : ℝ) ∧ (39 / 50 : ℝ) < 1 ∧
    (0 : ℝ) < (3 / 50 : ℝ) ∧ (0 : ℝ) < (1000 : ℝ) := by
  norm_num

/-- 5. Exact signed null-pair quadratic-form cancellation directly on `TreeEntry.leafForm`
    (`StatementDefs.lean:4289–4290`): `.inl (.inr (p, true))` and `.inl (.inr (p, false))`
    sum identically to the zero matrix. -/
theorem treeEntry_nullPair_leafForm_add_cancel
    {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM}
    {R : CellCalculus.CellCalculusEntry D} (T : TreeEntry D R) (p : T.NullPair) :
    T.leafForm (.inl (.inr (p, true))) + T.leafForm (.inl (.inr (p, false))) = 0 := by
  dsimp [TreeEntry.leafForm]
  simp

/-- 6. Structural node routing identities on `TreeEntry.leafForm` and `TreeEntry.leafNode`
    (`StatementDefs.lean:4285–4298`). -/
theorem treeEntry_globalLeaf_and_creditNode_routing
    {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM}
    {R : CellCalculus.CellCalculusEntry D} (T : TreeEntry D R) :
    T.leafForm (.inl (.inl none)) = T.globalLeaf ∧
    T.leafNode (.inl (.inl none)) = T.globalNode ∧
    (∀ j : Fin R.creditCount, T.leafNode (.inr j) = T.creditNode j) := by
  refine ⟨rfl, rfl, fun _ => rfl⟩

/-- 7. Constructs `TreeConditionsGiven D R T` (`StatementDefs.lean:4324–4333`). -/
theorem treeConditionsGiven_of_rooted_enclosure
    {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R)
    (front : T.Node → Matrix (T.Slaved ⊕ T.Free) (T.Slaved ⊕ T.Free) ℝ)
    (hRootParent : T.parent T.root = none)
    (hOnlyRoot : ∀ ν, T.parent ν = none → ν = T.root)
    (hSymm : ∀ K j j', T.pieceNode K j j' = T.pieceNode K j' j)
    (hNodes : ∀ ν, (haveI := T.slavedFintype; haveI := T.freeFintype;
      Certificate.PassesNodeEnclosure (T.tree front) ν))
    (hPivots : (haveI := T.slavedFintype; haveI := T.freeFintype;
      Certificate.PassesPivotCount (T.tree front))) :
    TreeConditionsGiven D R T := by
  exact
    { root_parent := hRootParent
      only_root := hOnlyRoot
      piece_node_symm := hSymm
      node_conditions_given := ⟨front, hNodes, hPivots⟩ }

/-- 8. Constructs `ContinuumConditionsGiven D X` (`StatementDefs.lean:4370–4377`). -/
theorem continuumConditionsGiven_of_witnesses
    {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM)
    (epsSup epsGradSup ratio : ℝ)
    (E : CoefficientEntry C nE nM)
    (hEncl : ∀ q ∈ D.cert.params,
      InstanceSplit.EnclosureAdmissibleClauses (D.pieces q) (D.cert.period q) (D.bounds q)
        D.given D.givenHess epsSup epsGradSup ratio)
    (hFlip : ∀ q ∈ D.cert.params, InstanceSplit.ValuesFlipClauses (D.pieces q) (D.bounds q))
    (hCoef : CoefficientConditions D E) :
    ContinuumConditionsGiven D X := by
  exact
    { enclosure_admissible := ⟨epsSup, epsGradSup, ratio, hEncl⟩
      values_flip := hFlip
      coefficients := ⟨E, hCoef⟩ }

/-- 9. Discharges the `CellHypothesis.pair_surrogate` global error budget (`StatementDefs.lean:4383–4384`)
    from rational/dyadic upper bounds `kappaUpper` and `pairUpper`. -/
theorem pair_surrogate_budget_of_dyadic_uppers
    {n : ℕ} (kappaCost ePair : Fin n → ℝ) (kappaUpper pairUpper e : ℝ)
    (hKappa : ∑ K, kappaCost K ≤ kappaUpper)
    (hPair : ∑ K, ePair K ≤ pairUpper)
    (hBudget : kappaUpper + pairUpper ≤ e) :
    ∑ K, kappaCost K + ∑ K, ePair K ≤ e := by
  linarith

/-- 10. Constructs `CellHypothesis D X R T e` (`StatementDefs.lean:4378–4399`) directly from
    exact rational `X.rowWeightMax = 6553625 / 16384`. -/
theorem cellHypothesis_of_dyadic_normalized_clauses
    {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM)
    (R : CellCalculus.CellCalculusEntry D)
    (T : TreeEntry D R)
    (e : ℝ)
    (hInst : Instance.IsInstanceEntry D X)
    (hCellCond : CellCalculus.CellCalculusConditions D R)
    (hTree : TreeConditionsGiven D R T)
    (hPair : ∃ ePair : Fin D.mesh.count → ℝ, InstancePair.IsPairSurrogate D R X.actuatorModes ePair ∧
      ∑ K, R.kappaCost K + ∑ K, ePair K ≤ e)
    (hCredit : CreditEval.CreditEvalConditions D R)
    (hKappaNonneg : ∀ K, 0 ≤ R.kappaCost K)
    (hCont : ContinuumConditionsGiven D X)
    (hBoundV : ∃ B : GivenShape.BoundValuesEntry D, GivenShape.IsBoundValuesEntry D B)
    (hGivenS : ∃ (F : GivenShape.GivenShapeEntry k) (S : GivenShape.ScaledJetData) (Hs : ℝ),
      GivenShape.IsScaledJetEntry D X F S ∧ GivenShape.ActuatorSupportFacts D F Hs)
    (hRowWeightRat : X.rowWeightMax = (6553625 / 16384 : ℝ))
    (hMesh : IsCellMesh D.mesh)
    (hAzimuth : 3 ≤ D.azimuthOrder)
    (hBox : IsBoxUniform D)
    (hWeightFn : D.cert.weightFn = fun _ => 39 / 50)
    (hCoercivity : D.coercivity = 3 / 50)
    (hPinWeight : D.pinWeight = 1000)
    (hMode : Bridge.IsModeClass D.cert.symmetries D.azimuthOrder) :
    CellHypothesis D X R T e := by
  have hRowEq : X.rowWeightMax = 400 * (1 + 2 ^ (-18 : ℤ)) := by
    rw [hRowWeightRat, ← rowWeightMax_dyadic_eq_rational]
  exact
    { instance_entry := hInst
      cell_conditions := hCellCond
      tree_conditions := hTree
      pair_surrogate := hPair
      credit_evaluations := hCredit
      kappaCost_nonneg := hKappaNonneg
      continuum_conditions_given := hCont
      bound_valueSets := hBoundV
      given_shape := hGivenS
      rowWeightMax_eq := hRowEq
      mesh_valid := hMesh
      azimuth_ge := hAzimuth
      box_uniform := hBox
      weightFn_eq := hWeightFn
      coercivity_eq := hCoercivity
      pinWeight_eq := hPinWeight
      mode_class := hMode }

/-- 11. Constructs `CellLayerEntryConditions D R T e Y` (`StatementDefs.lean:5853–5890`)
    using square-cleared `(7 / 2 : ℝ) ≤ Y.exterior.charges.stretchConst ^ 2` (zero `Real.sqrt`). -/
theorem cellLayerEntryConditions_of_sq_cleared_exterior_stretch
    {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM)
    (R : CellCalculus.CellCalculusEntry D)
    (T : TreeEntry D R)
    (e : ℝ)
    (Y : CellLayerEntries D R T)
    (hCharges : Assembly.EntryChargesRegular D R)
    (hLeaves : ∀ K ι i j, AEStronglyMeasurable (fun p => (R.leaves K).localMatrix ι p i j)
      (volume.restrict (D.mesh.box K).rect) ∧ ∃ c : ℝ, ∀ p ∈ (D.mesh.box K).rect, ‖(R.leaves K).localMatrix ι p i j‖ ≤ c)
    (hPot : PotentialEntryConditions D R Y.assembly Y.coupling (Assembly.InRowRange Y.rows))
    (hPair : Assembly.PairingConditions D R Y.assembly Y.coupling.pairing (Assembly.InRowRange Y.rows))
    (hRows : Assembly.RowConditions D R Y.assembly)
    (hRowFunc : Assembly.RowFunctionalConditions D R Y.assembly Y.coupling (Assembly.InRowRange Y.rows))
    (hTails : Assembly.TailConditions D R Y.assembly)
    (hTop : ∀ K (ι : D.mesh.resolved K) (x : Assembly.CellVars D R K → ℂ), Assembly.InRowRange Y.rows K x →
      CellCert.CellFormula.quadFormValue ((Y.assembly.blocks K).topBlock ι.1) x = Assembly.topValue D R K ι x)
    (hElim : Assembly.EliminationConditions D R Y.assembly (Assembly.InRowRange Y.rows))
    (hGaugeBlind : ∀ K (c : Fin T.gauge.count), (Y.assembly.blocks K).rowMap *ᵥ T.gaugeDir K c = 0)
    (hHeadBlind : ∀ K (ι : D.mesh.resolved K), (Y.assembly.blocks K).rowMap *ᵥ Assembly.headUnit D R K ι.1 = 0)
    (hPressureBlind : ∀ K (d : CellCalculus.CellVar D.mesh K (R.layouts K)),
      Assembly.isPressureDatum ((R.layouts K).layout d.1.1) d.2 = true →
      (∀ j, (Y.assembly.blocks K).potentialKept (Sum.inl (Sum.inl d)) j = 0 ∧
        (Y.assembly.blocks K).potentialKept j (Sum.inl (Sum.inl d)) = 0 ∧
        (Y.assembly.blocks K).pairingKept (Sum.inl (Sum.inl d)) j = 0 ∧
        (Y.assembly.blocks K).pairingKept j (Sum.inl (Sum.inl d)) = 0 ∧
        (Y.assembly.blocks K).top (Sum.inl (Sum.inl d)) j = 0 ∧ (Y.assembly.blocks K).top j (Sum.inl (Sum.inl d)) = 0 ∧
        (Y.coupling.potential K).portForm (Sum.inl (Sum.inl d)) j = 0 ∧
        (Y.coupling.potential K).portForm j (Sum.inl (Sum.inl d)) = 0) ∧
      (∀ ι, (Y.assembly.blocks K).topBlock ι (Sum.inl (Sum.inl d)) = 0 ∧
        ∀ j, (Y.assembly.blocks K).topBlock ι j (Sum.inl (Sum.inl d)) = 0) ∧
      (∀ ι p j, (Y.assembly.blocks K).potentialSource ι (Sum.inl (Sum.inl d)) p j = 0 ∧
        (Y.assembly.blocks K).pairingSource ι (Sum.inl (Sum.inl d)) p j = 0 ∧
        (Y.assembly.blocks K).bandMap ι (Sum.inl (Sum.inl d)) p j = 0))
    (hOffMode : Assembly.IsOffModeCover D R Y.offModes)
    (hExtCover : Assembly.IsExteriorCover D Y.exterior)
    (hStretchNonneg : 0 ≤ Y.exterior.charges.stretchConst)
    (hStretchSqCleared : (7 / 2 : ℝ) ≤ Y.exterior.charges.stretchConst ^ (2 : ℕ))
    (hFar : Assembly.FarFieldConditions D Y.farField)
    (hTreeRows : Assembly.TreeRowConditions D R e T Y.rows)
    (hGaugeKeys : T.GaugeKeyConditions)
    (hRealKeys : T.RealKeyConditions)
    (hGaugeTrans : T.GaugeRowTransport Y.rows.rowVec) :
    CellLayerEntryConditions D R T e Y := by
  exact
    { charges_regular := hCharges
      leaves := hLeaves
      potential := hPot
      pairing := hPair
      rows := hRows
      row_functionals := hRowFunc
      tails := hTails
      top_block := hTop
      elimination := hElim
      rows_gauge_blind := hGaugeBlind
      rows_head_blind := hHeadBlind
      pressure_blind := hPressureBlind
      off_mode_cover := hOffMode
      exterior_cover := hExtCover
      exterior_stretch_const := exterior_stretch_const_of_sq_cleared _ hStretchNonneg hStretchSqCleared
      far_field_given := hFar
      tree_rows := hTreeRows
      gauge_keys := hGaugeKeys
      real_keys := hRealKeys
      gauge_transport := hGaugeTrans }

/-- 12. Real-number proof of critical weak-`L^{3,∞}` Leray radial dilation annihilation:
    `(1/2 + 1/2 r ∂_r)(C / r) = (1/2)(C / r) + (1/2)(r * (-C / r^2)) = 0` for all `r ≠ 0`. -/
theorem critical_leray_inv_r_radial_dilation_zero (C r : ℝ) (hr : r ≠ 0) :
    (1 / 2 : ℝ) * (C / r) + (1 / 2 : ℝ) * (r * (-C / r ^ (2 : ℕ))) = 0 := by
  field_simp [hr]
  ring

/-- 13. Real-number proof of why `O(r^{-4})` clamped profiles (`(1 - σ)^2 ~ r^{-4}`) suffer
    an irreducible `-3/2 * (C / r^4)` far-field backward-DSS Leray dilation residual. -/
theorem subcritical_r_inv_four_radial_dilation_identity (C r : ℝ) (hr : r ≠ 0) :
    (1 / 2 : ℝ) * (C / r ^ (4 : ℕ)) + (1 / 2 : ℝ) * (r * (-4 * C / r ^ (5 : ℕ))) =
      (-3 / 2 : ℝ) * (C / r ^ (4 : ℕ)) := by
  field_simp [hr]
  ring

/-- 14. Wave-8 End-to-End Bridge (`InLeanDyadicBridgeV5`): combines `CellLayerEntryConditions`
    with square-cleared `exterior_stretch_const`, nested-`Real.sqrt` `coerciveL2_ge`, and
    square-cleared `coercivePin_ge` directly into `BreakdownOnSpace ∧ BreakdownOnTorus`. -/
theorem in_lean_v5_complete_zero_irrational_entry_and_cell_bridge_to_space_and_torus_breakdown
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
