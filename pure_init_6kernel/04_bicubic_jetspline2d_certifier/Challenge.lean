set_option linter.unusedVariables false
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BicubicJetSpline2DCertifier

def scale128 : Int := (2 : Int) ^ (128 : Nat)

def bern0 (t S : Int) : Int := (S - t) * (S - t) * (S - t)
def bern1 (t S : Int) : Int := 3 * t * ((S - t) * (S - t))
def bern2 (t S : Int) : Int := 3 * (t * t) * (S - t)
def bern3 (t S : Int) : Int := t * t * t

def hermite1dScaled (f0 d0 f1 d1 t S : Int) : Int :=
  f0 * (bern0 t S + bern1 t S) + d0 * (t * ((S - t) * (S - t))) +
  f1 * (bern2 t S + bern3 t S) - d1 * ((t * t) * (S - t))

structure JetPatch2D where
  f00   : Int
  fx00  : Int
  fy00  : Int
  fxy00 : Int
  f10   : Int
  fx10  : Int
  fy10  : Int
  fxy10 : Int
  f01   : Int
  fx01  : Int
  fy01  : Int
  fxy01 : Int
  f11   : Int
  fx11  : Int
  fy11  : Int
  fxy11 : Int

structure BernPatch3x3 where
  c00 : Int
  c10 : Int
  c20 : Int
  c30 : Int
  c01 : Int
  c11 : Int
  c21 : Int
  c31 : Int
  c02 : Int
  c12 : Int
  c22 : Int
  c32 : Int
  c03 : Int
  c13 : Int
  c23 : Int
  c33 : Int

def hermite2dScaled (J : JetPatch2D) (tx Sx ty Sy : Int) : Int :=
  let rF0  := hermite1dScaled J.f00  J.fx00  J.f10  J.fx10  tx Sx
  let rDy0 := hermite1dScaled J.fy00 J.fxy00 J.fy10 J.fxy10 tx Sx
  let rF1  := hermite1dScaled J.f01  J.fx01  J.f11  J.fx11  tx Sx
  let rDy1 := hermite1dScaled J.fy01 J.fxy01 J.fy11 J.fxy11 tx Sx
  hermite1dScaled rF0 rDy0 rF1 rDy1 ty Sy

def bernPatchOfJets (J : JetPatch2D) : BernPatch3x3 :=
  { c00 := 9 * J.f00
  , c10 := 9 * J.f00 + 3 * J.fx00
  , c20 := 9 * J.f10 - 3 * J.fx10
  , c30 := 9 * J.f10
  , c01 := 9 * J.f00 + 3 * J.fy00
  , c11 := (9 * J.f00 + 3 * J.fy00) + (3 * J.fx00 + J.fxy00)
  , c21 := (9 * J.f10 + 3 * J.fy10) - (3 * J.fx10 + J.fxy10)
  , c31 := 9 * J.f10 + 3 * J.fy10
  , c02 := 9 * J.f01 - 3 * J.fy01
  , c12 := (9 * J.f01 - 3 * J.fy01) + (3 * J.fx01 - J.fxy01)
  , c22 := (9 * J.f11 - 3 * J.fy11) - (3 * J.fx11 - J.fxy11)
  , c32 := 9 * J.f11 - 3 * J.fy11
  , c03 := 9 * J.f01
  , c13 := 9 * J.f01 + 3 * J.fx01
  , c23 := 9 * J.f11 - 3 * J.fx11
  , c33 := 9 * J.f11 }

def bern2dRow (c0 c1 c2 c3 tx Sx : Int) : Int :=
  c0 * bern0 tx Sx + c1 * bern1 tx Sx + c2 * bern2 tx Sx + c3 * bern3 tx Sx

def bern2dEval (C : BernPatch3x3) (tx Sx ty Sy : Int) : Int :=
  bern2dRow C.c00 C.c10 C.c20 C.c30 tx Sx * bern0 ty Sy +
  bern2dRow C.c01 C.c11 C.c21 C.c31 tx Sx * bern1 ty Sy +
  bern2dRow C.c02 C.c12 C.c22 C.c32 tx Sx * bern2 ty Sy +
  bern2dRow C.c03 C.c13 C.c23 C.c33 tx Sx * bern3 ty Sy

@[reducible] def patchBoundedBy (cMin cMax : Int) (C : BernPatch3x3) : Prop :=
  (cMin ≤ C.c00 ∧ C.c00 ≤ cMax) ∧ (cMin ≤ C.c10 ∧ C.c10 ≤ cMax) ∧
  (cMin ≤ C.c20 ∧ C.c20 ≤ cMax) ∧ (cMin ≤ C.c30 ∧ C.c30 ≤ cMax) ∧
  (cMin ≤ C.c01 ∧ C.c01 ≤ cMax) ∧ (cMin ≤ C.c11 ∧ C.c11 ≤ cMax) ∧
  (cMin ≤ C.c21 ∧ C.c21 ≤ cMax) ∧ (cMin ≤ C.c31 ∧ C.c31 ≤ cMax) ∧
  (cMin ≤ C.c02 ∧ C.c02 ≤ cMax) ∧ (cMin ≤ C.c12 ∧ C.c12 ≤ cMax) ∧
  (cMin ≤ C.c22 ∧ C.c22 ≤ cMax) ∧ (cMin ≤ C.c32 ∧ C.c32 ≤ cMax) ∧
  (cMin ≤ C.c03 ∧ C.c03 ≤ cMax) ∧ (cMin ≤ C.c13 ∧ C.c13 ≤ cMax) ∧
  (cMin ≤ C.c23 ∧ C.c23 ≤ cMax) ∧ (cMin ≤ C.c33 ∧ C.c33 ≤ cMax)

def divFloor9 (n : Int) : Int := n / 9
def divCeil9 (n : Int) : Int := (n + 8) / 9

def concreteShearPatch : JetPatch2D :=
  { f00 := 42 * scale128,  fx00 := 15 * scale128,  fy00 := -6 * scale128, fxy00 := 3 * scale128
  , f10 := 58 * scale128,  fx10 := -9 * scale128,  fy10 := -4 * scale128, fxy10 := 2 * scale128
  , f01 := 36 * scale128,  fx01 := 12 * scale128,  fy01 := -8 * scale128, fxy01 := 1 * scale128
  , f11 := 50 * scale128,  fx11 := -6 * scale128,  fy11 := -5 * scale128, fxy11 := 2 * scale128 }

structure AbstractDyadicBundle (P1 P2 P3 P4 P5 P6 : Prop) : Prop where
  meridianSplineEnclosed  : P1
  divergenceFreeExact     : P2
  elimTreePosOnYPerp      : P3
  exteriorConeHardy       : P4
  blockLanczosAndCoercive : P5
  certificateClausesBall  : P6

structure AbstractCellSystemCondition (P1 P2 P3 P4 P5 P6 : Prop) : Prop where
  cellAndExteriorCoercive : P3 ∧ P4 ∧ P5
  instantiationAndSpline  : P1 ∧ P2
  fixedPointClauses       : P6

-- ============================================================================
-- 14 Challenge Theorems
-- ============================================================================

theorem bernstein3_1d_nonneg_and_sum (t S : Int) (ht0 : 0 ≤ t) (htS : t ≤ S) :
    0 ≤ bern0 t S ∧ 0 ≤ bern1 t S ∧ 0 ≤ bern2 t S ∧ 0 ≤ bern3 t S ∧
    bern0 t S + bern1 t S + bern2 t S + bern3 t S = S * S * S := by
  sorry

theorem hermite1d_linear_combination (a b f0 d0 f1 d1 g0 e0 g1 e1 t S : Int) :
    a * hermite1dScaled f0 d0 f1 d1 t S + b * hermite1dScaled g0 e0 g1 e1 t S =
      hermite1dScaled (a * f0 + b * g0) (a * d0 + b * e0) (a * f1 + b * g1) (a * d1 + b * e1) t S := by
  sorry

theorem hermite1d_to_bernstein3_exact (f0 d0 f1 d1 t S : Int) :
    3 * hermite1dScaled f0 d0 f1 d1 t S =
      bern2dRow (3 * f0) (3 * f0 + d0) (3 * f1 - d1) (3 * f1) t S := by
  sorry

theorem bicubic_hermite2d_to_bernstein3x3_identity (J : JetPatch2D) (tx Sx ty Sy : Int) :
    9 * hermite2dScaled J tx Sx ty Sy = bern2dEval (bernPatchOfJets J) tx Sx ty Sy := by
  sorry

theorem bernstein3x3_2d_partition_of_unity_and_nonneg
    (tx Sx ty Sy : Int) (hx0 : 0 ≤ tx) (hxS : tx ≤ Sx) (hy0 : 0 ≤ ty) (hyS : ty ≤ Sy) :
    0 ≤ bern0 ty Sy ∧ 0 ≤ bern1 ty Sy ∧ 0 ≤ bern2 ty Sy ∧ 0 ≤ bern3 ty Sy ∧
    bern2dRow 1 1 1 1 tx Sx * bern0 ty Sy +
    bern2dRow 1 1 1 1 tx Sx * bern1 ty Sy +
    bern2dRow 1 1 1 1 tx Sx * bern2 ty Sy +
    bern2dRow 1 1 1 1 tx Sx * bern3 ty Sy = (Sx * Sx * Sx) * (Sy * Sy * Sy) := by
  sorry

theorem jetspline2d_cell_enclosure_sound
    (J : JetPatch2D) (cMin cMax tx Sx ty Sy : Int)
    (hx0 : 0 ≤ tx) (hxS : tx ≤ Sx) (hy0 : 0 ≤ ty) (hyS : ty ≤ Sy)
    (hBnd : patchBoundedBy cMin cMax (bernPatchOfJets J)) :
    cMin * ((Sx * Sx * Sx) * (Sy * Sy * Sy)) ≤ 9 * hermite2dScaled J tx Sx ty Sy ∧
    9 * hermite2dScaled J tx Sx ty Sy ≤ cMax * ((Sx * Sx * Sx) * (Sy * Sy * Sy)) := by
  sorry

theorem jetspline2d_dyadic128_outward_div9_sound (cMin cMax numP denQ : Int)
    (hQPos : 0 < denQ)
    (hLo : cMin * denQ ≤ 9 * numP) (hHi : 9 * numP ≤ cMax * denQ) :
    divFloor9 cMin * denQ ≤ numP ∧ numP ≤ divCeil9 cMax * denQ := by
  sorry

theorem jetspline2d_c1_interface_continuity (L R : JetPatch2D) (S ty Sy : Int)
    (hF0 : L.f10 = R.f00) (hDy0 : L.fy10 = R.fy00)
    (hF1 : L.f11 = R.f01) (hDy1 : L.fy11 = R.fy01) :
    hermite2dScaled L S S ty Sy = hermite2dScaled R 0 S ty Sy := by
  sorry

theorem concrete_z0_65_shear_cell_128bit_certified :
    patchBoundedBy (300 * scale128) (560 * scale128) (bernPatchOfJets concreteShearPatch) ∧
    divFloor9 (300 * scale128) < divCeil9 (560 * scale128) := by
  sorry

theorem block_lanczos_residual_shift_coercivity
    (rayleighRitzLower lanczosResidualShift targetCoercivity normSq : Int)
    (hNormNonneg : 0 ≤ normSq)
    (hShiftNonneg : 0 ≤ lanczosResidualShift)
    (hGap : targetCoercivity + lanczosResidualShift ≤ rayleighRitzLower) :
    targetCoercivity * normSq ≤ (rayleighRitzLower - lanczosResidualShift) * normSq := by
  sorry

theorem coercive_l2_and_pin_root_cleared_sound
    (numSq coercivity cL2 pinWeight cPin : Int)
    (hCoerPos : 0 < coercivity) (hCL2Nonneg : 0 ≤ cL2) (hCPinNonneg : 0 ≤ cPin)
    (hL2Cleared : numSq ≤ (cL2 * cL2) * (coercivity * coercivity))
    (hPinCleared : pinWeight ≤ (cPin * cPin) * coercivity) :
    0 ≤ (cL2 * coercivity) * (cL2 * coercivity) - numSq ∧
    0 ≤ (cPin * cPin) * coercivity - pinWeight := by
  sorry

theorem transfer_loss_and_size_clause_page70_certified :
    let cL2Num : Int := 8165   -- c_0 = 81.65 > 81.64 (scaled by 100)
    let rowBNum : Int := 1500  -- rowBound = 15.00
    let gapNum : Int := 10     -- gapSize = 0.0010 (scaled by 10000)
    let oneScaled : Int := 1000000
    let transferLossScaled : Int := (cL2Num + rowBNum) * gapNum
    let cTotalNum : Int := 9831 -- 98.31
    transferLossScaled < oneScaled ∧
    (cL2Num + rowBNum) * 10000 ≤ (oneScaled - transferLossScaled) * cTotalNum := by
  sorry

theorem dyadic_bundle_implies_abstract_cell_system
    (P1 P2 P3 P4 P5 P6 : Prop)
    (hB : AbstractDyadicBundle P1 P2 P3 P4 P5 P6) :
    AbstractCellSystemCondition P1 P2 P3 P4 P5 P6 := by
  sorry

theorem end_to_end_in_lean_dyadic_unforced_ns_bridge
    (P1 P2 P3 P4 P5 P6 BreakdownOnSpace BreakdownOnTorus : Prop)
    (hGate3Conditional :
      AbstractCellSystemCondition P1 P2 P3 P4 P5 P6 →
      BreakdownOnSpace ∧ BreakdownOnTorus)
    (hB : AbstractDyadicBundle P1 P2 P3 P4 P5 P6) :
    BreakdownOnSpace ∧ BreakdownOnTorus := by
  sorry

end BicubicJetSpline2DCertifier
