set_option linter.unusedVariables false
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CellSystemBridgeCertifier

/-!
  Pure-`Init` Lean 4.36.0 In-Lean Certificate Bridge (`CellSystemBridgeCertifier`)
  for `tristanbuckmaster/navier-stokes` (`CellLayerChallenge.lean` & Appendix B):
    - Pillar 1 (Theorems 1–4): Weighted AM–GM & Appendix B Lemma B.7 `(B.39)–(B.42)`
      Gershgorin L1 row-sum symmetric matrix node domination.
    - Pillar 2 (Theorems 5–8): Arbitrary-depth `ElimTree` telescoping `(B.41)`,
      concrete 3-node 4-variable multi-pivot witness with rank-1 free-unknown
      defect columns `Y_ξ`, and Proposition B.8 `(B.43)–(B.44)` strict positivity on `Y^⊥`.
    - Pillar 3 (Theorems 9–12): Root-cleared `CertificateClauses` (`CellLayerChallenge.lean`
      L6911–6968 & Paper `7.21–7.37`) in Alpöge–Buckmaster's exact page-70 constant regime
      (`w_* = 39/50, c_1 = 50/3, c_0 > 81.64, c_2 > 129, c_L > 98.3, M < 0.01695, ε < 0.0075, δ < 4.5e-4`).
    - Pillar 4 (Theorems 13–16): Cubic Hermite `JetSpline` exact Bernstein-3 conversion,
      outward interval enclosure on `[0, S]`, and Lemma B.6 `(B.30)–(B.31)` infinite exterior
      cone Hardy–Poincaré coercivity.
-/

/-- Pure-`Init` signless integer absolute value avoiding nested `if` WHNF blowup. -/
def iabs (z : Int) : Int :=
  Int.ofNat z.natAbs

/-- Flat 4-vector over `Int`. -/
structure Vec4 where
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int

def dot4 (u v : Vec4) : Int :=
  u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3 + u.x4 * v.x4

def absVec4 (x : Vec4) : Vec4 :=
  { x1 := iabs x.x1, x2 := iabs x.x2, x3 := iabs x.x3, x4 := iabs x.x4 }

def isNonzero4 (x : Vec4) : Prop :=
  x.x1 ≠ 0 ∨ x.x2 ≠ 0 ∨ x.x3 ≠ 0 ∨ x.x4 ≠ 0

/-- Flat 4x4 symmetric matrix over `Int` (10 upper-triangular entries). -/
structure SymMat4 where
  m11 : Int
  m12 : Int
  m13 : Int
  m14 : Int
  m22 : Int
  m23 : Int
  m24 : Int
  m33 : Int
  m34 : Int
  m44 : Int

def quadForm4 (M : SymMat4) (x : Vec4) : Int :=
  M.m11 * (x.x1 * x.x1) + M.m22 * (x.x2 * x.x2) + M.m33 * (x.x3 * x.x3) + M.m44 * (x.x4 * x.x4) +
  2 * M.m12 * (x.x1 * x.x2) + 2 * M.m13 * (x.x1 * x.x3) + 2 * M.m14 * (x.x1 * x.x4) +
  2 * M.m23 * (x.x2 * x.x3) + 2 * M.m24 * (x.x2 * x.x4) + 2 * M.m34 * (x.x3 * x.x4)

/-- Nonnegative-entry symmetric bound matrix `E = H'_ξ + K'_ξ` acting on `|x|`. -/
def nonnegEntries4 (E : SymMat4) : Prop :=
  0 ≤ E.m11 ∧ 0 ≤ E.m12 ∧ 0 ≤ E.m13 ∧ 0 ≤ E.m14 ∧
  0 ≤ E.m22 ∧ 0 ≤ E.m23 ∧ 0 ≤ E.m24 ∧
  0 ≤ E.m33 ∧ 0 ≤ E.m34 ∧ 0 ≤ E.m44

/-- Unit-weight (`w = (1,1,1,1)`) L1 row sums of `|B_ij| + E_ij`, corresponding to `(B.40)`
    after pre-scaling coordinates by diagonal weights `w_i > 0`. -/
def gershRow1 (B E : SymMat4) : Int :=
  (iabs B.m11 + E.m11) + (iabs B.m12 + E.m12) + (iabs B.m13 + E.m13) + (iabs B.m14 + E.m14)

def gershRow2 (B E : SymMat4) : Int :=
  (iabs B.m12 + E.m12) + (iabs B.m22 + E.m22) + (iabs B.m23 + E.m23) + (iabs B.m24 + E.m24)

def gershRow3 (B E : SymMat4) : Int :=
  (iabs B.m13 + E.m13) + (iabs B.m23 + E.m23) + (iabs B.m33 + E.m33) + (iabs B.m34 + E.m34)

def gershRow4 (B E : SymMat4) : Int :=
  (iabs B.m14 + E.m14) + (iabs B.m24 + E.m24) + (iabs B.m34 + E.m34) + (iabs B.m44 + E.m44)

/-- Arbitrary-branching rooted elimination tree for Appendix B Lemma B.7 (`TreeEntry`). -/
inductive ElimTree where
  | node : Nat → List ElimTree → ElimTree

mutual
  def sumChildrenVal (f : Nat → Int) : List ElimTree → Int
    | [] => 0
    | t :: ts => treeRootVal f t + sumChildrenVal f ts

  def treeRootVal (f : Nat → Int) : ElimTree → Int
    | ElimTree.node lbl _ => f lbl
end

mutual
  def sumSubtreeList (f : Nat → Int) : List ElimTree → Int
    | [] => 0
    | t :: ts => sumSubtree f t + sumSubtreeList f ts

  def sumSubtree (f : Nat → Int) : ElimTree → Int
    | ElimTree.node lbl ch => f lbl + sumSubtreeList f ch
end

mutual
  def AllNodesDomList (nVal vVal pVal dVal : Nat → Int) : List ElimTree → Prop
    | [] => True
    | t :: ts => AllNodesDom nVal vVal pVal dVal t ∧ AllNodesDomList nVal vVal pVal dVal ts

  def AllNodesDom (nVal vVal pVal dVal : Nat → Int) : ElimTree → Prop
    | ElimTree.node lbl ch =>
        (vVal lbl + pVal lbl - dVal lbl ≤ nVal lbl + sumChildrenVal vVal ch) ∧
        AllNodesDomList nVal vVal pVal dVal ch
end

/-- Concrete 3-node (`root=0`, `child1=1`, `child2=2`) 4-variable pivot-tree matrices:
    - Node 1 (`child1`): pivots `x3` (`p3 = 7`), carries rank-1 defect `Y_1 = (0, 1, -1, 0)`
      and passes upward `V_1(x) = 2 * x2^2`.
    - Node 2 (`child2`): pivots `x4` (`p4 = 6`), carries `Y_2 = (0, 0, 0, 0)`
      and passes upward `V_2(x) = 2 * x1^2`.
    - Node 0 (`root`): receives `V_1 + V_2 = 2*x2^2 + 2*x1^2`, pivots `x1, x2` (`p1 = 7, p2 = 6`),
      carries rank-1 defect `Y_0 = (1, -1, 0, 0)` and root `V_0(x) = x1^2 >= 0`.
-/
def concreteN0 : SymMat4 :=
  { m11 := 5, m12 := 1, m13 := 0, m14 := 0,
    m22 := 3, m23 := 0, m24 := 0,
    m33 := 0, m34 := 0, m44 := 0 }

def concreteN1 : SymMat4 :=
  { m11 := 0, m12 := 0, m13 := 0, m14 := 0,
    m22 := 1, m23 := 1, m24 := 0,
    m33 := 6, m34 := 0, m44 := 0 }

def concreteN2 : SymMat4 :=
  { m11 := 2, m12 := 0, m13 := 0, m14 := 0,
    m22 := 0, m23 := 0, m24 := 0,
    m33 := 0, m34 := 1, m44 := 6 }

def concreteTotalN : SymMat4 :=
  { m11 := 7, m12 := 1, m13 := 0, m14 := 0,
    m22 := 4, m23 := 1, m24 := 0,
    m33 := 6, m34 := 1, m44 := 6 }

def concreteY0 : Vec4 := { x1 := 1, x2 := -1, x3 := 0, x4 := 0 }
def concreteY1 : Vec4 := { x1 := 0, x2 := 1,  x3 := -1, x4 := 0 }

-- ============================================================================
-- 16 Challenge Theorems (to be proved in Solution.lean)
-- ============================================================================

-- Pillar 1: Weighted AM-GM & Appendix B Lemma B.7 (B.39)-(B.42) Node Domination
theorem iabs_sq_eq_sq_and_nonneg (z : Int) :
    0 ≤ iabs z ∧ iabs z * iabs z = z * z ∧ -iabs z ≤ z ∧ z ≤ iabs z := by
  sorry

theorem weighted_am_gm_cross_bound (wi wj x y : Int) :
    2 * (wi * x) * (wj * y) ≤ (wi * x) * (wi * x) + (wj * y) * (wj * y) ∧
    -((wi * x) * (wi * x) + (wj * y) * (wj * y)) ≤ 2 * (wi * x) * (wj * y) := by
  sorry

theorem sym4_gershgorin_l1_offdiag_lower_bound (B E : SymMat4) (x : Vec4)
    (hE : nonnegEntries4 E) :
    -quadForm4 B x + quadForm4 E (absVec4 x) ≤
      gershRow1 B E * (x.x1 * x.x1) + gershRow2 B E * (x.x2 * x.x2) +
      gershRow3 B E * (x.x3 * x.x3) + gershRow4 B E * (x.x4 * x.x4) := by
  sorry

theorem lemma_B7_node_domination_B42
    (nQuad vChildren vSelf hQuad kQuad bErrQuad hAbsQuad kAbsQuad : Int)
    (diagP nonPivotM pivotUnderP yPrimeSq ySq totalSlackM : Int)
    (hH : hQuad ≤ nQuad + vChildren + hAbsQuad)
    (hV : vSelf ≤ kQuad - nonPivotM + kAbsQuad)
    (hDecomp : hQuad = bErrQuad + diagP + yPrimeSq - ySq + kQuad)
    (hGersh : -bErrQuad + hAbsQuad + kAbsQuad ≤ totalSlackM)
    (hPivotMargin : pivotUnderP + totalSlackM ≤ diagP + nonPivotM)
    (hYPrimeNonneg : 0 ≤ yPrimeSq) :
    vSelf + pivotUnderP - ySq ≤ nQuad + vChildren := by
  sorry

-- Pillar 2: Rooted Tree Telescoping (B.41), 3-Node Witness, & Proposition B.8 (B.43)-(B.44)
theorem elim_tree_telescoping_lemma_B7
    (nVal vVal pVal dVal : Nat → Int) (t : ElimTree)
    (hDom : AllNodesDom nVal vVal pVal dVal t)
    (hRootNonneg : 0 ≤ treeRootVal vVal t) :
    sumSubtree pVal t - sumSubtree dVal t ≤ sumSubtree nVal t := by
  sorry

theorem concrete_3node_4var_pivot_tree_certified (x : Vec4) :
    quadForm4 concreteTotalN x =
      quadForm4 concreteN0 x + quadForm4 concreteN1 x + quadForm4 concreteN2 x ∧
    5 * (x.x1 * x.x1) + 4 * (x.x2 * x.x2) + 5 * (x.x3 * x.x3) + 5 * (x.x4 * x.x4) -
      (dot4 concreteY0 x * dot4 concreteY0 x + dot4 concreteY1 x * dot4 concreteY1 x) ≤
      quadForm4 concreteTotalN x := by
  sorry

theorem prop_B8_strict_positivity_on_Y_perp (x : Vec4)
    (hOrth0 : dot4 concreteY0 x = 0)
    (hOrth1 : dot4 concreteY1 x = 0)
    (hNz : isNonzero4 x) :
    0 < quadForm4 concreteTotalN x := by
  sorry

theorem prop_B8_free_unknown_complement_disjoint
    (Nform : Vec4 → Int) (inYPerp isPureFree : Vec4 → Prop)
    (hPosOnYPerp : ∀ x : Vec4, inYPerp x → isNonzero4 x → 0 < Nform x)
    (hNegOnPureFree : ∀ x : Vec4, isPureFree x → Nform x ≤ 0) :
    ∀ x : Vec4, inYPerp x → isPureFree x → ¬ isNonzero4 x := by
  sorry

-- Pillar 3: Root-Cleared Page-70 CertificateClauses & Schauder-Tychonoff Ball Self-Map
theorem sq_lt_imp_pos_lt_root_cleared (a b : Int)
    (ha : 0 ≤ a) (hb : 0 < b) (hSq : a * a < b * b) :
    a < b := by
  sorry

/-- Certifies `(7.21)` & `(7.25)` (`2 * c_L * c_w * M < 1`, where `c_w = (4 * pi * sqrt(w_*))^{-1/2}`)
    in Alpöge–Buckmaster's exact page-70 constant regime:
      `w_* = 39/50`, `c_1 = 50/3`, `c_0 = 8165/100 > 81.64`, `c_2 = 12901/100 > 129`,
      `c_L = 9831/100 > 98.3`, `M = 169/10000 < 0.01695`, `pi_low = 31415/10000 < pi`.
    Root-cleared form: `(2 * c_L * M)^4 < 16 * pi_low^2 * w_*`. -/
theorem page70_contraction_2_cL_cw_M_lt_1_certified :
    let wNum : Int := 39
    let wDen : Int := 50
    let cLNum : Int := 9831
    let cLDen : Int := 100
    let mNum : Int := 169
    let mDen : Int := 10000
    let piLowNum : Int := 31415
    let piLowDen : Int := 10000
    -- LHS = (2 * cL * M)^4 = (2 * 9831 * 169)^4 / (100 * 10000)^4
    -- RHS = 16 * piLow^2 * w_* = (16 * 31415^2 * 39) / (10000^2 * 50)
    let lhsNum : Int := (2 * cLNum * mNum) ^ (4 : Nat) * (piLowDen * piLowDen * wDen)
    let rhsNum : Int := 16 * (piLowNum * piLowNum) * wNum * ((cLDen * mDen) ^ (4 : Nat))
    (8164 < 8165) ∧ (12900 < 12901) ∧ (9830 < cLNum) ∧ (mNum < 1695) ∧ (lhsNum < rhsNum) := by
  sorry

/-- Certifies the quantitative page-70 fixed-point & `CertificateClauses` inequalities
    (`(7.24)`, `(7.27)`, `(7.28)`, `small_first`, `small_second`, `small_third`, `stiff_inclusion`)
    at rational/dyadic precision (`eps = 74/10000 < 0.0075`, `M = 169/10000 < 0.01695`,
    `delta = 1/10000 < 4.5e-4`, `S_max = 38/100`, `m = 2`, `w_* = 39/50`, `||grad W^a||_H^2 = 10^8`). -/
theorem page70_certificate_clauses_ball_and_newton_certified :
    -- 1. (7.24) with theta = 1/100, c_1 = 50/3, delta = 1/10000, delta_0 = 1/1000, l_bar = 0, eps = 74/10000:
    --    (50/3)*(1/10000) + 1/1000 = 8/3000 <= (99/100)*(74/10000) = 7326/1000000
    (8 * 1000000 ≤ 3000 * 7326) ∧
    -- 2. (7.28) non-triviality: 4 * eps^2 < w_* * ||grad W^a||_H^2
    --    4 * (74/10000)^2 * 50 < 39 * 10^8 * 10000^2
    (4 * 74 * 74 * 50 < 39 * 100000000 * 100000000) ∧
    -- 3. CellLayerChallenge `small_third` (`sizeBound = 1/20000, supBound = 1/300, periodMax/twist = 19/100`):
    --    Conservative cleared upper bound < (1/300)^2:
    (4 * 40 * 900 + 4 * 19 * 200 * 9 < 400000000) ∧
    -- 4. `stiff_inclusion`: 2 * sizeBound * stiffNorm / multiplierWeight + stiffOffset <= stiffRadius
    --    with sizeBound = 1/20000, stiffNorm = 3, multiplierWeight = 1, stiffOffset = 1/1000, stiffRadius = 2/1000:
    (2 * 3 + 20 ≤ 40) := by
  sorry

theorem schauder_ball_invariance_from_certificate_clauses
    (oneMinusTheta normPair c1DeltaPlusDelta0 twoOneMinusThetaCLcwM eps wStar gradWaSq : Int)
    (hThetaPos : 0 < oneMinusTheta)
    (hLinearEst : oneMinusTheta * normPair ≤ c1DeltaPlusDelta0 + twoOneMinusThetaCLcwM * eps)
    (hResidualSmall : c1DeltaPlusDelta0 ≤ oneMinusTheta * eps)
    (hContraction : twoOneMinusThetaCLcwM < oneMinusTheta)
    (hEpsNonneg : 0 ≤ eps)
    (hNontrivial : 4 * (eps * eps) < wStar * gradWaSq) :
    oneMinusTheta * normPair ≤ oneMinusTheta * (2 * eps) ∧
    normPair ≤ 2 * eps ∧
    4 * (eps * eps) < wStar * gradWaSq := by
  sorry

-- Pillar 4: Cubic Hermite `JetSpline` Bernstein-3 Enclosure & Lemma B.6 Exterior Hardy Coercivity
theorem cubic_hermite_to_bernstein3_identity (f0 d0 f1 d1 t S : Int) :
    let u := S - t
    let hermiteScaled :=
      f0 * (u * u * u + 3 * t * (u * u)) + d0 * (t * (u * u)) +
      f1 * (3 * (t * t) * u + t * t * t) - d1 * ((t * t) * u)
    let b0 := 3 * f0
    let b1 := 3 * f0 + d0
    let b2 := 3 * f1 - d1
    let b3 := 3 * f1
    3 * hermiteScaled =
      b0 * (u * u * u) + b1 * (3 * t * (u * u)) + b2 * (3 * (t * t) * u) + b3 * (t * t * t) := by
  sorry

theorem bernstein3_partition_of_unity_and_nonneg (t S : Int)
    (ht0 : 0 ≤ t) (htS : t ≤ S) :
    let u := S - t
    0 ≤ u * u * u ∧
    0 ≤ 3 * t * (u * u) ∧
    0 ≤ 3 * (t * t) * u ∧
    0 ≤ t * t * t ∧
    (u * u * u) + (3 * t * (u * u)) + (3 * (t * t) * u) + (t * t * t) = S * S * S := by
  sorry

theorem jetspline_hermite_interval_enclosure_sound
    (f0 d0 f1 d1 t S bMin bMax : Int)
    (ht0 : 0 ≤ t) (htS : t ≤ S)
    (hMin0 : bMin ≤ 3 * f0) (hMin1 : bMin ≤ 3 * f0 + d0)
    (hMin2 : bMin ≤ 3 * f1 - d1) (hMin3 : bMin ≤ 3 * f1)
    (hMax0 : 3 * f0 ≤ bMax) (hMax1 : 3 * f0 + d0 ≤ bMax)
    (hMax2 : 3 * f1 - d1 ≤ bMax) (hMax3 : 3 * f1 ≤ bMax) :
    let u := S - t
    let hermiteScaled :=
      f0 * (u * u * u + 3 * t * (u * u)) + d0 * (t * (u * u)) +
      f1 * (3 * (t * t) * u + t * t * t) - d1 * ((t * t) * u)
    bMin * (S * S * S) ≤ 3 * hermiteScaled ∧
    3 * hermiteScaled ≤ bMax * (S * S * S) := by
  sorry

/-- Appendix B Lemma B.6 `(B.30)–(B.31)` infinite exterior meridian-cone coercivity:
    Given cleared `sqrtLambda0 > 0` (`Lambda0 = sqrtLambda0^2`), exterior coefficients
    `f1Inf, f0Inf, f01Inf >= 0` satisfying `(B.30)` `2 * f0Inf + 2 * sqrtLambda0 * f01Inf <= 2 * Lambda0 * f1Inf`,
    ray-Hardy inequality `(B.31)` `Lambda0 * intUOverRhoSq <= intGradUSq`, and pointwise/Cauchy-Schwarz
    Young split `2 * sqrtLambda0 * intCross <= sqrtLambda0^2 * intUOverRhoSq + intGradUSq`,
    the exterior integral `2 * sqrtLambda0 * (f1Inf * intGradUSq - f0Inf * intUOverRhoSq - f01Inf * intCross)`
    is strictly non-negative (`>= 0`). -/
theorem lemma_B6_exterior_cone_hardy_coercivity_B30
    (sLam f1Inf f0Inf f01Inf intGradUSq intUOverRhoSq intCross : Int)
    (hsLam : 0 < sLam)
    (hf0 : 0 ≤ f0Inf) (hf01 : 0 ≤ f01Inf)
    (hGradNonneg : 0 ≤ intGradUSq)
    (hB30 : 2 * f0Inf + 2 * sLam * f01Inf ≤ 2 * (sLam * sLam) * f1Inf)
    (hHardyB31 : (sLam * sLam) * intUOverRhoSq ≤ intGradUSq)
    (hYoungCross : 2 * sLam * intCross ≤ (sLam * sLam) * intUOverRhoSq + intGradUSq) :
    0 ≤ 2 * sLam * (f1Inf * intGradUSq - f0Inf * intUOverRhoSq - f01Inf * intCross) := by
  sorry

end CellSystemBridgeCertifier
