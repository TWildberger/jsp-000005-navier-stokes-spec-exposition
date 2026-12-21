set_option linter.unusedVariables false
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CellSystemBridgeCertifier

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

def gershRow1 (B E : SymMat4) : Int :=
  (iabs B.m11 + E.m11) + (iabs B.m12 + E.m12) + (iabs B.m13 + E.m13) + (iabs B.m14 + E.m14)

def gershRow2 (B E : SymMat4) : Int :=
  (iabs B.m12 + E.m12) + (iabs B.m22 + E.m22) + (iabs B.m23 + E.m23) + (iabs B.m24 + E.m24)

def gershRow3 (B E : SymMat4) : Int :=
  (iabs B.m13 + E.m13) + (iabs B.m23 + E.m23) + (iabs B.m33 + E.m33) + (iabs B.m34 + E.m34)

def gershRow4 (B E : SymMat4) : Int :=
  (iabs B.m14 + E.m14) + (iabs B.m24 + E.m24) + (iabs B.m34 + E.m34) + (iabs B.m44 + E.m44)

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

private theorem sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hle : a ≤ 0 := by omega
    have hneg : 0 ≤ -a := by omega
    have heq : (-a) * (-a) = a * a := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact Int.mul_nonneg hneg hneg

private theorem sq_pos_of_ne_zero (a : Int) (hne : a ≠ 0) : 0 < a * a := by
  by_cases hpos : 0 < a
  · exact Int.mul_pos hpos hpos
  · have hneg : 0 < -a := by omega
    have heq : (-a) * (-a) = a * a := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact Int.mul_pos hneg hneg

-- 1. iabs_sq_eq_sq_and_nonneg
theorem iabs_sq_eq_sq_and_nonneg (z : Int) :
    0 ≤ iabs z ∧ iabs z * iabs z = z * z ∧ -iabs z ≤ z ∧ z ≤ iabs z := by
  cases z with
  | ofNat n =>
    dsimp [iabs]
    refine ⟨by omega, rfl, by omega, by omega⟩
  | negSucc n =>
    dsimp [iabs]
    have hEq : Int.negSucc n = -Int.ofNat (n + 1) := rfl
    have hSq : Int.ofNat (n + 1) * Int.ofNat (n + 1) = Int.negSucc n * Int.negSucc n := by
      rw [hEq, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    refine ⟨by omega, hSq, by omega, by omega⟩

-- 2. weighted_am_gm_cross_bound
theorem weighted_am_gm_cross_bound (wi wj x y : Int) :
    2 * (wi * x) * (wj * y) ≤ (wi * x) * (wi * x) + (wj * y) * (wj * y) ∧
    -((wi * x) * (wi * x) + (wj * y) * (wj * y)) ≤ 2 * (wi * x) * (wj * y) := by
  let a := wi * x
  let b := wj * y
  change 2 * a * b ≤ a * a + b * b ∧ -(a * a + b * b) ≤ 2 * a * b
  have h2ab : 2 * a * b = a * b + a * b := by
    have htwo : (2 : Int) = 1 + 1 := rfl
    rw [htwo, Int.add_mul, Int.one_mul, Int.add_mul]
  have hDiff : 0 ≤ (a - b) * (a - b) := sq_nonneg_int (a - b)
  have hExpDiff : (a - b) * (a - b) = a * a + b * b - (a * b + a * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    omega
  have hSum : 0 ≤ (a + b) * (a + b) := sq_nonneg_int (a + b)
  have hExpSum : (a + b) * (a + b) = a * a + b * b + (a * b + a * b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    omega
  rw [h2ab]
  exact ⟨by omega, by omega⟩

private theorem diag_err_term_bound (b e x : Int) (he : 0 ≤ e) :
    -(b * (x * x)) + e * (iabs x * iabs x) ≤ (iabs b + e) * (x * x) := by
  have hx : iabs x * iabs x = x * x := (iabs_sq_eq_sq_and_nonneg x).2.1
  have hb : -b ≤ iabs b := by
    have h := (iabs_sq_eq_sq_and_nonneg b).2.2
    omega
  have hxNonneg : 0 ≤ x * x := sq_nonneg_int x
  rw [hx]
  have hMul : (-b) * (x * x) ≤ iabs b * (x * x) :=
    Int.mul_le_mul_of_nonneg_right hb hxNonneg
  have hNeg : -(b * (x * x)) = (-b) * (x * x) := by
    rw [Int.neg_mul]
  rw [hNeg, Int.add_mul]
  omega

private theorem iabs_of_nonneg (z : Int) (hz : 0 ≤ z) : iabs z = z := by
  cases z with
  | ofNat n => rfl
  | negSucc n => omega

private theorem iabs_of_neg (z : Int) (hz : ¬ 0 ≤ z) : iabs z = -z := by
  cases z with
  | ofNat n => exact False.elim (hz (Int.natCast_nonneg n))
  | negSucc n => rfl

private theorem offdiag_err_term_bound (b e x y : Int) (he : 0 ≤ e) :
    -(2 * b * (x * y)) + 2 * e * (iabs x * iabs y) ≤
      (iabs b + e) * (x * x) + (iabs b + e) * (y * y) := by
  have hxyAbs : -(x * y) ≤ iabs x * iabs y ∧ x * y ≤ iabs x * iabs y := by
    have hy := iabs_sq_eq_sq_and_nonneg y
    by_cases hx0 : 0 ≤ x
    · have hxeq : iabs x = x := iabs_of_nonneg x hx0
      rw [hxeq]
      refine ⟨?_, Int.mul_le_mul_of_nonneg_left hy.2.2.2 hx0⟩
      have h1 : (-y) ≤ iabs y := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left h1 hx0
      rw [Int.mul_neg] at h2
      exact h2
    · have hxeq : iabs x = -x := iabs_of_neg x hx0
      have hxneg : 0 ≤ -x := by omega
      rw [hxeq]
      have h1 : y ≤ iabs y := hy.2.2.2
      have h2 := Int.mul_le_mul_of_nonneg_left h1 hxneg
      rw [Int.neg_mul] at h2
      have h3 : (-y) ≤ iabs y := by omega
      have h4 := Int.mul_le_mul_of_nonneg_left h3 hxneg
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h4
      exact ⟨h2, h4⟩
  have hb := iabs_sq_eq_sq_and_nonneg b
  have hProdBound : -(b * (x * y)) ≤ iabs b * (iabs x * iabs y) := by
    by_cases hb0 : 0 ≤ b
    · have hbeq : iabs b = b := iabs_of_nonneg b hb0
      rw [hbeq]
      have h := Int.mul_le_mul_of_nonneg_left hxyAbs.1 hb0
      rw [Int.mul_neg] at h
      exact h
    · have hbeq : iabs b = -b := iabs_of_neg b hb0
      have hbneg : 0 ≤ -b := by omega
      rw [hbeq]
      have h := Int.mul_le_mul_of_nonneg_left hxyAbs.2 hbneg
      rw [Int.neg_mul] at h
      exact h
  have hTwoProd : -(2 * b * (x * y)) ≤ 2 * iabs b * (iabs x * iabs y) := by
    have hEqL : -(2 * b * (x * y)) = 2 * (-(b * (x * y))) := by
      rw [Int.mul_assoc 2 b (x * y), Int.mul_neg]
    have hEqR : 2 * iabs b * (iabs x * iabs y) = 2 * (iabs b * (iabs x * iabs y)) := by
      rw [Int.mul_assoc]
    rw [hEqL, hEqR]
    exact Int.mul_le_mul_of_nonneg_left hProdBound (by decide)
  have hAmGm : 2 * (iabs x * iabs y) ≤ x * x + y * y := by
    have hW := (weighted_am_gm_cross_bound 1 1 (iabs x) (iabs y)).1
    have hxSq := (iabs_sq_eq_sq_and_nonneg x).2.1
    have hySq := (iabs_sq_eq_sq_and_nonneg y).2.1
    simp only [Int.one_mul] at hW
    rw [hxSq, hySq] at hW
    rw [← Int.mul_assoc]
    exact hW
  have hCoefNonneg : 0 ≤ iabs b + e := by omega
  have hComb :
      2 * iabs b * (iabs x * iabs y) + 2 * e * (iabs x * iabs y) =
        (iabs b + e) * (2 * (iabs x * iabs y)) := by
    let p := iabs x * iabs y
    change 2 * iabs b * p + 2 * e * p = (iabs b + e) * (2 * p)
    have hB : 2 * iabs b * p = iabs b * (2 * p) := by
      rw [Int.mul_comm 2 (iabs b), Int.mul_assoc (iabs b) 2 p]
    have hE2 : 2 * e * p = e * (2 * p) := by
      rw [Int.mul_comm 2 e, Int.mul_assoc e 2 p]
    rw [hB, hE2, ← Int.add_mul]
  have hScale := Int.mul_le_mul_of_nonneg_left hAmGm hCoefNonneg
  rw [Int.mul_add] at hScale
  omega

-- 3. sym4_gershgorin_l1_offdiag_lower_bound
theorem sym4_gershgorin_l1_offdiag_lower_bound (B E : SymMat4) (x : Vec4)
    (hE : nonnegEntries4 E) :
    -quadForm4 B x + quadForm4 E (absVec4 x) ≤
      gershRow1 B E * (x.x1 * x.x1) + gershRow2 B E * (x.x2 * x.x2) +
      gershRow3 B E * (x.x3 * x.x3) + gershRow4 B E * (x.x4 * x.x4) := by
  rcases hE with ⟨he11, he12, he13, he14, he22, he23, he24, he33, he34, he44⟩
  have hd1 := diag_err_term_bound B.m11 E.m11 x.x1 he11
  have hd2 := diag_err_term_bound B.m22 E.m22 x.x2 he22
  have hd3 := diag_err_term_bound B.m33 E.m33 x.x3 he33
  have hd4 := diag_err_term_bound B.m44 E.m44 x.x4 he44
  have ho12 := offdiag_err_term_bound B.m12 E.m12 x.x1 x.x2 he12
  have ho13 := offdiag_err_term_bound B.m13 E.m13 x.x1 x.x3 he13
  have ho14 := offdiag_err_term_bound B.m14 E.m14 x.x1 x.x4 he14
  have ho23 := offdiag_err_term_bound B.m23 E.m23 x.x2 x.x3 he23
  have ho24 := offdiag_err_term_bound B.m24 E.m24 x.x2 x.x4 he24
  have ho34 := offdiag_err_term_bound B.m34 E.m34 x.x3 x.x4 he34
  have hr1 : gershRow1 B E * (x.x1 * x.x1) =
      (iabs B.m11 + E.m11) * (x.x1 * x.x1) + (iabs B.m12 + E.m12) * (x.x1 * x.x1) +
      (iabs B.m13 + E.m13) * (x.x1 * x.x1) + (iabs B.m14 + E.m14) * (x.x1 * x.x1) := by
    dsimp [gershRow1]
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
  have hr2 : gershRow2 B E * (x.x2 * x.x2) =
      (iabs B.m12 + E.m12) * (x.x2 * x.x2) + (iabs B.m22 + E.m22) * (x.x2 * x.x2) +
      (iabs B.m23 + E.m23) * (x.x2 * x.x2) + (iabs B.m24 + E.m24) * (x.x2 * x.x2) := by
    dsimp [gershRow2]
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
  have hr3 : gershRow3 B E * (x.x3 * x.x3) =
      (iabs B.m13 + E.m13) * (x.x3 * x.x3) + (iabs B.m23 + E.m23) * (x.x3 * x.x3) +
      (iabs B.m33 + E.m33) * (x.x3 * x.x3) + (iabs B.m34 + E.m34) * (x.x3 * x.x3) := by
    dsimp [gershRow3]
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
  have hr4 : gershRow4 B E * (x.x4 * x.x4) =
      (iabs B.m14 + E.m14) * (x.x4 * x.x4) + (iabs B.m24 + E.m24) * (x.x4 * x.x4) +
      (iabs B.m34 + E.m34) * (x.x4 * x.x4) + (iabs B.m44 + E.m44) * (x.x4 * x.x4) := by
    dsimp [gershRow4]
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
  rw [hr1, hr2, hr3, hr4]
  dsimp [quadForm4, absVec4]
  omega

-- 4. lemma_B7_node_domination_B42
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
  omega

mutual
  private theorem elim_tree_list_telescoping
      (nVal vVal pVal dVal : Nat → Int) :
      (ts : List ElimTree) →
      AllNodesDomList nVal vVal pVal dVal ts →
      sumChildrenVal vVal ts + sumSubtreeList pVal ts - sumSubtreeList dVal ts ≤
        sumSubtreeList nVal ts
    | [], _ => by
        dsimp [sumChildrenVal, sumSubtreeList]
        omega
    | t :: ts, hDom => by
        rcases hDom with ⟨hHead, hTail⟩
        have ihHead := elim_tree_node_telescoping nVal vVal pVal dVal t hHead
        have ihTail := elim_tree_list_telescoping nVal vVal pVal dVal ts hTail
        dsimp [sumChildrenVal, sumSubtreeList]
        omega

  private theorem elim_tree_node_telescoping
      (nVal vVal pVal dVal : Nat → Int) :
      (t : ElimTree) →
      AllNodesDom nVal vVal pVal dVal t →
      treeRootVal vVal t + sumSubtree pVal t - sumSubtree dVal t ≤ sumSubtree nVal t
    | ElimTree.node lbl ch, hDom => by
        rcases hDom with ⟨hSelf, hCh⟩
        have ihCh := elim_tree_list_telescoping nVal vVal pVal dVal ch hCh
        dsimp [treeRootVal, sumSubtree]
        omega
end

-- 5. elim_tree_telescoping_lemma_B7
theorem elim_tree_telescoping_lemma_B7
    (nVal vVal pVal dVal : Nat → Int) (t : ElimTree)
    (hDom : AllNodesDom nVal vVal pVal dVal t)
    (hRootNonneg : 0 ≤ treeRootVal vVal t) :
    sumSubtree pVal t - sumSubtree dVal t ≤ sumSubtree nVal t := by
  have hStrong := elim_tree_node_telescoping nVal vVal pVal dVal t hDom
  omega

-- 6. concrete_3node_4var_pivot_tree_certified
theorem concrete_3node_4var_pivot_tree_certified (x : Vec4) :
    quadForm4 concreteTotalN x =
      quadForm4 concreteN0 x + quadForm4 concreteN1 x + quadForm4 concreteN2 x ∧
    5 * (x.x1 * x.x1) + 4 * (x.x2 * x.x2) + 5 * (x.x3 * x.x3) + 5 * (x.x4 * x.x4) -
      (dot4 concreteY0 x * dot4 concreteY0 x + dot4 concreteY1 x * dot4 concreteY1 x) ≤
      quadForm4 concreteTotalN x := by
  constructor
  · dsimp [quadForm4, concreteTotalN, concreteN0, concreteN1, concreteN2]
    omega
  · have hSq1 : 0 ≤ x.x1 * x.x1 := sq_nonneg_int x.x1
    have hSq2 : 0 ≤ x.x2 * x.x2 := sq_nonneg_int x.x2
    have hSq3 : 0 ≤ x.x3 * x.x3 := sq_nonneg_int x.x3
    have hSq34 : 0 ≤ (x.x3 + x.x4) * (x.x3 + x.x4) := sq_nonneg_int (x.x3 + x.x4)
    have hExp34 : (x.x3 + x.x4) * (x.x3 + x.x4) = x.x3 * x.x3 + 2 * (x.x3 * x.x4) + x.x4 * x.x4 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm x.x4 x.x3]
      omega
    have hY0 : dot4 concreteY0 x = x.x1 - x.x2 := by
      dsimp [dot4, concreteY0]
      omega
    have hY1 : dot4 concreteY1 x = x.x2 - x.x3 := by
      dsimp [dot4, concreteY1]
      omega
    have hExpY0 : (x.x1 - x.x2) * (x.x1 - x.x2) = x.x1 * x.x1 - 2 * (x.x1 * x.x2) + x.x2 * x.x2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm x.x2 x.x1]
      omega
    have hExpY1 : (x.x2 - x.x3) * (x.x2 - x.x3) = x.x2 * x.x2 - 2 * (x.x2 * x.x3) + x.x3 * x.x3 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm x.x3 x.x2]
      omega
    rw [hY0, hY1, hExpY0, hExpY1]
    dsimp [quadForm4, concreteTotalN]
    omega

-- 7. prop_B8_strict_positivity_on_Y_perp
theorem prop_B8_strict_positivity_on_Y_perp (x : Vec4)
    (hOrth0 : dot4 concreteY0 x = 0)
    (hOrth1 : dot4 concreteY1 x = 0)
    (hNz : isNonzero4 x) :
    0 < quadForm4 concreteTotalN x := by
  have hTree := (concrete_3node_4var_pivot_tree_certified x).2
  rw [hOrth0, hOrth1] at hTree
  have hSq1 : 0 ≤ x.x1 * x.x1 := sq_nonneg_int x.x1
  have hSq2 : 0 ≤ x.x2 * x.x2 := sq_nonneg_int x.x2
  have hSq3 : 0 ≤ x.x3 * x.x3 := sq_nonneg_int x.x3
  have hSq4 : 0 ≤ x.x4 * x.x4 := sq_nonneg_int x.x4
  rcases hNz with h1 | h2 | h3 | h4
  · have hp := sq_pos_of_ne_zero x.x1 h1
    omega
  · have hp := sq_pos_of_ne_zero x.x2 h2
    omega
  · have hp := sq_pos_of_ne_zero x.x3 h3
    omega
  · have hp := sq_pos_of_ne_zero x.x4 h4
    omega

-- 8. prop_B8_free_unknown_complement_disjoint
theorem prop_B8_free_unknown_complement_disjoint
    (Nform : Vec4 → Int) (inYPerp isPureFree : Vec4 → Prop)
    (hPosOnYPerp : ∀ x : Vec4, inYPerp x → isNonzero4 x → 0 < Nform x)
    (hNegOnPureFree : ∀ x : Vec4, isPureFree x → Nform x ≤ 0) :
    ∀ x : Vec4, inYPerp x → isPureFree x → ¬ isNonzero4 x := by
  intro x hY hF hNz
  have h1 := hPosOnYPerp x hY hNz
  have h2 := hNegOnPureFree x hF
  omega

-- 9. sq_lt_imp_pos_lt_root_cleared
theorem sq_lt_imp_pos_lt_root_cleared (a b : Int)
    (ha : 0 ≤ a) (hb : 0 < b) (hSq : a * a < b * b) :
    a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hge : b ≤ a := by omega
    have h1 : b * b ≤ a * b := Int.mul_le_mul_of_nonneg_right hge (by omega)
    have h2 : a * b ≤ a * a := Int.mul_le_mul_of_nonneg_left hge ha
    omega

-- 10. page70_contraction_2_cL_cw_M_lt_1_certified
theorem page70_contraction_2_cL_cw_M_lt_1_certified :
    let wNum : Int := 39
    let wDen : Int := 50
    let cLNum : Int := 9831
    let cLDen : Int := 100
    let mNum : Int := 169
    let mDen : Int := 10000
    let piLowNum : Int := 31415
    let piLowDen : Int := 10000
    let lhsNum : Int := (2 * cLNum * mNum) ^ (4 : Nat) * (piLowDen * piLowDen * wDen)
    let rhsNum : Int := 16 * (piLowNum * piLowNum) * wNum * ((cLDen * mDen) ^ (4 : Nat))
    (8164 < 8165) ∧ (12900 < 12901) ∧ (9830 < cLNum) ∧ (mNum < 1695) ∧ (lhsNum < rhsNum) := by
  decide

-- 11. page70_certificate_clauses_ball_and_newton_certified
theorem page70_certificate_clauses_ball_and_newton_certified :
    (8 * 1000000 ≤ 3000 * 7326) ∧
    (4 * 74 * 74 * 50 < 39 * 100000000 * 100000000) ∧
    (4 * 40 * 900 + 4 * 19 * 200 * 9 < 400000000) ∧
    (2 * 3 + 20 ≤ 40) := by
  decide

-- 12. schauder_ball_invariance_from_certificate_clauses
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
  have hMul : twoOneMinusThetaCLcwM * eps ≤ oneMinusTheta * eps :=
    Int.mul_le_mul_of_nonneg_right (by omega) hEpsNonneg
  have hTwo : oneMinusTheta * eps + oneMinusTheta * eps = oneMinusTheta * (2 * eps) := by
    have hEps2 : eps + eps = 2 * eps := by omega
    rw [← Int.mul_add, hEps2]
  have hScaled : oneMinusTheta * normPair ≤ oneMinusTheta * (2 * eps) := by
    omega
  have hUnscaled : normPair ≤ 2 * eps := by
    by_cases hle : normPair ≤ 2 * eps
    · exact hle
    · have hgt : 2 * eps + 1 ≤ normPair := by omega
      have hContradictionMul := Int.mul_le_mul_of_nonneg_left hgt (by omega : 0 ≤ oneMinusTheta)
      rw [Int.mul_add, Int.mul_one] at hContradictionMul
      omega
  exact ⟨hScaled, hUnscaled, hNontrivial⟩

-- 13. cubic_hermite_to_bernstein3_identity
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
  dsimp only []
  have hL :
      3 * (f0 * ((S - t) * (S - t) * (S - t) + 3 * t * ((S - t) * (S - t))) +
           d0 * (t * ((S - t) * (S - t))) +
           f1 * (3 * (t * t) * (S - t) + t * t * t) -
           d1 * ((t * t) * (S - t))) =
      (3 * f0) * ((S - t) * (S - t) * (S - t)) +
      (3 * f0) * (3 * t * ((S - t) * (S - t))) +
      d0 * (3 * t * ((S - t) * (S - t))) +
      (3 * f1) * (3 * (t * t) * (S - t)) +
      (3 * f1) * (t * t * t) -
      d1 * (3 * (t * t) * (S - t)) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_add]
    rw [← Int.mul_assoc 3 f0, Int.mul_add (3 * f0)]
    rw [← Int.mul_assoc 3 f1, Int.mul_add (3 * f1)]
    have hd0 : 3 * (d0 * (t * ((S - t) * (S - t)))) = d0 * (3 * t * ((S - t) * (S - t))) := by
      rw [← Int.mul_assoc, Int.mul_comm 3 d0, Int.mul_assoc, ← Int.mul_assoc 3 t]
    have hd1 : 3 * (d1 * ((t * t) * (S - t))) = d1 * (3 * (t * t) * (S - t)) := by
      rw [← Int.mul_assoc, Int.mul_comm 3 d1, Int.mul_assoc, ← Int.mul_assoc 3 (t * t)]
    rw [hd0, hd1]
    omega
  rw [hL]
  rw [Int.add_mul (3 * f0) d0, Int.sub_mul (3 * f1) d1]
  omega

-- 14. bernstein3_partition_of_unity_and_nonneg
theorem bernstein3_partition_of_unity_and_nonneg (t S : Int)
    (ht0 : 0 ≤ t) (htS : t ≤ S) :
    let u := S - t
    0 ≤ u * u * u ∧
    0 ≤ 3 * t * (u * u) ∧
    0 ≤ 3 * (t * t) * u ∧
    0 ≤ t * t * t ∧
    (u * u * u) + (3 * t * (u * u)) + (3 * (t * t) * u) + (t * t * t) = S * S * S := by
  dsimp only []
  have hu : 0 ≤ S - t := by omega
  have hu2 : 0 ≤ (S - t) * (S - t) := Int.mul_nonneg hu hu
  have hu3 : 0 ≤ (S - t) * (S - t) * (S - t) := Int.mul_nonneg hu2 hu
  have ht2 : 0 ≤ t * t := Int.mul_nonneg ht0 ht0
  have ht3 : 0 ≤ t * t * t := Int.mul_nonneg ht2 ht0
  have h3t : 0 ≤ 3 * t := Int.mul_nonneg (by decide) ht0
  have h3tu2 : 0 ≤ 3 * t * ((S - t) * (S - t)) := Int.mul_nonneg h3t hu2
  have h3t2 : 0 ≤ 3 * (t * t) := Int.mul_nonneg (by decide) ht2
  have h3t2u : 0 ≤ 3 * (t * t) * (S - t) := Int.mul_nonneg h3t2 hu
  have hSum : ((S - t) + t) = S := by omega
  have hCube :
      ((S - t) + t) * ((S - t) + t) * ((S - t) + t) =
        ((S - t) * (S - t) * (S - t)) + (3 * t * ((S - t) * (S - t))) +
        (3 * (t * t) * (S - t)) + (t * t * t) := by
    let u := S - t
    change (u + t) * (u + t) * (u + t) = u * u * u + 3 * t * (u * u) + 3 * (t * t) * u + t * t * t
    have h2 : (u + t) * (u + t) = u * u + 2 * (t * u) + t * t := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u t]
      omega
    rw [h2, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have htuu : 2 * (t * u) * u = 2 * (t * (u * u)) := by
      rw [Int.mul_assoc 2 (t * u) u, Int.mul_assoc t u u]
    have huut : u * u * t = t * (u * u) := by
      rw [Int.mul_comm (u * u) t]
    have htut : 2 * (t * u) * t = 2 * ((t * t) * u) := by
      rw [Int.mul_assoc 2 (t * u) t, Int.mul_assoc t u t, Int.mul_comm u t, ← Int.mul_assoc t t u]
    have httu : t * t * u = (t * t) * u := rfl
    have hut2 : u * (t * t) = (t * t) * u := by
      rw [Int.mul_comm u (t * t)]
    rw [htuu, huut, htut]
    have h3a : 3 * t * (u * u) = 3 * (t * (u * u)) := by rw [Int.mul_assoc]
    have h3b : 3 * (t * t) * u = 3 * ((t * t) * u) := by rw [Int.mul_assoc]
    rw [h3a, h3b]
    omega
  rw [hSum] at hCube
  exact ⟨hu3, h3tu2, h3t2u, ht3, hCube.symm⟩

-- 15. jetspline_hermite_interval_enclosure_sound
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
  dsimp only []
  have hId := cubic_hermite_to_bernstein3_identity f0 d0 f1 d1 t S
  dsimp only [] at hId
  have hBern := bernstein3_partition_of_unity_and_nonneg t S ht0 htS
  dsimp only [] at hBern
  rcases hBern with ⟨hB0, hB1, hB2, hB3, hSumS3⟩
  have hl0 := Int.mul_le_mul_of_nonneg_right hMin0 hB0
  have hl1 := Int.mul_le_mul_of_nonneg_right hMin1 hB1
  have hl2 := Int.mul_le_mul_of_nonneg_right hMin2 hB2
  have hl3 := Int.mul_le_mul_of_nonneg_right hMin3 hB3
  have hu0 := Int.mul_le_mul_of_nonneg_right hMax0 hB0
  have hu1 := Int.mul_le_mul_of_nonneg_right hMax1 hB1
  have hu2 := Int.mul_le_mul_of_nonneg_right hMax2 hB2
  have hu3 := Int.mul_le_mul_of_nonneg_right hMax3 hB3
  have hMinSum :
      bMin * ((S - t) * (S - t) * (S - t)) + bMin * (3 * t * ((S - t) * (S - t))) +
      bMin * (3 * (t * t) * (S - t)) + bMin * (t * t * t) = bMin * (S * S * S) := by
    rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add, hSumS3]
  have hMaxSum :
      bMax * ((S - t) * (S - t) * (S - t)) + bMax * (3 * t * ((S - t) * (S - t))) +
      bMax * (3 * (t * t) * (S - t)) + bMax * (t * t * t) = bMax * (S * S * S) := by
    rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add, hSumS3]
  rw [hId]
  omega

-- 16. lemma_B6_exterior_cone_hardy_coercivity_B30
theorem lemma_B6_exterior_cone_hardy_coercivity_B30
    (sLam f1Inf f0Inf f01Inf intGradUSq intUOverRhoSq intCross : Int)
    (hsLam : 0 < sLam)
    (hf0 : 0 ≤ f0Inf) (hf01 : 0 ≤ f01Inf)
    (hGradNonneg : 0 ≤ intGradUSq)
    (hB30 : 2 * f0Inf + 2 * sLam * f01Inf ≤ 2 * (sLam * sLam) * f1Inf)
    (hHardyB31 : (sLam * sLam) * intUOverRhoSq ≤ intGradUSq)
    (hYoungCross : 2 * sLam * intCross ≤ (sLam * sLam) * intUOverRhoSq + intGradUSq) :
    0 ≤ 2 * sLam * (f1Inf * intGradUSq - f0Inf * intUOverRhoSq - f01Inf * intCross) := by
  have hYoung2 : 2 * sLam * intCross ≤ 2 * intGradUSq := by
    omega
  have hCrossBound : f01Inf * (2 * sLam * intCross) ≤ f01Inf * (2 * intGradUSq) :=
    Int.mul_le_mul_of_nonneg_left hYoung2 hf01
  have hCrossRearr : 2 * sLam * (f01Inf * intCross) ≤ (2 * f01Inf) * intGradUSq := by
    have hL : f01Inf * (2 * sLam * intCross) = 2 * sLam * (f01Inf * intCross) := by
      rw [← Int.mul_assoc, Int.mul_comm f01Inf (2 * sLam), Int.mul_assoc]
    have hR : f01Inf * (2 * intGradUSq) = (2 * f01Inf) * intGradUSq := by
      rw [← Int.mul_assoc, Int.mul_comm f01Inf 2]
    rw [← hL, ← hR]
    exact hCrossBound
  have hCrossScaled :
      sLam * (2 * sLam * (f01Inf * intCross)) ≤ sLam * ((2 * f01Inf) * intGradUSq) :=
    Int.mul_le_mul_of_nonneg_left hCrossRearr (by omega)
  have hCrossFinal :
      sLam * (2 * sLam * (f01Inf * intCross)) ≤ (2 * sLam * f01Inf) * intGradUSq := by
    have hR : sLam * ((2 * f01Inf) * intGradUSq) = (2 * sLam * f01Inf) * intGradUSq := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm sLam 2]
    rw [← hR]
    exact hCrossScaled
  have hHardyScaled :
      (2 * f0Inf) * ((sLam * sLam) * intUOverRhoSq) ≤ (2 * f0Inf) * intGradUSq :=
    Int.mul_le_mul_of_nonneg_left hHardyB31 (by omega)
  have hHardyFinal :
      sLam * (2 * sLam * (f0Inf * intUOverRhoSq)) ≤ (2 * f0Inf) * intGradUSq := by
    have hL : (2 * f0Inf) * ((sLam * sLam) * intUOverRhoSq) = sLam * (2 * sLam * (f0Inf * intUOverRhoSq)) := by
      rw [← Int.mul_assoc (2 * f0Inf), Int.mul_comm (2 * f0Inf) (sLam * sLam)]
      rw [Int.mul_assoc sLam sLam (2 * f0Inf), Int.mul_assoc sLam (sLam * (2 * f0Inf))]
      have hMid : sLam * (2 * f0Inf) = 2 * sLam * f0Inf := by
        rw [← Int.mul_assoc, Int.mul_comm sLam 2]
      rw [hMid, Int.mul_assoc (2 * sLam) f0Inf intUOverRhoSq]
    rw [← hL]
    exact hHardyScaled
  have hB30Scaled :
      (2 * f0Inf + 2 * sLam * f01Inf) * intGradUSq ≤ (2 * (sLam * sLam) * f1Inf) * intGradUSq :=
    Int.mul_le_mul_of_nonneg_right hB30 hGradNonneg
  rw [Int.add_mul] at hB30Scaled
  have hTopEq :
      (2 * (sLam * sLam) * f1Inf) * intGradUSq = sLam * (2 * sLam * (f1Inf * intGradUSq)) := by
    have h1 : 2 * (sLam * sLam) = sLam * (2 * sLam) :=
      calc 2 * (sLam * sLam)
        _ = (2 * sLam) * sLam := (Int.mul_assoc 2 sLam sLam).symm
        _ = (sLam * 2) * sLam := by rw [Int.mul_comm 2 sLam]
        _ = sLam * (2 * sLam) := Int.mul_assoc sLam 2 sLam
    rw [h1, Int.mul_assoc sLam (2 * sLam) f1Inf, Int.mul_assoc sLam ((2 * sLam) * f1Inf) intGradUSq]
    rw [Int.mul_assoc (2 * sLam) f1Inf intGradUSq]
  rw [hTopEq] at hB30Scaled
  have hExpanded :
      sLam * (2 * sLam * (f1Inf * intGradUSq - f0Inf * intUOverRhoSq - f01Inf * intCross)) =
        sLam * (2 * sLam * (f1Inf * intGradUSq)) -
        sLam * (2 * sLam * (f0Inf * intUOverRhoSq)) -
        sLam * (2 * sLam * (f01Inf * intCross)) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have hScaledPos :
      0 ≤ sLam * (2 * sLam * (f1Inf * intGradUSq - f0Inf * intUOverRhoSq - f01Inf * intCross)) := by
    omega
  by_cases hAns : 0 ≤ 2 * sLam * (f1Inf * intGradUSq - f0Inf * intUOverRhoSq - f01Inf * intCross)
  · exact hAns
  · have hNeg : 2 * sLam * (f1Inf * intGradUSq - f0Inf * intUOverRhoSq - f01Inf * intCross) ≤ -1 := by omega
    have hBad := Int.mul_le_mul_of_nonneg_left hNeg (by omega : 0 ≤ sLam)
    rw [Int.mul_neg, Int.mul_one] at hBad
    omega

end CellSystemBridgeCertifier
