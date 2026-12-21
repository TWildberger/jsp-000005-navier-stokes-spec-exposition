set_option linter.unusedVariables false
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BalancedCertTreeCertifier

def scale128 : Int := (2 : Int) ^ (128 : Nat)

inductive CertTree (α : Type) where
  | empty : CertTree α
  | leaf : α → CertTree α
  | branch : CertTree α → CertTree α → CertTree α

structure CellEntry where
  weight : Int
  resVal : Int

def cellWeightedSq (c : CellEntry) : Int :=
  c.weight * (c.resVal * c.resVal)

def sumTreeL2 : CertTree CellEntry → Int
  | .empty => 0
  | .leaf c => cellWeightedSq c
  | .branch l r => sumTreeL2 l + sumTreeL2 r

@[reducible] def AllTreeWeightsNonneg : CertTree CellEntry → Prop
  | .empty => True
  | .leaf c => 0 ≤ c.weight
  | .branch l r => AllTreeWeightsNonneg l ∧ AllTreeWeightsNonneg r

def treeLeaves {α : Type} : CertTree α → Nat
  | .empty => 0
  | .leaf _ => 1
  | .branch l r => treeLeaves l + treeLeaves r

def treeDepth {α : Type} : CertTree α → Nat
  | .empty => 0
  | .leaf _ => 0
  | .branch l r => 1 + max (treeDepth l) (treeDepth r)

def iabs (x : Int) : Int :=
  if 0 ≤ x then x else -x

structure DyadicIv128 where
  lo : Int
  hi : Int

def ivInSupBoxBool (iv : DyadicIv128) (supMax : Int) : Bool :=
  decide (-supMax ≤ iv.lo ∧ iv.lo ≤ iv.hi ∧ iv.hi ≤ supMax)

def allTreeInSupBoxBool : CertTree DyadicIv128 → Int → Bool
  | .empty, _ => true
  | .leaf iv, m => ivInSupBoxBool iv m
  | .branch l r, m => allTreeInSupBoxBool l m && allTreeInSupBoxBool r m

inductive MemTree {α : Type} (x : α) : CertTree α → Prop where
  | leaf : MemTree x (.leaf x)
  | left {l r : CertTree α} : MemTree x l → MemTree x (.branch l r)
  | right {l r : CertTree α} : MemTree x r → MemTree x (.branch l r)

def concrete12CellTree : CertTree DyadicIv128 :=
  .branch
    (.branch
      (.branch
        (.leaf { lo := -54 * scale128, hi := 19 * scale128 })
        (.leaf { lo := -31 * scale128, hi := 44 * scale128 }))
      (.branch
        (.leaf { lo := -48 * scale128, hi := 62 * scale128 })
        (.leaf { lo := -29 * scale128, hi := 37 * scale128 })))
    (.branch
      (.branch
        (.branch
          (.leaf { lo := -18 * scale128, hi := 51 * scale128 })
          (.leaf { lo := -12 * scale128, hi := 28 * scale128 }))
        (.branch
          (.leaf { lo := -41 * scale128, hi := 33 * scale128 })
          (.leaf { lo := -22 * scale128, hi := 58 * scale128 })))
      (.branch
        (.branch
          (.leaf { lo := -35 * scale128, hi := 47 * scale128 })
          (.leaf { lo := -15 * scale128, hi := 61 * scale128 }))
        (.branch
          (.leaf { lo := -27 * scale128, hi := 39 * scale128 })
          (.leaf { lo := -19 * scale128, hi := 53 * scale128 }))))

def replicatePerfectTree (iv : DyadicIv128) : Nat → CertTree DyadicIv128
  | 0 => .leaf iv
  | d + 1 =>
      let sub := replicatePerfectTree iv d
      .branch sub sub

def shearRefIv128 : DyadicIv128 :=
  { lo := -48 * scale128, hi := 62 * scale128 }

inductive ElimTree where
  | node : Nat → List ElimTree → ElimTree

mutual
  def elimTreeLabels : ElimTree → List Nat
    | .node lbl cs => lbl :: elimForestLabels cs

  def elimForestLabels : List ElimTree → List Nat
    | [] => []
    | t :: ts => elimTreeLabels t ++ elimForestLabels ts
end

mutual
  def sumElimTree (f : Nat → Int) : ElimTree → Int
    | .node lbl cs => f lbl + sumElimForest f cs

  def sumElimForest (f : Nat → Int) : List ElimTree → Int
    | [] => 0
    | t :: ts => sumElimTree f t + sumElimForest f ts
end

def sumByLabels (f : Nat → Int) : List Nat → Int
  | [] => 0
  | i :: is => f i + sumByLabels f is

def sumRange (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumRange f k + f k

def natEqBool : Nat → Nat → Bool
  | 0, 0 => true
  | a + 1, b + 1 => natEqBool a b
  | _, _ => false

def elemNatBool (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => natEqBool x y || elemNatBool x ys

def nodupNatBool : List Nat → Bool
  | [] => true
  | x :: xs => (!elemNatBool x xs) && nodupNatBool xs

def allBelowBool (K : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (x < K) && allBelowBool K xs

def badContractedTree : ElimTree :=
  .node 0 [.node 1 [], .node 1 []]

def concreteAffine5Tree : ElimTree :=
  .node 0 [.node 1 [.node 3 []], .node 2 [.node 4 []]]

def demoBlockVal : Nat → Int
  | 0 => 10
  | 1 => 7
  | 2 => 5
  | 3 => 4
  | 4 => 3
  | _ => 1

def quadraticHarmonicWindow : List Int :=
  [-4, -3, -2, -1, 0, 1, 2, 3, 4]

def noAliasingModBool (modulus : Int) (modes : List Int) : Bool :=
  modes.all fun a =>
    modes.all fun b =>
      decide (a = b) || decide ((a - b) % modulus ≠ 0)

@[reducible] def Wave6MasterBundle (Ptree Pscale Paffine Phodge Pgap : Prop) : Prop :=
  Ptree ∧ Pscale ∧ Paffine ∧ Phodge ∧ Pgap

-- ============================================================================
-- Helper Constructive Lemmas (0 Classical.choice)
-- ============================================================================

private theorem sq_nonneg_int (z : Int) : 0 ≤ z * z :=
  Decidable.byCases (p := 0 ≤ z)
    (fun hPos => Int.mul_nonneg hPos hPos)
    (fun hNeg =>
      have hNegPos : 0 ≤ -z := by omega
      have hEq : (-z) * (-z) = z * z := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      hEq ▸ Int.mul_nonneg hNegPos hNegPos)

private theorem two_pow_pos (n : Nat) : 1 ≤ (2 : Nat) ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ]
      omega

private theorem two_pow_mono {a b : Nat} (h : a ≤ b) : (2 : Nat) ^ a ≤ (2 : Nat) ^ b := by
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0
      exact Nat.le_refl _
  | succ k ih =>
      exact Decidable.byCases (p := a ≤ k)
        (fun hLe =>
          have h1 : (2 : Nat) ^ a ≤ (2 : Nat) ^ k := ih hLe
          by rw [Nat.pow_succ]; omega)
        (fun hGt =>
          have hEq : a = k + 1 := by omega
          by subst hEq; exact Nat.le_refl _)

private theorem sumByLabels_append (f : Nat → Int) (xs ys : List Nat) :
    sumByLabels f (xs ++ ys) = sumByLabels f xs + sumByLabels f ys := by
  induction xs with
  | nil =>
      dsimp [sumByLabels]
      rw [Int.zero_add]
  | cons x rest ih =>
      dsimp [sumByLabels]
      rw [ih, Int.add_assoc]

private def sumMasked (f : Nat → Int) (xs : List Nat) : Nat → Int
  | 0 => 0
  | k + 1 =>
      sumMasked f xs k +
        match elemNatBool k xs with
        | true => f k
        | false => 0

private theorem sumMasked_nil (f : Nat → Int) (K : Nat) :
    sumMasked f [] K = 0 := by
  induction K with
  | zero => rfl
  | succ k ih =>
      dsimp [sumMasked, elemNatBool]
      rw [ih]
      rfl

private theorem sumMasked_le_sumRange (f : Nat → Int) (xs : List Nat)
    (hNonneg : ∀ i, 0 ≤ f i) (K : Nat) :
    sumMasked f xs K ≤ sumRange f K := by
  induction K with
  | zero => exact Int.le_refl 0
  | succ k ih =>
      dsimp [sumMasked, sumRange]
      cases elemNatBool k xs with
      | false =>
          dsimp
          rw [Int.add_zero]
          have hStep : sumRange f k + 0 ≤ sumRange f k + f k :=
            Int.add_le_add_left (hNonneg k) (sumRange f k)
          rw [Int.add_zero] at hStep
          exact Int.le_trans ih hStep
      | true =>
          dsimp
          exact Int.add_le_add_right ih (f k)

private theorem natEqBool_refl (k : Nat) : natEqBool k k = true := by
  induction k with
  | zero => rfl
  | succ m ih => exact ih

private theorem natEqBool_false_of_lt : ∀ (a b : Nat), a < b → natEqBool a b = false
  | 0, 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | a + 1, b + 1, h => natEqBool_false_of_lt a b (Nat.lt_of_succ_lt_succ h)

private theorem natEqBool_false_of_gt : ∀ (a b : Nat), b < a → natEqBool a b = false
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => natEqBool_false_of_gt a b (Nat.lt_of_succ_lt_succ h)

private theorem sumMasked_cons_above (f : Nat → Int) (x : Nat) (xs : List Nat) :
    ∀ k : Nat, k ≤ x → sumMasked f (x :: xs) k = sumMasked f xs k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ m ih =>
      have hmLe : m ≤ x := Nat.le_of_succ_le hk
      have hNe : natEqBool x m = false := natEqBool_false_of_gt x m hk
      have hNeSym : natEqBool m x = false := natEqBool_false_of_lt m x hk
      dsimp [sumMasked]
      rw [ih hmLe]
      have hEl : elemNatBool m (x :: xs) = elemNatBool m xs := by
        dsimp [elemNatBool]
        rw [hNeSym]
        rfl
      rw [hEl]

private theorem sumMasked_cons_below (f : Nat → Int) (x : Nat) (xs : List Nat)
    (hNotIn : elemNatBool x xs = false) :
    ∀ K : Nat, x < K → sumMasked f (x :: xs) K = f x + sumMasked f xs K := by
  intro K hLt
  induction K with
  | zero => exact False.elim (Nat.not_lt_zero x hLt)
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hLt) with hEq | hStillLt
      · subst hEq
        dsimp [sumMasked]
        rw [sumMasked_cons_above f x xs x (Nat.le_refl x)]
        have hHead : elemNatBool x (x :: xs) = true := by
          dsimp [elemNatBool]
          rw [natEqBool_refl x]
          rfl
        rw [hHead, hNotIn]
        dsimp
        rw [Int.add_zero, Int.add_comm]
      · have hNe : natEqBool k x = false := natEqBool_false_of_gt k x hStillLt
        dsimp [sumMasked]
        rw [ih hStillLt]
        have hEl : elemNatBool k (x :: xs) = elemNatBool k xs := by
          dsimp [elemNatBool]
          rw [hNe]
          rfl
        rw [hEl, Int.add_assoc]

private theorem sumByLabels_eq_sumMasked (f : Nat → Int) (K : Nat) :
    ∀ xs : List Nat, nodupNatBool xs = true → allBelowBool K xs = true →
      sumByLabels f xs = sumMasked f xs K := by
  intro xs
  induction xs with
  | nil =>
      intro _ _
      rw [sumMasked_nil]
      rfl
  | cons x rest ih =>
      intro hNod hBel
      dsimp [nodupNatBool] at hNod
      dsimp [allBelowBool] at hBel
      cases hE : elemNatBool x rest with
      | true =>
          rw [hE] at hNod
          exact Bool.noConfusion hNod
      | false =>
          rw [hE] at hNod
          have hNodRest : nodupNatBool rest = true := hNod
          cases hDec : decide (x < K) with
          | false =>
              rw [hDec] at hBel
              exact Bool.noConfusion hBel
          | true =>
              rw [hDec] at hBel
              have hXLt : x < K := of_decide_eq_true hDec
              have hBelRest : allBelowBool K rest = true := hBel
              dsimp [sumByLabels]
              rw [ih hNodRest hBelRest]
              rw [sumMasked_cons_below f x rest hE K hXLt]

private theorem sumByLabels_mono (g h : Nat → Int) (hLe : ∀ i, g i ≤ h i) (xs : List Nat) :
    sumByLabels g xs ≤ sumByLabels h xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons i rest ih =>
      dsimp [sumByLabels]
      exact Int.add_le_add (hLe i) ih

private theorem replicatePerfectTree_props (iv : DyadicIv128) (supMax : Int)
    (hIv : ivInSupBoxBool iv supMax = true) (d : Nat) :
    treeDepth (replicatePerfectTree iv d) = d ∧
    treeLeaves (replicatePerfectTree iv d) = (2 : Nat) ^ d ∧
    allTreeInSupBoxBool (replicatePerfectTree iv d) supMax = true := by
  induction d with
  | zero =>
      exact ⟨rfl, rfl, hIv⟩
  | succ k ih =>
      rcases ih with ⟨hDep, hLf, hBox⟩
      refine ⟨?_, ?_, ?_⟩
      · dsimp [replicatePerfectTree, treeDepth]
        rw [hDep]
        omega
      · dsimp [replicatePerfectTree, treeLeaves]
        rw [hLf, Nat.pow_succ]
        omega
      · dsimp [replicatePerfectTree, allTreeInSupBoxBool]
        rw [hBox]
        rfl

-- ============================================================================
-- 16 Verified Choice-Free Pure-Init Theorems
-- ============================================================================

theorem certTree_sumL2_nonneg (t : CertTree CellEntry) (hw : AllTreeWeightsNonneg t) :
    0 ≤ sumTreeL2 t := by
  induction t with
  | empty => exact Int.le_refl 0
  | leaf c =>
      dsimp [sumTreeL2, cellWeightedSq]
      dsimp [AllTreeWeightsNonneg] at hw
      exact Int.mul_nonneg hw (sq_nonneg_int c.resVal)
  | branch l r ihl ihr =>
      dsimp [AllTreeWeightsNonneg] at hw
      rcases hw with ⟨hwl, hwr⟩
      have hl : 0 ≤ sumTreeL2 l := ihl hwl
      have hr : 0 ≤ sumTreeL2 r := ihr hwr
      dsimp [sumTreeL2]
      omega

theorem certTree_sumL2_branch_additive (l r : CertTree CellEntry) :
    sumTreeL2 (.branch l r) = sumTreeL2 l + sumTreeL2 r :=
  rfl

theorem certTree_leaves_le_two_pow_depth {α : Type} (t : CertTree α) :
    treeLeaves t ≤ (2 : Nat) ^ treeDepth t := by
  induction t with
  | empty =>
      dsimp [treeLeaves, treeDepth]
      omega
  | leaf _ =>
      dsimp [treeLeaves, treeDepth]
      omega
  | branch l r ihl ihr =>
      dsimp [treeLeaves, treeDepth]
      let m := max (treeDepth l) (treeDepth r)
      have hml : treeDepth l ≤ m := by dsimp [m]; omega
      have hmr : treeDepth r ≤ m := by dsimp [m]; omega
      have hpl : (2 : Nat) ^ treeDepth l ≤ (2 : Nat) ^ m := two_pow_mono hml
      have hpr : (2 : Nat) ^ treeDepth r ≤ (2 : Nat) ^ m := two_pow_mono hmr
      have hStep : (2 : Nat) ^ (1 + m) = (2 : Nat) ^ m + (2 : Nat) ^ m := by
        have hEq : 1 + m = m + 1 := by omega
        rw [hEq, Nat.pow_succ]
        omega
      change treeLeaves l + treeLeaves r ≤ (2 : Nat) ^ (1 + m)
      rw [hStep]
      omega

theorem iabs_le_of_interval_constructive (iv : DyadicIv128) (x supMax : Int)
    (hLo : -supMax ≤ iv.lo) (hHi : iv.hi ≤ supMax)
    (hXLo : iv.lo ≤ x) (hXHi : x ≤ iv.hi) :
    iabs x ≤ supMax := by
  unfold iabs
  exact Decidable.byCases (p := 0 ≤ x)
    (fun hPos => by simp [hPos]; omega)
    (fun hNeg => by simp [hNeg]; omega)

theorem certTree_allInSupBox_sound (t : CertTree DyadicIv128) (iv : DyadicIv128) (x supMax : Int)
    (hTree : allTreeInSupBoxBool t supMax = true)
    (hMem : MemTree iv t)
    (hXLo : iv.lo ≤ x) (hXHi : x ≤ iv.hi) :
    iabs x ≤ supMax := by
  induction hMem with
  | leaf =>
      dsimp [allTreeInSupBoxBool, ivInSupBoxBool] at hTree
      have hProp : -supMax ≤ iv.lo ∧ iv.lo ≤ iv.hi ∧ iv.hi ≤ supMax := of_decide_eq_true hTree
      exact iabs_le_of_interval_constructive iv x supMax hProp.1 hProp.2.2 hXLo hXHi
  | left _ ih =>
      dsimp [allTreeInSupBoxBool] at hTree
      simp at hTree
      exact ih hTree.1
  | right _ ih =>
      dsimp [allTreeInSupBoxBool] at hTree
      simp at hTree
      exact ih hTree.2

theorem concrete_12cell_balanced_dyadic128_tree_certified :
    treeLeaves concrete12CellTree = 12 ∧
    treeDepth concrete12CellTree = 4 ∧
    allTreeInSupBoxBool concrete12CellTree (65 * scale128) = true := by
  decide

theorem perfect_16384leaf_depth14_cert_tree_certified :
    let t14 := replicatePerfectTree shearRefIv128 14
    treeDepth t14 = 14 ∧
    treeLeaves t14 = 16384 ∧
    allTreeInSupBoxBool t14 (65 * scale128) = true := by
  have hRef : ivInSupBoxBool shearRefIv128 (65 * scale128) = true := by decide
  have hProps := replicatePerfectTree_props shearRefIv128 (65 * scale128) hRef 14
  have hPow : (2 : Nat) ^ 14 = 16384 := by decide
  rcases hProps with ⟨hD, hL, hB⟩
  rw [hPow] at hL
  exact ⟨hD, hL, hB⟩

mutual
  private theorem elimTree_sum_eq_aux (f : Nat → Int) :
      (t : ElimTree) → sumElimTree f t = sumByLabels f (elimTreeLabels t)
    | .node lbl cs => by
        dsimp [sumElimTree, elimTreeLabels, sumByLabels]
        rw [elimForest_sum_eq_aux f cs]

  private theorem elimForest_sum_eq_aux (f : Nat → Int) :
      (ts : List ElimTree) → sumElimForest f ts = sumByLabels f (elimForestLabels ts)
    | [] => rfl
    | t :: ts => by
        dsimp [sumElimForest, elimForestLabels]
        rw [sumByLabels_append, elimTree_sum_eq_aux f t, elimForest_sum_eq_aux f ts]
end

theorem elimTree_sum_eq_label_list_sum (f : Nat → Int) (t : ElimTree) :
    sumElimTree f t = sumByLabels f (elimTreeLabels t) :=
  elimTree_sum_eq_aux f t

theorem elimTree_contraction_double_count_counterexample :
    nodupNatBool (elimTreeLabels badContractedTree) = false ∧
    sumRange demoBlockVal 2 < sumElimTree demoBlockVal badContractedTree := by
  decide

theorem affine_nodup_weighted_sum_le_range (f : Nat → Int) (K : Nat) (xs : List Nat)
    (hNonneg : ∀ i, 0 ≤ f i)
    (hNodup : nodupNatBool xs = true)
    (hBelow : allBelowBool K xs = true) :
    sumByLabels f xs ≤ sumRange f K := by
  rw [sumByLabels_eq_sumMasked f K xs hNodup hBelow]
  exact sumMasked_le_sumRange f xs hNonneg K

theorem affine_elimTree_domination_le_global_operator
    (p d nVal : Nat → Int) (K : Nat) (t : ElimTree)
    (hNodeDom : ∀ i, p i - d i ≤ nVal i)
    (hNonneg : ∀ i, 0 ≤ nVal i)
    (hNodup : nodupNatBool (elimTreeLabels t) = true)
    (hBelow : allBelowBool K (elimTreeLabels t) = true) :
    sumElimTree (fun i => p i - d i) t ≤ sumRange nVal K := by
  rw [elimTree_sum_eq_label_list_sum]
  have h1 : sumByLabels (fun i => p i - d i) (elimTreeLabels t) ≤
      sumByLabels nVal (elimTreeLabels t) :=
    sumByLabels_mono (fun i => p i - d i) nVal hNodeDom (elimTreeLabels t)
  have h2 : sumByLabels nVal (elimTreeLabels t) ≤ sumRange nVal K :=
    affine_nodup_weighted_sum_le_range nVal K (elimTreeLabels t) hNonneg hNodup hBelow
  exact Int.le_trans h1 h2

theorem concrete_affine_5node_elimTree_certified :
    nodupNatBool (elimTreeLabels concreteAffine5Tree) = true ∧
    allBelowBool 5 (elimTreeLabels concreteAffine5Tree) = true ∧
    sumElimTree demoBlockVal concreteAffine5Tree = sumRange demoBlockVal 5 := by
  decide

theorem bilinear_lamb_harmonic_sumset_complete :
    (∀ l1 : Nat, l1 ≤ 2 → ∀ l2 : Nat, l2 ≤ 2 → l1 + l2 ≤ 4 ∧ l1 - l2 ≤ 4 ∧ l2 - l1 ≤ 4) ∧
    (1 + 2 > 2 ∧ 2 + 2 > 2) := by
  refine ⟨?_, by decide⟩
  intro l1 hl1 l2 hl2
  have h24 : (2 : Nat) ≤ 4 := by decide
  refine ⟨Nat.add_le_add hl1 hl2, ?_, ?_⟩
  · exact Nat.le_trans (Nat.sub_le l1 l2) (Nat.le_trans hl1 h24)
  · exact Nat.le_trans (Nat.sub_le l2 l1) (Nat.le_trans hl2 h24)

theorem nyquist_n9_dealiases_quadratic_lh4_while_n4_aliases :
    noAliasingModBool 9 quadraticHarmonicWindow = true ∧
    noAliasingModBool 4 quadraticHarmonicWindow = false := by
  decide

theorem cubic_gapGradCoeff_39_50_upper_131_over_100_certified :
    let wNum : Int := 39
    let wDen : Int := 50
    let gUpNum : Int := 131
    let gUpDen : Int := 100
    4 * wDen * (gUpDen * gUpDen) < (gUpNum * gUpNum) * (3 * wNum) := by
  decide

theorem wave6_choice_free_cert_tree_affine_and_hodge_master_bridge
    (Ptree Pscale Paffine Phodge Pgap BreakdownSpace BreakdownTorus : Prop)
    (hBundle : Wave6MasterBundle Ptree Pscale Paffine Phodge Pgap)
    (hCond : Ptree → Pscale → Paffine → Phodge → Pgap → BreakdownSpace ∧ BreakdownTorus) :
    BreakdownSpace ∧ BreakdownTorus := by
  rcases hBundle with ⟨h1, h2, h3, h4, h5⟩
  exact hCond h1 h2 h3 h4 h5

end BalancedCertTreeCertifier
