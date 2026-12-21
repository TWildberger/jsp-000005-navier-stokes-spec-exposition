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
-- 16 Challenge Theorems
-- ============================================================================

theorem certTree_sumL2_nonneg (t : CertTree CellEntry) (hw : AllTreeWeightsNonneg t) :
    0 ≤ sumTreeL2 t := by
  sorry

theorem certTree_sumL2_branch_additive (l r : CertTree CellEntry) :
    sumTreeL2 (.branch l r) = sumTreeL2 l + sumTreeL2 r := by
  sorry

theorem certTree_leaves_le_two_pow_depth {α : Type} (t : CertTree α) :
    treeLeaves t ≤ (2 : Nat) ^ treeDepth t := by
  sorry

theorem iabs_le_of_interval_constructive (iv : DyadicIv128) (x supMax : Int)
    (hLo : -supMax ≤ iv.lo) (hHi : iv.hi ≤ supMax)
    (hXLo : iv.lo ≤ x) (hXHi : x ≤ iv.hi) :
    iabs x ≤ supMax := by
  sorry

theorem certTree_allInSupBox_sound (t : CertTree DyadicIv128) (iv : DyadicIv128) (x supMax : Int)
    (hTree : allTreeInSupBoxBool t supMax = true)
    (hMem : MemTree iv t)
    (hXLo : iv.lo ≤ x) (hXHi : x ≤ iv.hi) :
    iabs x ≤ supMax := by
  sorry

theorem concrete_12cell_balanced_dyadic128_tree_certified :
    treeLeaves concrete12CellTree = 12 ∧
    treeDepth concrete12CellTree = 4 ∧
    allTreeInSupBoxBool concrete12CellTree (65 * scale128) = true := by
  sorry

theorem perfect_16384leaf_depth14_cert_tree_certified :
    let t14 := replicatePerfectTree shearRefIv128 14
    treeDepth t14 = 14 ∧
    treeLeaves t14 = 16384 ∧
    allTreeInSupBoxBool t14 (65 * scale128) = true := by
  sorry

theorem elimTree_sum_eq_label_list_sum (f : Nat → Int) (t : ElimTree) :
    sumElimTree f t = sumByLabels f (elimTreeLabels t) := by
  sorry

theorem elimTree_contraction_double_count_counterexample :
    nodupNatBool (elimTreeLabels badContractedTree) = false ∧
    sumRange demoBlockVal 2 < sumElimTree demoBlockVal badContractedTree := by
  sorry

theorem affine_nodup_weighted_sum_le_range (f : Nat → Int) (K : Nat) (xs : List Nat)
    (hNonneg : ∀ i, 0 ≤ f i)
    (hNodup : nodupNatBool xs = true)
    (hBelow : allBelowBool K xs = true) :
    sumByLabels f xs ≤ sumRange f K := by
  sorry

theorem affine_elimTree_domination_le_global_operator
    (p d nVal : Nat → Int) (K : Nat) (t : ElimTree)
    (hNodeDom : ∀ i, p i - d i ≤ nVal i)
    (hNonneg : ∀ i, 0 ≤ nVal i)
    (hNodup : nodupNatBool (elimTreeLabels t) = true)
    (hBelow : allBelowBool K (elimTreeLabels t) = true) :
    sumElimTree (fun i => p i - d i) t ≤ sumRange nVal K := by
  sorry

theorem concrete_affine_5node_elimTree_certified :
    nodupNatBool (elimTreeLabels concreteAffine5Tree) = true ∧
    allBelowBool 5 (elimTreeLabels concreteAffine5Tree) = true ∧
    sumElimTree demoBlockVal concreteAffine5Tree = sumRange demoBlockVal 5 := by
  sorry

theorem bilinear_lamb_harmonic_sumset_complete :
    (∀ l1 : Nat, l1 ≤ 2 → ∀ l2 : Nat, l2 ≤ 2 → l1 + l2 ≤ 4 ∧ l1 - l2 ≤ 4 ∧ l2 - l1 ≤ 4) ∧
    (1 + 2 > 2 ∧ 2 + 2 > 2) := by
  sorry

theorem nyquist_n9_dealiases_quadratic_lh4_while_n4_aliases :
    noAliasingModBool 9 quadraticHarmonicWindow = true ∧
    noAliasingModBool 4 quadraticHarmonicWindow = false := by
  sorry

theorem cubic_gapGradCoeff_39_50_upper_131_over_100_certified :
    let wNum : Int := 39
    let wDen : Int := 50
    let gUpNum : Int := 131
    let gUpDen : Int := 100
    4 * wDen * (gUpDen * gUpDen) < (gUpNum * gUpNum) * (3 * wNum) := by
  sorry

theorem wave6_choice_free_cert_tree_affine_and_hodge_master_bridge
    (Ptree Pscale Paffine Phodge Pgap BreakdownSpace BreakdownTorus : Prop)
    (hBundle : Wave6MasterBundle Ptree Pscale Paffine Phodge Pgap)
    (hCond : Ptree → Pscale → Paffine → Phodge → Pgap → BreakdownSpace ∧ BreakdownTorus) :
    BreakdownSpace ∧ BreakdownTorus := by
  sorry

end BalancedCertTreeCertifier
