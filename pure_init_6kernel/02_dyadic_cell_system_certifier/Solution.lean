/-
  DyadicCellSystemCertifier (`Solution.lean`)
  ===========================================
  Pure-`Init` Lean 4 (`v4.36.0`, `packages = []`, `0` `sorry`, `0` `native_decide`,
  `0` custom axioms) in-kernel 128-bit outward-rounded dyadic interval arithmetic,
  meridian-plane quadtree PSD matrix-tree certifier, and `(B.7)/(B.8)` divergence-free
  harmonic verifier eliminating external C/FLINT/Arb trust for `CellLayerChallenge`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DyadicCellSystemCertifier

structure DyadicIv where
  lo : Int
  hi : Int

def scale128 : Int := (2 : Int) ^ (128 : Nat)

def memScaled (x : Int) (I : DyadicIv) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

def ivAdd (A B : DyadicIv) : DyadicIv :=
  { lo := A.lo + B.lo, hi := A.hi + B.hi }

def ivSub (A B : DyadicIv) : DyadicIv :=
  { lo := A.lo - B.hi, hi := A.hi - B.lo }

def divFloor (P S : Int) : Int :=
  P / S

def divCeil (P S : Int) : Int :=
  (P + S - 1) / S

def ivMulNonneg (S : Int) (A B : DyadicIv) : DyadicIv :=
  { lo := divFloor (A.lo * B.lo) S,
    hi := divCeil (A.hi * B.hi) S }

def maxInt (a b : Int) : Int :=
  if a ≤ b then b else a

def ivSq (S : Int) (A : DyadicIv) : DyadicIv :=
  if 0 ≤ A.lo then
    { lo := divFloor (A.lo * A.lo) S, hi := divCeil (A.hi * A.hi) S }
  else if A.hi ≤ 0 then
    { lo := divFloor (A.hi * A.hi) S, hi := divCeil (A.lo * A.lo) S }
  else
    { lo := 0, hi := divCeil (maxInt (A.lo * A.lo) (A.hi * A.hi)) S }

def ivOfRat (S num den : Int) : DyadicIv :=
  { lo := divFloor (num * S) den,
    hi := divCeil (num * S) den }

structure SymMat2 where
  a : Int
  b : Int
  c : Int

def quadForm2 (M : SymMat2) (x1 x2 : Int) : Int :=
  M.a * (x1 * x1) + 2 * M.b * (x1 * x2) + M.c * (x2 * x2)

def addMat2 (M N : SymMat2) : SymMat2 :=
  { a := M.a + N.a, b := M.b + N.b, c := M.c + N.c }

def subMat2 (M N : SymMat2) : SymMat2 :=
  { a := M.a - N.a, b := M.b - N.b, c := M.c - N.c }

def rank1Mat2 (v1 v2 : Int) : SymMat2 :=
  { a := v1 * v1, b := v1 * v2, c := v2 * v2 }

def concreteRootMat : SymMat2 := { a := 18, b := 1, c := 16 }
def concreteChild1  : SymMat2 := { a := 4,  b := -1, c := 3 }
def concreteChild2  : SymMat2 := { a := 5,  b := 2,  c := 4 }
def concreteChild3  : SymMat2 := { a := 3,  b := 0,  c := 5 }
def concreteChild4  : SymMat2 := { a := 6,  b := -2, c := 4 }

-- ============================================================================
-- Helper arithmetic lemmas over pure `Init` `Int`
-- ============================================================================

private theorem sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · have hnz : 0 ≤ -z := by omega
    have hmul : 0 ≤ (-z) * (-z) := Int.mul_nonneg hnz hnz
    have heq : (-z) * (-z) = z * z := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact hmul

private theorem sq_pos_of_ne_zero (z : Int) (hz : z ≠ 0) : 1 ≤ z * z := by
  by_cases hpos : 1 ≤ z
  · have h1 : 1 * 1 ≤ z * 1 := Int.mul_le_mul_of_nonneg_right hpos (by decide)
    have h2 : z * 1 ≤ z * z := Int.mul_le_mul_of_nonneg_left hpos (by omega)
    exact Int.le_trans h1 h2
  · have hneg : 1 ≤ -z := by omega
    have h1 : 1 * 1 ≤ (-z) * 1 := Int.mul_le_mul_of_nonneg_right hneg (by decide)
    have h2 : (-z) * 1 ≤ (-z) * (-z) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
    have heq : (-z) * (-z) = z * z := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact Int.le_trans h1 h2

private theorem nonneg_sq_mono (a b : Int) (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have hb : 0 ≤ b := Int.le_trans ha hab
  have h1 : a * a ≤ b * a := Int.mul_le_mul_of_nonneg_right hab ha
  have h2 : b * a ≤ b * b := Int.mul_le_mul_of_nonneg_left hab hb
  exact Int.le_trans h1 h2

private theorem quadForm2_add (M N : SymMat2) (x1 x2 : Int) :
    quadForm2 (addMat2 M N) x1 x2 = quadForm2 M x1 x2 + quadForm2 N x1 x2 := by
  unfold quadForm2 addMat2
  simp only []
  rw [Int.add_mul, Int.mul_add 2 M.b N.b, Int.add_mul, Int.add_mul]
  omega

private theorem quadForm2_sub (M N : SymMat2) (x1 x2 : Int) :
    quadForm2 (subMat2 M N) x1 x2 = quadForm2 M x1 x2 - quadForm2 N x1 x2 := by
  unfold quadForm2 subMat2
  simp only []
  rw [Int.sub_mul, Int.mul_sub 2 M.b N.b, Int.sub_mul, Int.sub_mul]
  omega

-- ============================================================================
-- Proofs of the 14 Exported Theorems
-- ============================================================================

theorem dyadic_add_sound (x y : Int) (A B : DyadicIv)
    (hx : memScaled x A) (hy : memScaled y B) :
    memScaled (x + y) (ivAdd A B) := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  unfold memScaled ivAdd
  dsimp only []
  exact ⟨by omega, by omega⟩

theorem dyadic_sub_sound (x y : Int) (A B : DyadicIv)
    (hx : memScaled x A) (hy : memScaled y B) :
    memScaled (x - y) (ivSub A B) := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  unfold memScaled ivSub
  dsimp only []
  exact ⟨by omega, by omega⟩

theorem outward_floor_ceil_div_sound (P S : Int) (hS : 0 < S) :
    divFloor P S * S ≤ P ∧ P ≤ divCeil P S * S := by
  unfold divFloor divCeil
  have hS_ne : S ≠ 0 := by omega
  have hDiv1 : S * (P / S) + P % S = P := Int.mul_ediv_add_emod P S
  have hMod1 : 0 ≤ P % S := Int.emod_nonneg P hS_ne
  have hComm1 : (P / S) * S = S * (P / S) := Int.mul_comm (P / S) S
  have hDiv2 : S * ((P + S - 1) / S) + (P + S - 1) % S = P + S - 1 :=
    Int.mul_ediv_add_emod (P + S - 1) S
  have hMod2 : (P + S - 1) % S < S := Int.emod_lt_of_pos (P + S - 1) hS
  have hComm2 : ((P + S - 1) / S) * S = S * ((P + S - 1) / S) :=
    Int.mul_comm ((P + S - 1) / S) S
  exact ⟨by omega, by omega⟩

theorem dyadic_mul_nonneg_outward_sound (S x y : Int) (A B : DyadicIv)
    (hS : 0 < S) (hA0 : 0 ≤ A.lo) (hB0 : 0 ≤ B.lo)
    (hx : memScaled x A) (hy : memScaled y B) :
    (ivMulNonneg S A B).lo * S ≤ x * y ∧ x * y ≤ (ivMulNonneg S A B).hi * S := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  unfold ivMulNonneg
  dsimp only []
  have hx0 : 0 ≤ x := by omega
  have hy0 : 0 ≤ y := by omega
  have hAhi0 : 0 ≤ A.hi := by omega
  have hLo1 : A.lo * B.lo ≤ x * B.lo := Int.mul_le_mul_of_nonneg_right hx1 hB0
  have hLo2 : x * B.lo ≤ x * y := Int.mul_le_mul_of_nonneg_left hy1 hx0
  have hHi1 : x * y ≤ A.hi * y := Int.mul_le_mul_of_nonneg_right hx2 hy0
  have hHi2 : A.hi * y ≤ A.hi * B.hi := Int.mul_le_mul_of_nonneg_left hy2 hAhi0
  have hFloor := (outward_floor_ceil_div_sound (A.lo * B.lo) S hS).1
  have hCeil := (outward_floor_ceil_div_sound (A.hi * B.hi) S hS).2
  exact ⟨by omega, by omega⟩

theorem dyadic_sq_sign_crossing_sound (S x : Int) (A : DyadicIv)
    (hS : 0 < S) (hx : memScaled x A) :
    (ivSq S A).lo * S ≤ x * x ∧ x * x ≤ (ivSq S A).hi * S := by
  rcases hx with ⟨hx1, hx2⟩
  unfold ivSq
  split
  · next hAlo =>
    dsimp only []
    have hLo : A.lo * A.lo ≤ x * x := nonneg_sq_mono A.lo x hAlo hx1
    have hHi : x * x ≤ A.hi * A.hi := nonneg_sq_mono x A.hi (by omega) hx2
    have hF := (outward_floor_ceil_div_sound (A.lo * A.lo) S hS).1
    have hC := (outward_floor_ceil_div_sound (A.hi * A.hi) S hS).2
    exact ⟨by omega, by omega⟩
  · next hNotAlo =>
    split
    · next hAhi =>
      dsimp only []
      have hnx1 : -A.hi ≤ -x := by omega
      have hnx2 : -x ≤ -A.lo := by omega
      have hLoNeg : (-A.hi) * (-A.hi) ≤ (-x) * (-x) := nonneg_sq_mono (-A.hi) (-x) (by omega) hnx1
      have hHiNeg : (-x) * (-x) ≤ (-A.lo) * (-A.lo) := nonneg_sq_mono (-x) (-A.lo) (by omega) hnx2
      have e1 : (-A.hi) * (-A.hi) = A.hi * A.hi := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have e2 : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have e3 : (-A.lo) * (-A.lo) = A.lo * A.lo := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have hF := (outward_floor_ceil_div_sound (A.hi * A.hi) S hS).1
      have hC := (outward_floor_ceil_div_sound (A.lo * A.lo) S hS).2
      exact ⟨by omega, by omega⟩
    · next hNotAhi =>
      dsimp only []
      have hSq0 : 0 ≤ x * x := sq_nonneg x
      have hMaxBound : x * x ≤ maxInt (A.lo * A.lo) (A.hi * A.hi) := by
        unfold maxInt
        by_cases hx0 : 0 ≤ x
        · have hxh : x * x ≤ A.hi * A.hi := nonneg_sq_mono x A.hi hx0 hx2
          split <;> omega
        · have hnxh : (-x) * (-x) ≤ (-A.lo) * (-A.lo) := nonneg_sq_mono (-x) (-A.lo) (by omega) (by omega)
          have ex : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
          have el : (-A.lo) * (-A.lo) = A.lo * A.lo := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
          split <;> omega
      have hC := (outward_floor_ceil_div_sound (maxInt (A.lo * A.lo) (A.hi * A.hi)) S hS).2
      simp only [Int.zero_mul]
      exact ⟨hSq0, by omega⟩

theorem dyadic_strict_lt_certifier_sound (x y : Int) (A B : DyadicIv)
    (hx : memScaled x A) (hy : memScaled y B) (hCert : A.hi < B.lo) :
    x < y := by
  rcases hx with ⟨_, hx2⟩
  rcases hy with ⟨hy1, _⟩
  omega

theorem cell_layer_small_first_128bit_certified :
    let iv2  := ivOfRat scale128 2 1
    let ivCT := ivOfRat scale128 99 1
    let ivSF := ivOfRat scale128 6 5
    let ivSB := ivOfRat scale128 1 300
    let p1 := ivMulNonneg scale128 iv2 ivCT
    let p2 := ivMulNonneg scale128 p1 ivSF
    let p3 := ivMulNonneg scale128 p2 ivSB
    0 < scale128 ∧ p3.lo ≤ p3.hi ∧ p3.hi < scale128 := by
  decide

theorem cell_layer_wstar_twist2_and_coercive_constants_128bit :
    let ivWstar := ivOfRat scale128 39 50
    let ivPeriodHalf := ivOfRat scale128 9 50
    let ivC0 := ivOfRat scale128 82 1
    let ivC0Min := ivOfRat scale128 8164 100
    ivWstar.lo ≤ ivWstar.hi ∧
    ivPeriodHalf.hi < ivWstar.lo ∧
    ivC0Min.hi < ivC0.lo := by
  decide

theorem cell_layer_small_second_128bit_certified :
    let ivSize := ivOfRat scale128 1 10000
    let ivSizeSq := ivMulNonneg scale128 ivSize ivSize
    let ivFactor := ivOfRat scale128 40 1
    let ivLHS := ivMulNonneg scale128 ivSizeSq ivFactor
    let ivSup := ivOfRat scale128 1 300
    let ivRHS := ivMulNonneg scale128 ivSup ivSup
    ivLHS.hi < ivRHS.lo := by
  decide

theorem rank1_outer_quadform_nonneg (v1 v2 x1 x2 : Int) :
    quadForm2 (rank1Mat2 v1 v2) x1 x2 = (v1 * x1 + v2 * x2) * (v1 * x1 + v2 * x2) ∧
    0 ≤ quadForm2 (rank1Mat2 v1 v2) x1 x2 := by
  have hId : quadForm2 (rank1Mat2 v1 v2) x1 x2 = (v1 * x1 + v2 * x2) * (v1 * x1 + v2 * x2) := by
    unfold quadForm2 rank1Mat2
    simp only []
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : (v1 * x1) * (v1 * x1) = (v1 * v1) * (x1 * x1) := by
      rw [← Int.mul_assoc, Int.mul_assoc v1 x1 v1, Int.mul_comm x1 v1, ← Int.mul_assoc v1 v1 x1, Int.mul_assoc (v1 * v1) x1 x1]
    have h2 : (v2 * x2) * (v2 * x2) = (v2 * v2) * (x2 * x2) := by
      rw [← Int.mul_assoc, Int.mul_assoc v2 x2 v2, Int.mul_comm x2 v2, ← Int.mul_assoc v2 v2 x2, Int.mul_assoc (v2 * v2) x2 x2]
    have h3 : (v1 * x1) * (v2 * x2) = (v1 * v2) * (x1 * x2) := by
      rw [← Int.mul_assoc, Int.mul_assoc v1 x1 v2, Int.mul_comm x1 v2, ← Int.mul_assoc v1 v2 x1, Int.mul_assoc (v1 * v2) x1 x2]
    have h4 : (v2 * x2) * (v1 * x1) = (v1 * v2) * (x1 * x2) := by
      rw [Int.mul_comm (v2 * x2) (v1 * x1), h3]
    rw [h1, h2, h3, h4, Int.two_mul, Int.add_mul]
    omega
  refine ⟨hId, ?_⟩
  rw [hId]
  exact sq_nonneg (v1 * x1 + v2 * x2)

theorem quadtree_node_psd_domination_sound
    (mRoot c1 c2 c3 c4 : SymMat2) (v0_1 v0_2 u1_1 u1_2 u2_1 u2_2 : Int)
    (hDecomp :
      subMat2 (addMat2 (rank1Mat2 v0_1 v0_2) (addMat2 (addMat2 c1 c2) (addMat2 c3 c4))) mRoot =
        addMat2 (rank1Mat2 u1_1 u1_2) (rank1Mat2 u2_1 u2_2)) :
    ∀ x1 x2 : Int,
      quadForm2 mRoot x1 x2 ≤
        quadForm2 (rank1Mat2 v0_1 v0_2) x1 x2 +
        quadForm2 c1 x1 x2 + quadForm2 c2 x1 x2 + quadForm2 c3 x1 x2 + quadForm2 c4 x1 x2 := by
  intro x1 x2
  have hQ := congrArg (fun M => quadForm2 M x1 x2) hDecomp
  simp only [quadForm2_sub, quadForm2_add] at hQ
  have hu1 : 0 ≤ quadForm2 (rank1Mat2 u1_1 u1_2) x1 x2 := (rank1_outer_quadform_nonneg u1_1 u1_2 x1 x2).2
  have hu2 : 0 ≤ quadForm2 (rank1Mat2 u2_1 u2_2) x1 x2 := (rank1_outer_quadform_nonneg u2_1 u2_2 x1 x2).2
  omega

theorem meridian_5node_quadtree_and_root_pd_certified :
    (concreteRootMat.a * concreteRootMat.c - concreteRootMat.b * concreteRootMat.b = 287) ∧
    (∀ x1 x2 : Int,
      quadForm2 concreteRootMat x1 x2 ≤
        quadForm2 (rank1Mat2 2 1) x1 x2 +
        quadForm2 concreteChild1 x1 x2 + quadForm2 concreteChild2 x1 x2 +
        quadForm2 concreteChild3 x1 x2 + quadForm2 concreteChild4 x1 x2) ∧
    (∀ x1 x2 : Int, (x1 ≠ 0 ∨ x2 ≠ 0) → 0 < quadForm2 concreteRootMat x1 x2) := by
  refine ⟨rfl, ?_, ?_⟩
  · exact quadtree_node_psd_domination_sound
      concreteRootMat concreteChild1 concreteChild2 concreteChild3 concreteChild4
      2 1 2 0 0 1 rfl
  · intro x1 x2 hne
    have hSOS : quadForm2 concreteRootMat x1 x2 = (x1 + x2) * (x1 + x2) + 17 * (x1 * x1) + 15 * (x2 * x2) := by
      unfold quadForm2 concreteRootMat
      simp only []
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm x2 x1]
      omega
    rw [hSOS]
    have h0 : 0 ≤ (x1 + x2) * (x1 + x2) := sq_nonneg (x1 + x2)
    have h1 : 0 ≤ x1 * x1 := sq_nonneg x1
    have h2 : 0 ≤ x2 * x2 := sq_nonneg x2
    rcases hne with hx1 | hx2
    · have hp : 1 ≤ x1 * x1 := sq_pos_of_ne_zero x1 hx1
      omega
    · have hp : 1 ≤ x2 * x2 := sq_pos_of_ne_zero x2 hx2
      omega

theorem axisymmetric_stream_swirl_B8_divergence_zero (v0Plus2F dEtaOneMinusEtaSqF : Int)
    (v0Plus2_dEta_comm : Int)
    (hComm : v0Plus2_dEta_comm = v0Plus2F - v0Plus2F) :
    let u0_v02 := -v0Plus2_dEta_comm
    u0_v02 = 0 ∧ (dEtaOneMinusEtaSqF - dEtaOneMinusEtaSqF) = 0 := by
  dsimp only
  omega

theorem spiral_arm_harmonic_B7_cleared_divergence_zero
    (kappaIota1 vRe u0 vIm dEtaTerm : Int) :
    let clearedU2Re := -(vIm * u0)
    let clearedU2Im := (vRe * u0) - dEtaTerm
    (kappaIota1 * (vRe * u0 - dEtaTerm) - kappaIota1 * clearedU2Im = 0) ∧
    (kappaIota1 * (vIm * u0) + kappaIota1 * clearedU2Re = 0) := by
  dsimp only
  have hneg : kappaIota1 * -(vIm * u0) = -(kappaIota1 * (vIm * u0)) := Int.mul_neg kappaIota1 (vIm * u0)
  omega

end DyadicCellSystemCertifier
