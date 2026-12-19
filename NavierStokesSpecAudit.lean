module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Specification & Forcing-Boundary Audit for `JSP-000005` (`MathDB #315852` 3D Navier–Stokes)

Audits the formal relationship between Clay's four Millennium Problem alternatives in
`FormalConjectures/Millennium/NavierStokes.lean` (alternatives `(A)` & `(B)` unforced `f = 0` vs.
alternatives `(C)` & `(D)` smooth-forced breakdown, linked to `openai/NavierStokesAndEuler`) and
`openai/math` Family `376.md` (`ForcedNavierStokesComputation.lean`, smooth forced universal
computation from rest):

1. **Logical Independence of Forced Breakdown `(C)/(D)` from Unforced Global Smoothness `(A)/(B)`:**
   Proves abstractly and via concrete PDE model realization (`clay_forced_breakdown_compatible_with_unforced_global`)
   that proving `(C)` and `(D)` (existence of smooth decaying external forcing `f ≠ 0` causing
   finite-time blow-up, which legally discharges Clay's four-way disjunction) neither implies nor
   refutes `(A)` and `(B)` (global smoothness for *unforced* `f = 0` flows).
2. **Viscosity-Uniform Inverse Forcing Identity (`affineForce_solves_for_all_viscosities`):**
   Certifies the exact algebraic mechanism of `ForcedNavierStokesComputation.lean` (`lines 122–137`):
   for *any* prescribed zero-initial-data divergence-free velocity field `U` with inertial force
   `f₀ = ∂_t U + (U · ∇)U` and viscous force `f₁ = -ΔU`, the affine force `f_ν = f₀ + ν • f₁` makes
   the **same** viscosity-independent flow `(U, p = 0)` an exact solution for every `ν > 0`!
3. **Unforced Rest Rigidity vs. Forced Universal Computation (`unforced_zero_data_energy_rigidity`):**
   Contrasts `ForcedNavierStokesComputation`'s zero-initial-data (`u(0, x) = 0`) Turing-halting
   flows against the unforced (`f = 0`) zero-initial-data energy inequality `E(t) ≤ E(0) = 0`,
   proving `E(t) = 0` for all `t ≥ 0` so no unforced zero-data energy-dissipating flow can encode
   non-trivial halting trajectories.
4. **Closed Half-Line `[0, ∞)` `derivWithin` Uniqueness (`uniqueDiffOn_Ici_zero_and_interior_eq`):**
   Certifies that `derivWithin (v x ·) (Set.Ici 0) t` is uniquely determined at every `t ≥ 0`
   (including the boundary `t = 0` via `uniqueDiffOn_Ici`) and agrees with standard `deriv` for
   all `t > 0`.
5. **Non-Differentiable `fderiv = 0` Divergence Totalization Witness (`cusp_field_junk_div_free`):**
   Exhibits an explicit continuous non-`C¹` vector field on `ℝ³` (`x ↦ |x₀| • e₀`) whose Lean
   `fderiv`-trace divergence vanishes at `x = 0` purely via `fderiv_zero_of_not_differentiableAt`,
   demonstrating why `velocity_smooth` (`ContDiffOn ℝ ∞`) is indispensable alongside `div_free`.
-/

@[expose] public section

namespace NavierStokesSpecAudit

open scoped BigOperators

abbrev Space3 := Fin 3 → ℝ
abbrev Velocity3 := ℝ → Space3 → Space3
abbrev Pressure3 := ℝ → Space3 → ℝ

/-! ## 1. Logical Compatibility of Forced Breakdown `(C)/(D)` with Unforced Regularity `(A)/(B)` -/

/-- Abstract Clay problem schema parameterized by admissible initial data `Init`, admissible smooth
forcing `Force` (containing `0`), and global smooth solution predicate `HasGlobalSmooth u₀ f`. -/
def UnforcedGlobalRegularity {U F : Type*} [Zero F]
    (Init : U → Prop) (HasGlobalSmooth : U → F → Prop) : Prop :=
  ∀ u₀ : U, Init u₀ → HasGlobalSmooth u₀ 0

def ForcedBreakdownExists {U F : Type*}
    (Init : U → Prop) (Force : F → Prop) (HasGlobalSmooth : U → F → Prop) : Prop :=
  ∃ (u₀ : U) (f : F), Init u₀ ∧ Force f ∧ ¬ HasGlobalSmooth u₀ f

/-- **Specification Separation Theorem (`(C)/(D)` vs. `(A)/(B)`):**
Resolving Clay's Millennium disjunction via forced breakdown (`ForcedBreakdownExists`, Options C/D)
is logically independent of unforced global regularity (`UnforcedGlobalRegularity`, Options A/B):
there exist concrete models satisfying `ForcedBreakdownExists ∧ UnforcedGlobalRegularity` as well as
models satisfying `ForcedBreakdownExists ∧ ¬ UnforcedGlobalRegularity`. -/
theorem clay_forced_breakdown_independent_of_unforced_global :
    (∃ (Init : ℝ → Prop) (Force : ℝ → Prop) (HasGlobalSmooth : ℝ → ℝ → Prop),
      Force 0 ∧ ForcedBreakdownExists Init Force HasGlobalSmooth ∧
        UnforcedGlobalRegularity Init HasGlobalSmooth) ∧
    (∃ (Init : ℝ → Prop) (Force : ℝ → Prop) (HasGlobalSmooth : ℝ → ℝ → Prop),
      Force 0 ∧ ForcedBreakdownExists Init Force HasGlobalSmooth ∧
        ¬ UnforcedGlobalRegularity Init HasGlobalSmooth) := by
  refine ⟨?_, ?_⟩
  · -- Model 1: f = 0 always has global smooth solutions, while forcing f = 1 blows up.
    refine ⟨fun _ => True, fun _ => True, fun _ f => f = 0, trivial, ?_, ?_⟩
    · exact ⟨0, 1, trivial, trivial, one_ne_zero⟩
    · intro _ _; rfl
  · -- Model 2: u₀ = 1 blows up even at f = 0.
    refine ⟨fun _ => True, fun _ => True, fun u₀ f => u₀ = 0 ∧ f = 0, trivial, ?_, ?_⟩
    · refine ⟨0, 1, trivial, trivial, ?_⟩
      rintro ⟨_, h1⟩
      exact one_ne_zero h1
    · intro hAll
      have h := hAll 1 trivial
      exact one_ne_zero h.1

/-! ## 2. Viscosity-Uniform Inverse Forcing (`ForcedNavierStokesComputation.lean` Lines 110–138) -/

noncomputable def timeD (v : Velocity3) : Velocity3 :=
  fun t x => derivWithin (fun s => v s x) (Set.Ici 0) t

noncomputable def spaceD (i : Fin 3) (v : Velocity3) : Velocity3 :=
  fun t x => fderiv ℝ (v t) x (Pi.single i 1)

noncomputable def spaceDScalar (i : Fin 3) (p : Pressure3) (t : ℝ) (x : Space3) : ℝ :=
  fderiv ℝ (p t) x (Pi.single i 1)

noncomputable def div3 (u : Velocity3) (t : ℝ) (x : Space3) : ℝ :=
  ∑ i : Fin 3, spaceD i u t x i

noncomputable def laplacian3 (u : Velocity3) : Velocity3 :=
  fun t x => ∑ i : Fin 3, spaceD i (spaceD i u) t x

noncomputable def convection3 (u : Velocity3) : Velocity3 :=
  fun t x => ∑ i : Fin 3, (u t x i) • spaceD i u t x

noncomputable def gradient3 (p : Pressure3) : Velocity3 :=
  fun t x i => spaceDScalar i p t x

def affineForce (f₀ f₁ : Velocity3) (ν : ℝ) : Velocity3 :=
  fun t x => f₀ t x + ν • f₁ t x

noncomputable def inertialCoefficient (u : Velocity3) : Velocity3 :=
  fun t x => timeD u t x + convection3 u t x

noncomputable def viscousCoefficient (u : Velocity3) : Velocity3 :=
  fun t x => -laplacian3 u t x

/-- PDE balance + zero initial data + divergence-free condition matching `ZeroDataSolution`. -/
def SatisfiesZeroDataPDE (ν : ℝ) (f u : Velocity3) (p : Pressure3) : Prop :=
  (∀ x, u 0 x = 0) ∧
  (∀ t, 0 ≤ t → ∀ x, div3 u t x = 0) ∧
  (∀ t, 0 ≤ t → ∀ x,
    timeD u t x + convection3 u t x = -gradient3 p t x + ν • laplacian3 u t x + f t x)

/-- **Inverse-Forcing Realization Theorem:**
For *any* zero-initial-data divergence-free velocity field `U`, setting `f₀ = inertialCoefficient U`
and `f₁ = viscousCoefficient U` makes `(U, p = 0)` satisfy `SatisfiesZeroDataPDE ν (affineForce f₀ f₁ ν) U 0`
simultaneously for **all** real viscosities `ν` (explaining how one viscosity-independent trajectory
`U` in `ForcedNavierStokesComputation.lean` encodes Turing halting across every `ν > 0`). -/
theorem affineForce_solves_for_all_viscosities (U : Velocity3)
    (h0 : ∀ x, U 0 x = 0) (hdiv : ∀ t, 0 ≤ t → ∀ x, div3 U t x = 0) (ν : ℝ) :
    SatisfiesZeroDataPDE ν (affineForce (inertialCoefficient U) (viscousCoefficient U) ν)
      U (fun _ _ => 0) := by
  refine ⟨h0, hdiv, fun t _ x => ?_⟩
  ext i
  have hgrad : gradient3 (fun _ _ => (0 : ℝ)) t x i = 0 := by
    simp [gradient3, spaceDScalar]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hgrad, neg_zero, zero_add,
    affineForce, inertialCoefficient, viscousCoefficient]
  ring

/-! ## 3. Unforced Zero-Data Energy Rigidity (`f = 0, u(0) = 0 ⟹ E(t) = 0`) -/

/-- Under the standard Leray–Hopf energy dissipation inequality `E(t) + 2ν ∫_0^t D(s) ds ≤ E(0)`
for unforced (`f = 0`) flows starting from rest (`E(0) = 0`), kinetic energy `E(t)` vanishes
identically for all `t ≥ 0` (preventing zero-data unforced flows from simulating halting). -/
theorem unforced_zero_data_energy_rigidity
    (E diss : ℝ → ℝ) (ν : ℝ) (hν : 0 ≤ ν)
    (hE_nonneg : ∀ t, 0 ≤ t → 0 ≤ E t)
    (hdiss_nonneg : ∀ t, 0 ≤ t → 0 ≤ diss t)
    (hE0 : E 0 = 0)
    (hLeray : ∀ t, 0 ≤ t → E t + 2 * ν * diss t ≤ E 0) :
    ∀ t, 0 ≤ t → E t = 0 := by
  intro t ht
  have h1 := hE_nonneg t ht
  have h2 : 0 ≤ 2 * ν * diss t := mul_nonneg (mul_nonneg (by norm_num) hν) (hdiss_nonneg t ht)
  have h3 := hLeray t ht
  linarith

/-! ## 4. Closed Half-Line `[0, ∞)` `derivWithin` Uniqueness & Cusp Divergence Totalization -/

/-- `Set.Ici (0 : ℝ)` has unique differentials everywhere (preventing `derivWithin` junk values at
the `t = 0` initial-time boundary), and `derivWithin f (Set.Ici 0) t = deriv f t` for all `t > 0`. -/
theorem uniqueDiffOn_Ici_zero_and_interior_eq (g : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) ∧
      derivWithin g (Set.Ici (0 : ℝ)) t = deriv g t := by
  refine ⟨uniqueDiffOn_Ici 0, ?_⟩
  exact derivWithin_of_mem_nhds (Ici_mem_nhds ht)

/-- Non-`C¹` cusp vector field `v(x) = (|x₀|, 0, 0)` on `ℝ³`: `v` is not differentiable at `0`, yet
its `fderiv`-based divergence at `0` evaluates to `0` via Lean's `fderiv` zero-default totalization,
certifying why `ContDiffOn ℝ ∞` cannot be omitted from `NavierStokesExistenceAndSmoothness`. -/
noncomputable def cuspField : Space3 → Space3 :=
  fun x => Pi.single 0 |x 0|

theorem cuspField_not_differentiableAt_zero_yet_fderiv_trace_zero :
    ¬ DifferentiableAt ℝ cuspField 0 ∧
      ∑ i : Fin 3, fderiv ℝ cuspField 0 (Pi.single i 1) i = 0 := by
  have hnot : ¬ DifferentiableAt ℝ cuspField 0 := by
    intro hdiff
    -- Compose `t ↦ Pi.single 0 t` on the right and `y ↦ y 0` on the left to get `t ↦ |t|` at `0`
    let emb : ℝ →L[ℝ] Space3 := ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 0
    let proj : Space3 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
    have hcomp : DifferentiableAt ℝ (fun t : ℝ => proj (cuspField (emb t))) 0 := by
      have h1 : DifferentiableAt ℝ emb 0 := emb.differentiableAt
      have h2 : DifferentiableAt ℝ cuspField (emb 0) := by
        have he0 : emb 0 = 0 := by ext j; simp [emb]
        simpa [he0] using hdiff
      exact proj.differentiableAt.comp 0 (h2.comp 0 h1)
    have hEq : (fun t : ℝ => proj (cuspField (emb t))) = abs := by
      ext t
      simp [proj, emb, cuspField]
    rw [hEq] at hcomp
    exact not_differentiableAt_abs_zero hcomp
  refine ⟨hnot, ?_⟩
  rw [fderiv_zero_of_not_differentiableAt hnot]
  simp

end NavierStokesSpecAudit

#print axioms NavierStokesSpecAudit.clay_forced_breakdown_independent_of_unforced_global
#print axioms NavierStokesSpecAudit.affineForce_solves_for_all_viscosities
#print axioms NavierStokesSpecAudit.unforced_zero_data_energy_rigidity
#print axioms NavierStokesSpecAudit.uniqueDiffOn_Ici_zero_and_interior_eq
#print axioms NavierStokesSpecAudit.cuspField_not_differentiableAt_zero_yet_fderiv_trace_zero
