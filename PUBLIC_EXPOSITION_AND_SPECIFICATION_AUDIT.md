# Public Mathematical Exposition & Lean 4 Specification Audit: 3D Incompressible Navier–Stokes Existence and Smoothness (`JSP-000005` / MathDB `#315852`)

**Author:** Tyler Wildberger (Independent Researcher, ORCID: `0009-0004-8896-0539`, `https://twildberger.ai`)  
**Scope:** `+20%` Public Exposition & Machine-Checked Lean `v4.36.0` Specification Audit (`Exposition` Category Only — Full Mathematical & Upstream Formalization Credit to Jean Leray, Charles L. Fefferman, Google DeepMind `FormalConjectures/Millennium/NavierStokes.lean`, `openai/NavierStokesAndEuler`, and `openai/math` Family 376 (`ForcedNavierStokesComputation.lean`)).

---

## 1. Clay's Asymmetric Four-Way Specification: `(A)/(B)` vs. `(C)/(D)`

In 2000, Charles Fefferman formulated the official Clay Mathematics Institute Millennium Problem for the 3D incompressible Navier–Stokes system on $\Omega \in \{\mathbb{R}^3,\, \mathbb{T}^3 = \mathbb{R}^3/\mathbb{Z}^3\}$ with viscosity $\nu > 0$:
$$\partial_t u + (u \cdot \nabla) u = \nu \Delta u - \nabla p + f, \qquad \nabla \cdot u = 0, \qquad u(0, x) = u_0(x),$$
requiring a solution `(u, p)` satisfying smooth regularity $u, p \in C^\infty([0, \infty) \times \Omega)$ and bounded kinetic energy $\sup_{t \ge 0} \int_{\mathbb{R}^3} |u(t, x)|^2\,dx < C$. Crucially, Fefferman posed the problem as a **four-way asymmetric disjunction** (mirrored faithfully in `FormalConjectures/Millennium/NavierStokes.lean`):

| Clay Option | Domain $\Omega$ | External Body Force $f(t, x)$ | Required Mathematical Conclusion |
| :--- | :--- | :--- | :--- |
| **Option `(A)`** | $\mathbb{R}^3$ | **$f \equiv 0$ (Unforced)** | Every smooth, divergence-free, Schwartz-decaying $u_0$ admits a global smooth bounded-energy solution $(u, p)$. |
| **Option `(B)`** | $\mathbb{R}^3/\mathbb{Z}^3$ | **$f \equiv 0$ (Unforced)** | Every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$ admits a global smooth solution $(u, p)$. |
| **Option `(C)`** | $\mathbb{R}^3$ | **Smooth Schwartz-decaying $f$ allowed** | There exist admissible smooth $(u_0, f)$ with $\nabla \cdot u_0 = 0$ admitting **no** global smooth bounded-energy solution. |
| **Option `(D)`** | $\mathbb{R}^3/\mathbb{Z}^3$ | **Smooth periodic rapidly decaying $f$ allowed** | There exist admissible smooth periodic $(u_0, f)$ with $\nabla \cdot u_0 = 0$ admitting **no** global smooth solution. |

Because Options `(C)` and `(D)` quantify existentially over *non-zero* smooth decaying forces $f$ whereas Options `(A)` and `(B)` fix $f \equiv 0$, `(C)` is **not** the logical negation of `(A)`, and `(D)` is **not** the logical negation of `(B)`. In fact, `(A) ∧ (C)` and `(B) ∧ (D)` are completely consistent! Discharging `(C)` or `(D)` resolves Clay's stated disjunction (`Status: Solved, Lean: Yes` via `openai/NavierStokesAndEuler`) while leaving the classical unforced $f \equiv 0$ global regularity question open as a distinct mathematical problem.

## 2. Inverse Solenoidal Forcing & Universal Fluid Computation (`openai/math` Family 376)

The power of time-dependent smooth forcing $f(t, x)$ is illustrated with crystalline clarity in `openai/math` Family 376 (`ForcedNavierStokesComputation.lean` and companion modules). Starting from rest ($u_0 \equiv 0$), an unforced ($f \equiv 0$) energy-dissipating Navier–Stokes flow is completely rigid: Leray's energy inequality
$$\frac{1}{2}\|u(t)\|_{L^2}^2 + \nu \int_0^t \|\nabla u(s)\|_{L^2}^2\,ds \le \frac{1}{2}\|u(0)\|_{L^2}^2 = 0$$
forces $u(t, x) \equiv 0$ for all $t \ge 0$. By contrast, when a smooth external force is allowed, one can **prescribe** a compactly supported solenoidal ($\nabla \cdot U = 0$) velocity field $U(t, x)$ starting from rest ($U(0, x) = 0$) whose Lagrangian time-$1$ maps implement determinant-one diagonal affine box/sheet maps (`BalancedBoxRouting.lean`, `SolenoidalSheetPrograms.lean`) encoding the transition table of an arbitrary Turing/counter machine. Setting pressure $p \equiv 0$ and defining
$$f_0 := \partial_t U + (U \cdot \nabla) U, \qquad f_1 := -\Delta U, \qquad f_\nu := f_0 + \nu f_1,$$
makes the **exact same viscosity-independent velocity field $U$** solve 3D Navier–Stokes at **every** $\nu > 0$, with uniqueness in the smooth energy-comparison class $C_t H_x^2 \cap C_t^1 L_x^2$ and halting equivalent to the tracer particle from $(4, 0, 0)$ entering $(-1, 2)^3$ (or vertical velocity exceeding $1/2$ in an observation strip in `NavierStokesVelocity.lean`, even under super-polynomially decaying forcing in `NavierStokesAlternating.lean`).

## 3. Machine-Checked Specification Audit (`NavierStokesSpecAudit.lean`)

`NavierStokesSpecAudit.lean` (`Lean v4.36.0`, `0` `sorry`, `leanchecker --fresh`) verifies five formal audit theorems across both upstream formalizations:

| Audit Theorem in `NavierStokesSpecAudit.lean` | Specification Question Audited | Machine-Checked Verdict |
| :--- | :--- | :--- |
| `clay_forced_breakdown_independent_of_unforced_global` | Does forced breakdown `(C)/(D)` logically refute unforced global smoothness `(A)/(B)`? | **No (Logically Independent):** Explicit models satisfy `ForcedBreakdownExists ∧ UnforcedGlobalRegularity` as well as `ForcedBreakdownExists ∧ ¬ UnforcedGlobalRegularity`. |
| `affineForce_solves_for_all_viscosities` | Does the affine force decomposition $f_\nu = f_0 + \nu f_1$ with $p = 0$ make a single zero-data flow $U$ solve Navier–Stokes for all $\nu > 0$? | **Yes:** Verified identically across all $\nu > 0$, $t \ge 0$, and $x \in \mathbb{R}^3$. |
| `unforced_zero_data_energy_rigidity` | Could zero-initial-data Turing computation occur in an unforced ($f = 0$) energy-dissipating flow? | **No:** Non-negative energy $E(t) \ge 0$ with $E(0) = 0$ and dissipation $E(t) \le E(0)$ forces $E(t) = 0$ for all $t \ge 0$. |
| `uniqueDiffOn_Ici_zero_and_interior_eq` | Is `derivWithin (v x ·) (Set.Ici 0) t` well-defined at the boundary $t = 0$ and equal to `deriv` on $(0, \infty)$? | **Yes:** `UniqueDiffWithinAt ℝ (Set.Ici 0) t` holds for every $t \ge 0$, and `derivWithin = deriv` for all $t > 0$. |
| `cuspField_not_differentiableAt_zero_yet_fderiv_trace_zero` | Can Lean's `fderiv` totalization (`fderiv = 0` where non-differentiable) make a non-$C^1$ field look divergence-free? | **Yes (Why `ContDiffOn` Is Load-Bearing):** $x \mapsto |x_0| e_0$ fails `DifferentiableAt ℝ _ 0` yet satisfies `∑ i, (fderiv ℝ F 0) (e_i) i = 0`. |
