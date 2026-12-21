# Public Mathematical Exposition & Lean 4 Specification Audit: 3D Incompressible Navier–Stokes Existence and Smoothness (`JSP-000005` / MathDB `#315852`)

**Author:** Tyler Wildberger (Independent Researcher, ORCID: `0009-0004-8896-0539`, `https://twildberger.ai`)  
**Scope:** `+20%` Public Exposition & Specification-Audit Companion (`Exposition` Category Only — Full Mathematical & Upstream Formalization Credit to Jean Leray, Charles L. Fefferman, Google DeepMind `FormalConjectures/Millennium/NavierStokes.lean`, `openai/NavierStokesAndEuler`, and `openai/math` Family 376 (`ForcedNavierStokesComputation.lean`)).

---

## Repository Contents

- **`PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md`** & **`navier_stokes_exposition.pdf`** (`main.tex`, `references.bib`): Self-contained mathematical exposition and clause-by-clause formal specification audit for `JSP-000005` (MathDB `#315852`).
- **`NavierStokesSpecAudit.lean`** (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `0` `sorry`, `0` `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, replayed cleanly via external `leanchecker`):
  1. **`clay_forced_breakdown_independent_of_unforced_global`:** Constructs explicit models proving that smoothly forced breakdown (Clay Options C/D) neither implies nor refutes unforced (`f = 0`) global smoothness (Clay Options A/B).
  2. **`affineForce_solves_for_all_viscosities` & `unforced_zero_data_energy_rigidity`:** Verifies uniform residual cancellation for $f_\nu = f_0 + \nu f_1$ ($p = 0$) across all $\nu > 0$, contrasted against Leray kinetic-energy vanishing $E(t) = 0$ for unforced flows starting from rest.
  3. **`uniqueDiffOn_Ici_zero_and_interior_eq` & `cuspField_not_differentiableAt_zero_yet_fderiv_trace_zero`:** Certifies boundary time-derivative uniqueness on `[0, ∞)` and exhibits the non-$C^1$ cusp field $x \mapsto |x_0|e_0$ whose Mathlib `fderiv`-trace vanishes at `0` via `fderiv = 0` totalization, proving why `ContDiffOn` is load-bearing.

## Verification (`< 600 MB` RAM)

```bash
lake exe cache get
lake build NavierStokesSpecAudit
lake env leanchecker --fresh NavierStokesSpecAudit
```

## v2 Addendum — Four-Corner December 2026 Lean 4 Landscape (`FOUR_CORNER_EXPOSITION_V2.md`)

- **`FOUR_CORNER_EXPOSITION_V2.md`** & **`NavierStokesFourCornerSpecAudit.lean`**: Comparative static-cone and 6-kernel verification audit across `openai/NavierStokesAndEuler` (forced Clay `(C)/(D)`), `Euler.Solution` (unforced 3D Euler + super-exponential viscous arrest), `lean-dojo/BlowupZoo` (weak Leray–Hopf non-uniqueness), and `tristanbuckmaster/navier-stokes` (full `2,264`-module clean rebuild closing Gate 3 + `235`-theorem dyadic/specification/obstruction bridge).
