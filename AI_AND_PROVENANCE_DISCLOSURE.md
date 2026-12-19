# Hexagon / Public Repository AI & Provenance Disclosure — `JSP-000005` Navier–Stokes Exposition

- **Title:** Forced vs. Unforced 3D Incompressible Navier–Stokes in Lean 4: Public Mathematical Exposition and Machine-Checked Specification Audit of Clay's Four-Way Disjunction and Forced Fluid Computation
- **Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`, `https://twildberger.ai`)
- **Subject Classification:** Analysis of PDEs / Fluid Dynamics / Logic in Computer Science (`math.AP`, `physics.flu-dyn`, `cs.LO`)
- **Upstream Mathematical & Formalization Attribution:**
  - **Mathematical & Specification Foundations:** Jean Leray (1934), Charles L. Fefferman (Clay Millennium Problem Description, 2000/2006), Terence Tao (2016), and Cardona–Miranda–Peralta-Salas–Presas (2021).
  - **Upstream Lean 4 Formalizations:** Google DeepMind `FormalConjectures/Millennium/NavierStokes.lean`, `openai/NavierStokesAndEuler`, and `openai/math` Family 376 (`ForcedNavierStokesComputation.lean`).
- **Original Contribution of This Package (`Exposition` Category Only):**
  - Self-contained pedagogical walkthrough explaining the structural forcing asymmetry between Clay Options `(A)/(B)` ($f \equiv 0$) and Options `(C)/(D)` (smooth Schwartz-decaying $f$ allowed) and how inverse affine forcing $f_\nu = f_0 + \nu f_1$ simulates arbitrary Turing machines across all $\nu > 0$, paired with a new `sorry`-free Lean `v4.36.0` verification module (`NavierStokesSpecAudit.lean`, verified by external `leanchecker`) proving logical independence of `(C)/(D)` from `(A)/(B)`, unforced Leray rest rigidity, boundary `[0, ∞)` `derivWithin` uniqueness, and the non-$C^1$ cusp `fderiv = 0` totalization hazard (`cuspField_not_differentiableAt_zero_yet_fderiv_trace_zero`).
- **Human–AI Division of Labor:**
  - The author audited `FormalConjectures/Millennium/NavierStokes.lean` and `ForcedNavierStokesComputation.lean`, formulated the logical-independence and calculus-totalization audit theorems, verified `NavierStokesSpecAudit.lean` through the Lean `v4.36.0` kernel and external `leanchecker`, and takes full responsibility for the exposition. AI models assisted with Lean 4 tactic drafting and LaTeX typesetting.
