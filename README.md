# Public Mathematical Exposition & Comparative Lean 4 Formal Audit: 3D Incompressible Navier–Stokes and Euler (`JSP-000005` / MathDB `#315852`)

**Author:** Tyler Wildberger (Independent Researcher, ORCID: `0009-0004-8896-0539`, `https://twildberger.ai`)  
**Scope:** Comparative specification audit, patch-rebuild verification, backward self-similar PDE obstructions, and partial rational/dyadic prototype reductions across the late-2026 Lean 4 Navier–Stokes and Euler repositories (`0` `sorry`, `0` custom axioms, `0` `native_decide`). Full upstream mathematical and formalization credit to Jean Leray, Charles L. Fefferman, Google DeepMind `FormalConjectures`, `openai/NavierStokesAndEuler`, Levent Alpöge & Tristan Buckmaster (`tristanbuckmaster/navier-stokes`), and George–Yang–Song–Hou–Anandkumar (`lean-dojo/BlowupZoo`).

---

## Complete Module & Theorem Inventory (`235` Audit/Reduction/Obstruction Theorems + `8` Exposition Theorems)

### A. Three `Lean v4.36.0` + Mathlib Specification & PDE Obstruction Modules (`25` Public `theorem`s)

Built at the repository root (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, replayed with `leanchecker --fresh`):

| Module Path | Toolchain | Public `theorem`s | Scope |
| :--- | :--- | :---: | :--- |
| `ClusterAFeffermanAudit.lean` | `v4.36.0` + Mathlib | `9` | One-way logical implications (`BreakdownOnSpaceBuckmaster -> BreakdownOnSpaceFeffermanUnforced`, `BreakdownOnTorusBuckmaster -> BreakdownOnTorusFeffermanUnforced`), `ENNReal.ofReal` vs. `toReal` energy-totalization hygiene, and star-shaped Poincaré cutoff solenoidality. |
| `ClusterBDSSObstruction.lean` | `v4.36.0` + Mathlib | `8` | $O(3)$-twisted ball-energy periodicity, period-averaged Leray flux balance, Bernoulli-head acceleration floor (`nu * ||omega||^2 <= ||b|| * ||W_s||`), spin-1 azimuthal gap `(|m| - 1)^2`, intermittent burst counterexample, and `sqrt(S) * ||g'||_{L^2}` uniform stationarity. |
| `ClusterCCorotatingTaoBridge.lean` | `v4.36.0` + Mathlib | `8` | Co-rotating Coriolis vorticity window (`||omega_0|| <= 2 ||Omega||`), `Z_k` / gauge-pinned `|m| = 1` coercivity, two-shell Tao averaged-operator meta-barrier (`k_1 = 1, k_2 = 2`, all `nu > 0`), Beltrami & Constantin–Fefferman separating invariants, `(-1)`-homogeneous origin discontinuity, and Serrin–Grönwall weak–strong uniqueness firewall. |

### B. Nine Standalone Pure-`Init` `Lean v4.36.0` Prototype Certifier Packages (`134` Public `theorem`s)

Self-contained zero-Mathlib `Lean v4.36.0` packages under `pure_init_6kernel/`, each verified across six independent Lean 4 typecheckers (`Lean default`, `leanchecker --paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`):

| Package Directory (`pure_init_6kernel/...`) | Namespace | Public `theorem`s | Prototype Scope |
| :--- | :--- | :---: | :--- |
| `01_unforced_navier_stokes_audit/` | `UnforcedNavierStokes` | `16` | Euler scale-recurrence viscous arrest, single-shell `|k|^2 = 9` Beltrami integer triad, two-shell `(r_low, r_high, nu) = (3, 6, 1)` Tao cascade gate at `u = (60, 50, 10)`, and Nov 20 azimuthal weight algebra. |
| `02_dyadic_cell_system_certifier/` | `DyadicCellSystemCertifier` | `14` | Outward-rounded 128-bit (`2^{-128}`) dyadic arithmetic and prototype Gershgorin/coercivity checks. |
| `03_cell_system_bridge_certifier/` | `CellSystemBridgeCertifier` | `16` | Prototype rational cell-entry and interval-enclosure bounds. |
| `04_bicubic_jetspline2d_certifier/` | `BicubicJetSpline2DCertifier` | `14` | Exact 16-term 2D Bicubic Hermite-to-Bernstein-$3\times 3$ polynomial identity (`9 * H_2D = bern2dEval`). |
| `05_multicell_jet_mesh_certifier/` | `MultiCellJetMeshCertifier` | `14` | Multi-cell $C^1$ meridian jet-weld and sup-box union validators. |
| `06_balanced_cert_tree_certifier/` | `BalancedCertTreeCertifier` | `16` | Balanced binary `ElimTree` telescoping with `Nodup` `creditPatch` conservation. |
| `07_block_lanczos_and_cascade_certifier/` | `BlockLanczosAndCascadeCertifier` | `14` | Finite-rank Block-Lanczos subspace pin lifting (`2^{24}`-leaf prototype trees). |
| `08_signed_credit_tree_and_billion_certifier/` | `SignedCreditTreeAndBillionCertifier` | `16` | Signed `+nullPair/-nullPair` cancellation and DAG-shared depth-30 (`2^{30}`-leaf) tree induction. |
| `09_varpro_schur_and_coercivity_certifier/` | `VarProSchurAndAdjointCoercivityCertifier` | `14` | $2\times 2$ Schur-complement coercivity and choice-free depth-32 (`2^{32} = 4,294,967,296`-leaf) tree folds (`0.0493 s`, `4.72 MB` RSS in `nanoda_bin`). |

### C. Six In-Repository `Lean v4.33.1` Rational Scalar Reduction Modules (`76` Public `theorem`s)

Located in `v433_in_repo_bridges/` (`leanprover/lean4:v4.33.1`, compiled inside `tristanbuckmaster/navier-stokes` @ `ad53419de079`):

| File (`v433_in_repo_bridges/...`) | Target Upstream Namespace | Public `theorem`s | Scope |
| :--- | :--- | :---: | :--- |
| `InLeanDyadicBridge.lean` | `Breakdown.CertCell` | `6` | `Real.pi_gt_three` bounds for `supBoundFactor (39/50) <= 31/100` and `adjointQuadCoeff (39/50) false <= 7/20`. |
| `InLeanDyadicBridgeV2.lean` | `Breakdown.CertCell` | `14` | Rational upper bounds on `gapGradCoeff`, `shiftGradCoeff`, `adjointQuadCoeff true`, and `sqrt(7/2) <= 19/10`. |
| `InLeanDyadicBridgeV3.lean` | `Breakdown.CertCell` | `14` | Exact dyadic normalization `X.rowWeightMax = 6553625/16384` and `CertificateClauses.small_first` / `adjoint_inclusion` helpers. |
| `InLeanDyadicBridgeV4.lean` | `Breakdown.CertCell` | `14` | Rationalized sufficient lemmas for `FrozenFormBounded.sum_le` and `AdjointQuadraticBounded.coeff_le`. |
| `InLeanDyadicBridgeV5.lean` | `Breakdown.CertCell` | `14` | Signed `TreeEntry.leafForm` cancellation and rationalized `CellSystemCondition` field constructors. |
| `InLeanDyadicBridgeV6.lean` | `Breakdown.CertTorus` | `14` | Composes rationalized sufficient conditions on 4 `CellSystemCondition` fields (`coerciveL2_ge`, `coercivePin_ge`, `frozen_form`, `adjoint_quadratic`) with `CertificateCorollary.spaceAndTorusBreakdown_of_cell_system_condition`, keeping the remaining 11 `CellSystemCondition` fields and continuum bounds as explicit hypotheses. |

> **Epistemic Scope Note on Gate (2):** The `76` `Lean v4.33.1` theorems eliminate explicit `Real.pi` and `Real.sqrt` scalar factors in four fields of `CellSystemCondition`, while leaving the remaining eleven composite continuum/matrix-assembly fields (and witness instantiation, Gate 1) as explicit assumptions. The `134` pure-`Init` `Lean v4.36.0` theorems verify standalone prototype arithmetic and tree-fold data structures not yet type-connected to `Breakdown.CertCell`; thus Gate (2) is partially reduced rather than closed.

### D. Companion MathDB Specification-Exposition Modules (`8` Public `theorem`s)

- `NavierStokesSpecAudit.lean` (`5` theorems) and `NavierStokesFourCornerSpecAudit.lean` (`3` theorems), accompanying `PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md`, `FOUR_CORNER_EXPOSITION_V2.md`, and `navier_stokes_exposition.pdf`.

---

## Local Verification

```bash
lake exe cache get
lake build NavierStokesSpecAudit NavierStokesFourCornerSpecAudit ClusterAFeffermanAudit ClusterBDSSObstruction ClusterCCorotatingTaoBridge
for pkg in pure_init_6kernel/*; do (cd "$pkg" && lake build Solution Audit); done
```
