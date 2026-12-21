# In-Repository `Lean v4.33.1` Rational Scalar Reductions (`76` Public `theorem`s)

These six modules compile directly inside `tristanbuckmaster/navier-stokes` at commit `ad53419de079` (`leanprover/lean4:v4.33.1`, after `lake exe cache get && lake build Solution`).

## Placement Inside `tristanbuckmaster/navier-stokes`

| File | Target Path in `tristanbuckmaster/navier-stokes` | Public `theorem`s |
| :--- | :--- | :---: |
| `InLeanDyadicBridge.lean` | `Breakdown/CertCell/InLeanDyadicBridge.lean` | `6` |
| `InLeanDyadicBridgeV2.lean` | `Breakdown/CertCell/InLeanDyadicBridgeV2.lean` | `14` |
| `InLeanDyadicBridgeV3.lean` | `Breakdown/CertCell/InLeanDyadicBridgeV3.lean` | `14` |
| `InLeanDyadicBridgeV4.lean` | `Breakdown/CertCell/InLeanDyadicBridgeV4.lean` | `14` |
| `InLeanDyadicBridgeV5.lean` | `Breakdown/CertCell/InLeanDyadicBridgeV5.lean` | `14` |
| `InLeanDyadicBridgeV6.lean` | `Breakdown/CertTorus/InLeanDyadicBridgeV6.lean` | `14` |
| **Total** | | **`76`** |

## Exact Formal Scope (What Is Reduced vs. What Remains Assumed)

- **What these modules prove:** Algebraic root-clearing and `Real.pi_gt_three` ($\pi > 3$) sufficient conditions eliminating explicit `Real.pi` and `Real.sqrt` scalar factors across **four fields** of `Breakdown.CellSystemCondition` (`coerciveL2_ge`, `coercivePin_ge`, `frozen_form` via `FrozenFormBounded.sum_le`, and `adjoint_quadratic` via `AdjointQuadraticBounded.coeff_le`), together with helper reductions in `V1`--`V5` for `supBoundFactor (39/50) <= 31/100` (`CertificateClauses.small_first`), `CertificateClauses.adjoint_inclusion`, `sqrt(7/2) <= stretchConst <= 19/10`, and exact dyadic `X.rowWeightMax = 6553625/16384`, composed with `Breakdown.CertTorus.CertificateCorollary.spaceAndTorusBreakdown_of_cell_system_condition` (`unconditional_zero_irrational_dyadic_bridge_to_spaceAndTorusBreakdown` in `InLeanDyadicBridgeV6.lean`).
- **What remains assumed (Gate 2 remains open):**
  1. All **eleven remaining composite fields** of `CellSystemCondition D X R T Y N B` (`CellHypothesis`, `ShapeValuesFacts`, `CellLayerEntryConditions`, `EnclosureAdmissibleClauses`, `CertificateClauses`, `InstantiationBounded`, `IsOffsetExpansionEntry`, `ShiftNumbersBounded`, `AdjointEntryLinks`, `PotentialEntriesBounded`, and `AdjointDefectBounded`) remain explicit hypotheses of `unconditional_zero_irrational_dyadic_bridge_to_spaceAndTorusBreakdown`, as do the pointwise/integral premises (`hStrain`, `hGradCubic`, `hSizeBound`) of the four rationalized fields and the existence of an inhabited witness `(D, X, R, T, Y, N, B)` (Gate 1).
  2. The nine standalone pure-`Init` `Lean v4.36.0` packages in `../pure_init_6kernel/` (`134` theorems) verify self-contained prototype definitions of 128-bit dyadic intervals, 2D Hermite-to-Bernstein-$3\times 3$ polynomial identities, and depth-32 ($2^{32}$-leaf) binary certificate trees; no formal parser or type-level soundness theorem yet connects acceptance by those standalone `Lean v4.36.0` prototypes to the `Lean v4.33.1` `Breakdown.CertCell` structures of `tristanbuckmaster/navier-stokes`.
