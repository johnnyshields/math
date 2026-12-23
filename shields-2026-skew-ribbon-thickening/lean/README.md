# Lean 4 formalization — Which ribbon Schur equivalences survive uniform thickening?

Formalizes `shields-2026-skew-ribbon-thickening.tex` in `SkewRibbonThickening`, with Mathlib v4.34.1. The headline axiom guards are in `SkewRibbonThickening.AxiomCheck`.

Adding the same width to every ribbon row preserves its entire Schur class below the shorter original end-row length. At that length and beyond, only the original diagram and its half-turn survive. The formalization compares arbitrary skew diagrams and counts the class modulo translation.

The proofs in the paper are noncomputational and do not depend on the code here.

## Build

```sh
lake exe cache get
lake build
```

## Result coverage

| Where | Result | Paper | Lean |
|---|---|---|---|
| §1 Thm 1.1 | Endpoint threshold, exact counts, and strict decrease | `thm:threshold` | ✅ Full: `endpoint_threshold`, `strict_drop_iff`; `cellSchur_eq_iff_exists_survivingWord` identifies the ambient class with its normalized representatives. |
| §1 Cor 1.2 | Exact interval of survival for a nonrotation mate | `cor:drop` | ✅ Full: `wordSchur_eq_iff_below_endpoint`. |
| §2 Prop 2.3 | The disjoint marked fiber with two strictly smaller noncell factors | `prop:marked-fiber` | ✅ Full: `canonical_marked_fiber` and `aligned_orientations_disjoint`; `end_mark_compose_area` gives the occupied area. |
| §3 Thm 3.1 | Literal fixed-orientation outer inverse | `thm:aligned-inverse` | ✅ Full: `fixed_inner_inverse`; all four boundary cases from the physical alphabet. |
| §3 Prop 3.2 | Signed factorization of the actual parent determinant | `prop:complement` | ✅ Full: `BoundaryBoard.cellSchur_parent_complement`; `CutSupport.outer_eq_boundaryBoard` puts the terminal row first. |

## Structural coverage

| Where | Result | Paper | Lean |
|---|---|---|---|
| §1 Rem 1.3 | Relation to the thickened-ribbon and general necessity problems | `rem:scope` | — Context, not a formalization claim. |
| §2 Lem 2.1 | Admit arbitrary skew mates and recover their ribbon profiles | `lem:admission` | ✅ Full: `existsUnique_word_mate`, `existsUnique_ribbon_mate`. |
| §2 Eq 2.1 | Iterated elementary skewing at every earlier width | `eq:erosion` | ✅ Full: `elementarySkew_iterate_thickening`. |
| §2 Eq 2.2 | The complete cut list of the ribbon product | `eq:cuts` | ✅ Full: `partsCuts_compose_eq`, `BoundaryBoard.parentCuts`, `rowWord_parentProfile`. |
| §2 Eq 2.3 | The canonical split and the two suffix orientations | `eq:aligned-list` | ✅ Full: `exists_alignedWords`, `eq_aligned_list`, `aligned_orientations_disjoint`. |
| §2 Lem 2.2 | Legal horizontal end marks and empty hatted marks | `lem:end-marks` | ✅ Full: `end_mark_legal`, `endMark_hat_empty`; the geometric lift is below. |
| §2 Eq 2.4 | The literal marked composition as a translated thickening | `eq:lift` | ✅ Full: `endMark_compose_word`, `endMark_rotate_compose_word`. |
| §3 Eqs 3.1–3.3 | Physical Jacobi–Trudi flags and repeated, grid, and crossing blocks | `eq:jt`, `eq:parent-lists`, `eq:blocks` | ✅ Full: `BoundaryBoard.parentProfile`, `physicalBoard_apply`, `groupedBoard_eq_blocks`, `det_physicalBoard`. |
| §3 Eq 3.4 | The outside inverse corner of a connected component | `eq:corner` | ✅ Full: `BoundaryResponse.component_corner_ne_zero` via the signed corner minor. |
| §3 Eqs 3.5–3.6 | The four coefficient streams and the actual outer matrix | `eq:streams`, `eq:outer-matrix` | ✅ Full: `BoundaryBoard.stream`, `outerBoard`, `CutSupport.Streams.ofBoundary`. |
| §3 Lem 3.3 | Cut recovery with fixed or independent diagonal and the first terminal exception | `lem:cut-support` | ✅ Full: `CutSupport.cut_eq_of_boundary_outer_eq_bounded`, `cut_eq_of_unequal_boundary_outer_eq_bounded`. |
| §4 Eqs 4.1–4.2 | Two-stream leading responses and inverse forcing recursion | `eq:two-leading`, `eq:V-recursion` | ✅ Full: `BoundaryResponse.two_stream_polynomial_independence`, `P_leading_response`, `BoundaryBoard.inverseCoeff_succ`. |
| §4 Eq 4.3 and Lem 4.1 | Actual end separation and four leading responses | `eq:span-gap`, `lem:four-leading` | ✅ Full: `BoundaryResponse.InitialHead.facing_gap`, `four_stream_leading_response`, `separated_parent_cut_inverse`. |
| §4 Eqs 4.4–4.5 | Double corner, exact diagonal expression, and its nonvanishing | `eq:high-term`, `eq:Z-zero` | ✅ Full: `BoundaryResponse.Z_high_response`, `Z_zero`, `equal_Z_zero_ne`, `split_base_of_agree`. |
| §5 Lem 5.1 and Eq 5.1 | Cap inversion and the two base-cap identities | `lem:cap`, `eq:base` | ✅ Full: `Flags.ratio_injective`, `BoundaryResponse.InitialHead.left_cap`, `right_cap`. |
| §5 Eqs 5.2–5.3 | Translated difference and native affine derivatives | `eq:W`, `eq:translate` | ✅ Full: `BoundaryResponse.jetRows_bump`, `connected_prescription`, `distinct_prescription`. |
| §5 Lems 5.2–5.3 | Connected and distinct equal-span rank | `lem:connected-rank`, `lem:distinct-rank` | ✅ Full: `BoundaryResponse.connected_rank`, `distinct_rank`. |
| §6 Eqs 6.1–6.3 | First asymmetric cut, first delayed difference, and its normalized quadratic | `eq:first-asymmetry`, `eq:W-one`, `eq:quadratic` | ✅ Full: `BoundaryResponse.FacingHeads.first_asymmetry`, `W_one`, `W_one_ne_zero`; `native_reflected_quadratic`. |
| §6 Eqs 6.4–6.6 | Matched diagonal, high rank, and delayed physical jets | `eq:matched-zero`, `eq:high-minor`, `eq:matched-jet` | ✅ Full: `BoundaryResponse.FacingHeads.Z_zero_formula`, `native_high_minor`, `delayed_W`, `Z_high_jet`, `matched_prescription`. |

## Differences from the paper

| Where | Paper | Lean declaration | Description |
|---|---|---|---|
| §2 Eq 2.1 | `eq:erosion` | `elementarySkew_thickening_succ` | The split-alphabet highest coefficient proves the Hall-adjoint erosion directly in the complete generators. |
| §3 Thm 3.1 | `thm:aligned-inverse` | `BoundaryResponse.cut_eq_of_prescribed_alphabet` | Finite native prescription into a polynomial fraction field suffices to select cuts; the whole equality is transported under a specialization that need not be injective. |

## Dependencies

Requires the shared Lean library in `../../_lean_shared`. The `SkewGluing`, `SkewRibbonCoarsenings`, `SkewClassInflation`, `SkewJacobiNegative`, `SkewCofactorIndependence`, and `SkewCoframeRigidity` source modules used here are included in this tree.

| Component | Use | Description |
|---|---|---|
| `Shields.Algebra.BigOperators.Finset` | `LGVInvolution` | Finite-sum cancellation for the determinant involution. |
| `Shields.Combinatorics.Young.ElementarySymmetric` | `SkewGluing.DualEvaluation` | Elementary functions in the symmetric function alphabet. |
| `Shields.Combinatorics.Young.JacobiTrudi` | `SkewCells`, `ElementarySymmetric`, `LGVPaths` | Complete-function determinant expressions. |
| `Shields.Combinatorics.Young.LGVInvolution` | `LGVTableau`, `LGVMixed`, `LGVOddResidue` | Sign reversal on intersecting paths. |
| `Shields.Combinatorics.Young.LGVMixed` | `LGVOddTableau` | Mixed-alphabet path identities. |
| `Shields.Combinatorics.Young.LGVOddPaths` | `LGVOddResidue` | Odd-letter path weights. |
| `Shields.Combinatorics.Young.LGVOddResidue` | `LGVMixed` | Odd-letter cancellation. |
| `Shields.Combinatorics.Young.LGVOddTableau` | `SkewGluing.DualEvaluation` | Mixed-alphabet Jacobi–Trudi and dual evaluation. |
| `Shields.Combinatorics.Young.LGVPaths` | `LGVInvolution`, `LGVOddPaths` | Lattice paths for skew tableaux. |
| `Shields.Combinatorics.Young.LGVSelection` | `LGVInvolution` | Selection of the crossing used in the involution. |
| `Shields.Combinatorics.Young.LGVTableau` | `SkewGluing.SchurBridge`, `SkewRibbonCoarsenings.RibbonSchur`, `LGVOddTableau` | The tableau interpretation of Jacobi–Trudi. |
| `Shields.Combinatorics.Young.SchurPolynomial` | `SkewSchurPolynomial.Basic` | Schur polynomial definitions. |
| `Shields.Combinatorics.Young.SkewCells` | `LGVTableau`, `LGVOddTableau` | Finite skew cell shapes. |
| `Shields.Combinatorics.Young.SkewSchurPolynomial` | `SkewGluing.Transpose`, `JacobiTrudi` | Skew Schur polynomials. |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Basic` | `SkewSchurPolynomial`, `SkewSchurPolynomial.Super` | Basic skew Schur operations. |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Index` | `SkewSchurPolynomial` | Indexed skew tableaux. |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Super` | `SkewSchurPolynomial`, `SkewSchurPolynomial.Index` | Mixed alphabet evaluation. |
| `Shields.LinearAlgebra.Matrix.CauchyBinet` | `SkewJacobiNegative.Overlaps.ShiftedDeterminant`, `TotallyNonneg.Basic` | Cauchy–Binet for finite minors. |
| `Shields.LinearAlgebra.Matrix.DesnanotJacobi` | `SkewGluing.Irreducibility`, `SkewCoframeRigidity.RowCap.Exchange`, `SkewJacobiNegative.CornerMinors`, `SkewCofactorIndependence.CornerMinors` | Desnanot–Jacobi for cofactors and cap exchanges. |
| `Shields.LinearAlgebra.Matrix.TotallyNonneg.Basic` | `LGVInvolution` | Finite minors of ordered submatrices. |
| `Vendor.AlgebraicCombinatorics.DeterminantsBasic` | `SkewJacobiNegative` and `SkewCofactorIndependence` matrix modules | Determinant identities from Fabian Gloeckle's [Algebraic Combinatorics](https://github.com/facebookresearch/algebraic-combinatorics) formalization. |
| `Vendor.AlgebraicCombinatorics.Permutations.Basics` | `SymmetricFunctions.Definitions` | Permutation algebra in Gloeckle's formalization. |
| `Vendor.AlgebraicCombinatorics.SymmetricFunctions.Definitions` | `SkewGluing.DualEvaluation` | Complete and elementary functions and Newton–Girard in Gloeckle's formalization. |

## License

Code is made available under the MIT license (see `LICENSE.txt`). This directory
is also subject to the patent and trademark terms in `LICENSE.txt` at the root
of the repository.

## References

1. L. J. Billera, H. Thomas, and S. van Willigenburg, *Decomposable compositions, symmetric quasisymmetric functions and equality of ribbon Schur functions*, Advances in Mathematics **204** (2006), 204–240.
2. N. Olson-Harris, *Some applications of combinatorial Hopf algebras to integro-differential equations and symmetric function identities*, Ph.D. thesis, University of Waterloo, 2024.

Refer to the paper for references.
