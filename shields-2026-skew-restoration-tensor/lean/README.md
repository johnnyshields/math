# Lean 4 formalization — Common divisors and restoration at a given pitch for skew Schur functions

Formalizes the divisor, restoration, and marked-fiber theorems of
`shields-2026-skew-restoration-tensor.tex` and the lemmas behind them, on `leanprover/lean4:v4.34.1` in
namespace `SkewRestorationTensor`. `AxiomCheck` pins the axiom footprints of the results listed there.

The proofs in the paper are noncomputational and do not depend on the code here.

## Build

```sh
lake exe cache get
lake build
```

## Result coverage

> **Work in progress.** All proofs in the paper are unconditional and noncomputational. A row
> marked **⚠️ Partial** below reflects the state of the Lean formalization, not of the paper.

| Where | Result | Paper | Lean |
|---|---|---|---|
| §1 Thm 1.1 | Common divisor alternative | `thm:divisor` | ✅ Full. `normal_common_divisor_alternative` proves the stated alternative for connected diagrams normalized up to translation. The smaller charts share their divisor-free inner by the least common pitch argument. |
| §1 Thm 1.2 | Restoration | `thm:restoration` | ✅ Full. `restoration_proved` constructs the specified mate's chart by strong induction on area, simultaneously in the pitch. The nonribbon branch assembles the literal inner, its private words (`nonribbon_private_return`) and its head slots (`nonribbon_native_slots`) before applying two-slot recognition. The article's closed-path proofs supply cell admission and free-head nativeness. |
| §1 Cor 1.3 | Prescribed marked fiber | `cor:fiber` | ✅ Full. `cor_fiber_proved` gives the inner `E` or `E*` in every proper pitch-`p` chart of every connected Schur mate when `E` has no divisor pitch, together with the prescribed fiber (`fiber_class_eq_proved`); `fiber_ncard_proved` its cardinality and `fiber_factor_areas` the area bounds on the factors. `fiber_prime_proved`, `fiber_source_minimal_proved` and `fiber_minimal_divisor_proved` are the prime-pitch, source-minimal and minimal-divisor clauses. The two-slot bound they use is `variationBound_proved`. |

## Structural coverage

| Where | Result | Paper | Lean |
|---|---|---|---|
| §2 eq. (2.2) | Sampled outer heights | `eq:height` | ✅ Full for proper charts in `SkewRestorationClock.Words.chart_facts`, also returned by `two_slots_recognition`. |
| §2 eq. (2.3) | Projection variation | `eq:motion` | ✅ Full. `proper_motion_of_positive_direction` on the actual proper square. |
| §2 eq. (2.4) | Terminal gradient | `eq:gradient` | ✅ Full. `proper_weight_top`, `proper_weight_hall_coeff`, and `proper_paired_gradient_readout`. |
| §2 Lem 2.1 | End-window agreement and detection | `lem:windows-test` | ✅ Full. `legal_chart_windows_test` and both actual projection-window equalities, including singleton factors. |
| §2 Lem 2.2 | Divisor-pitch and rank tests | `lem:divisor-test` | ✅ Full. `legal_divisor_test_words` and `legal_divisor_charts_of_actual_block_test`, including singleton outers. |
| §2 eq. (2.5) | Prefix crossing rank | `eq:prefix` | ✅ Full. `proper_projection_prefixSeatDimensions` supplies the two gauged seat counts and the restored origin. |
| §3 Lem 3.1 | Weighted activity | `lem:activity` | ✅ Full. `discrete_weighted_activity_real_coeff`, including empty discrete interiors and area two. |
| §3 Lem 3.2 | Domino selectors | `lem:selectors` | ✅ Full. `discrete_chart_selectors` gives inner, type, and phase agreement and the pitch-saving proper domino probes in both mark types, including empty discrete interiors. |
| §4 Lem 4.1 | Neutral continuation | `lem:continuation` | ✅ Full. `chart_canonical_continuation` gives the terminal correction from actual mask and column readouts. `canonical_paired_readouts_of_chart_pair` proves equality of both actual paired sums through the physical horizon, and `chart_canonical_positive_head` identifies the positive initial rows. |
| §4 Lem 4.2 | Paired derivatives | `lem:paired-shifts` | ✅ Full. `paired_shifts_of_chart_pair` proves `eq:mixed` for all polynomial inputs at every coefficient through the horizon and `eq:midpoint` as an identity of matrices at every pulse index, on the canonical compensated readings of two Schur-equal proper charts of one pitch with outer span two (`canonical_paired_shifts_of_chart_pair` takes the strips as arguments, `readings_paired_shifts` states it on abstract readings). |
| §5 Lem 5.1 | Cyclic-group separation | `lem:translation` | ✅ Full. `CyclicSigns.cyclic_translation_separation`. |
| §5 Lem 5.2 | Leading period and residual | `lem:leading` | ✅ Full. `canonical_exceptional_leading` derives the least proper period, exceptional support, zero sum, and convolution in one orientation from the actual canonical comparison. |
| §6 Lem 6.1 | Last-partner elimination | `lem:last-partner` | ✅ Full. `fixed_row_elimination` and `symmetric_ordered_elimination`. |
| §6 Lem 6.2 | Private lift independence | `lem:private` | ✅ Full. `first_family_lift_independence` and `second_family_lift_independence`; the measured tuples are supplied in the canonical propagation argument. |
| §6 Lem 6.3 | Fitted lift independence and periods | `lem:fitted` | ✅ Full. `FittedGrid.combination_eq_of_lifts` and `FittedGrid.fitted_partner_period` supply the fitted elimination at each reach of canonical propagation. |
| §6 Lem 6.4 | Shift propagation | `lem:propagation` | ✅ Full. `canonical_propagation_of_leading` proves both descents and all four private-row periods, derives the greatest-reach fit on the actual strips, and supplies the numerical promotion bounds. |
| §7 Lem 7.1 | Placed equations at permanent rises | `lem:starts` | ✅ Full. `rotated_square_of_rise`, `placed_log_on_cut`, `private_zero`, `placedIncrement`, and `placed_paired` construct and verify the actual placed solves and their equations. |
| §7 Lem 7.2 | First-motion vanishing | `lem:first-motion` | ✅ Full. `FirstMotion.first_motion_vanishing` uses the actual placed commutators and private-zero rows from `PlacedPaired.placedProjection`. |
| §7 Lem 7.3 | Unique permanent rise | `lem:rise` | ✅ Full. `canonicalPlacedReadouts` constructs the actual Euler and doubled-sector readouts as well as the placed equations. `CanonicalPlacedReadouts.riseUpgrade` supplies the full-depth period. |
| §7 Lem 7.4 | Period promotion | `lem:promotion` | ✅ Full. The actual propagation law and rise upgrade supply period promotion, and `domino_comparison` returns the resulting proper divisor charts. |
| §8 Lem 8.1 | Closed-path traces | `lem:path` | ✅ Full. `ClosedPath.closed_path` uses the traced-edge hypothesis; `complete_letter_field_formally_real` supplies formal reality of the actual coefficient field. |
| §8 Lem 8.2 | Ribbon-outer case | `lem:ribbon` | ✅ Full. `restore_ribbon_all` gives the two-slot bound and the restoration conclusion for every ribbon outer at every overlap width. Width zero uses the empty-overlap route. At positive width the private words repeat from copy to copy (`ribbon_mate_private_repeat`), the nonspanning case gives the head inclusions (`ribbon_mate_head_inclusions_of_nonspanning`), and the spanning case is `ribbon_spanning_head_inclusions`. |
| §9 | Large interval matching and alignment | `sec:transfer` | ✅ Full for the window argument. `chart_children_match_mate` preserves repeated occurrences and the strict area bound. `chart_mate_large_diagram_grid` puts the actual opens and closes on their respective grids, and `chart_mate_large_incident_products` compares both indexed products modulo the prime through the available gap windows. `nonribbon_common_inner_of_charts` lifts and divides along the whole chain to one literal inner of span `p + w` for the cell components and the charts of the noncell components, `noncell_chart_of_areaIH` applies the induction hypothesis to the matched noncell components, and `nonribbon_step` gives a legal mark on the inner when a noncell chart exists or `w = 0`; for all-cell components with `w > 0` the mark is `lemCellMark_proved`. |
| §9 Lem 9.1 | Cell-case mark | `lem:cell` | ✅ Full. `lemCellMark_proved` uses the direct comparisons in `CellStartAdmission` when at least one first head starts a cell. With two free first heads, `cell_mark_of_two_free_firsts` constructs the mark from the actual closed path at the first spanning head or cell start. `q4_cell_mark_from_first_start` and `b20_cell_mark_from_free_trace` give concrete chart instances. |
| §9 eq. (9.1) | Free-first identity | `eq:free-first` | ✅ Full. `cell_free_first_observations` gives the identity in both reads when both first heads are free. `terminal_in_initial_one_first_start` uses the corresponding compensated border observation when only one is free. No action on the omitted pivot is assumed. |
| §9 Lem 9.2 | Free-head admission | `lem:free-heads` | ✅ Full. `free_native_of_marked_windows` returns a native head for the supplied positive-width mark. `upper_zero_of_selected_trial_interval` closes the actual exceptional run, and `padded_inverse_eq_of_gauged_upper` recovers its flags. `free_heads_native_proved` gives the cap-table formulation at every width. |

## Differences from paper

| Where | Item | Lean declaration | Module | Description |
|---|---|---|---|---|
| §9.2 | `subsec:marked` | `nonribbon_private_bits_on_profiles` | `NonribbonPrivateWords` | the clock's private-return theorem supplies the stationary private words instead of the stationary trace calculation |

## Dependencies

Components named `Shields.` and `Vendor.` are in `_lean_shared/`; every other component is a set of modules copied from sibling papers, each file carrying a `TODO-COPIED` line that names its source.

| Component | Used by | Description |
|---|---|---|
| `CornerGluing` | `CornerComparison`, `LargeIntervalMatches` | Corner cofactor transport and the matching of the connected substituted children. |
| `GluingCore` | reached transitively, through `CornerGluing` | Diagrams, composition, cell profiles and Schur functions, and transposition for the corner modules. |
| `Shields.Algebra.BigOperators.Finset` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | Sign-reversing involutions defined only off a subpredicate, for sums and products over a `Finset`. |
| `Shields.Combinatorics.Young.ElementarySymmetric` | Modules of `GluingCore`, `SkewCornerDescent`, `SkewGluing` | Elementary symmetric polynomials as sums over subsets. |
| `Shields.Combinatorics.Young.JacobiTrudi` | Modules of `SkewRestorationClock` | The Jacobi–Trudi determinant and the minors of a Toeplitz matrix. |
| `Shields.Combinatorics.Young.LGVInvolution` | reached transitively, through `Shields.Combinatorics.Young.LGVMixed` | The Lindström–Gessel–Viennot involution at every number of rows. |
| `Shields.Combinatorics.Young.LGVMixed` | reached transitively, through `Shields.Combinatorics.Young.LGVOddTableau` | The cancellation for the mixed crossing predicate. |
| `Shields.Combinatorics.Young.LGVOddPaths` | reached transitively, through `Shields.Combinatorics.Young.LGVOddResidue` | Lattice paths over an odd alphabet. |
| `Shields.Combinatorics.Young.LGVOddResidue` | reached transitively, through `Shields.Combinatorics.Young.LGVMixed` | The branching sum at `m` mixed paths. |
| `Shields.Combinatorics.Young.LGVOddTableau` | Modules of `GluingCore`, `SkewCornerDescent`, `SkewGluing` | Mixed-alphabet Jacobi–Trudi via tableau paths. |
| `Shields.Combinatorics.Young.LGVPaths` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | Lattice paths, words, and the cancellation at two paths. |
| `Shields.Combinatorics.Young.LGVSelection` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | The canonical first crossing of a family of paths. |
| `Shields.Combinatorics.Young.LGVTableau` | Modules of `CornerGluing`, `GluingCore`, `SkewGluing`, `SkewRestorationClock`, `SkewRibbonCoarsenings` | Ordinary Jacobi–Trudi via tableau paths. |
| `Shields.Combinatorics.Young.SchurPolynomial` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial.Basic` | Schur polynomials from semistandard Young tableaux. |
| `Shields.Combinatorics.Young.SkewCells` | reached transitively, through `Shields.Combinatorics.Young.LGVOddTableau` | The cells of a skew shape and its rows and columns as words. |
| `Shields.Combinatorics.Young.SkewSchurPolynomial` | Modules of `GluingCore`, `SkewGluing` | Skew Schur polynomials and the supersymmetric hook criterion. |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Basic` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial` | Skew diagrams, skew tableaux, and the skew Schur polynomial. |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Index` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial` | The hook criterion as a packing rule on a row set. |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Super` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial` | Super skew Schur functions and the supersymmetric hook criterion. |
| `Shields.LinearAlgebra.Matrix.BlockMono` | reached transitively, through `Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor` | Permutations that split `Fin N` into a monotone block and its complement. |
| `Shields.LinearAlgebra.Matrix.CauchyBinet` | Modules of `SkewJacobiNegative` | The Cauchy–Binet formula and the discrete Andréief identity. |
| `Shields.LinearAlgebra.Matrix.DesnanotJacobi` | Modules of `CornerGluing`, `GluingCore`, `SkewCofactorIndependence`, `SkewCoframeRigidity`, `SkewCornerDescent`, `SkewGluing`, `SkewJacobiNegative`, `SkewRibbonPeriod`, `SkewRibbonRecognition` | The Desnanot–Jacobi determinant identity. |
| `Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor` | Modules of `SkewRibbonRecognition` | Jacobi's complementary-minor identity. |
| `Shields.LinearAlgebra.Matrix.ToeplitzLower` | Modules of `SkewRestorationClock` | Lower-triangular Toeplitz matrices. |
| `Shields.LinearAlgebra.Matrix.TotallyNonneg.Basic` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | Matrices all of whose minors are nonnegative. |
| `Shields.LinearAlgebra.Matrix.TotallyNonneg.Reciprocal` | Modules of `SkewRestorationClock` | The reciprocal of a totally nonnegative power series. |
| `SkewAreaInduction` | reached transitively, through `SkewRestorationClock` | Chart decoding, child keys and the period dispatch of the area induction. |
| `SkewBoundaryReconstruction` | reached transitively, through `SkewClassInflation` | First-row deletion, northeast extension and capped cofactors. |
| `SkewClassInflation` | reached transitively, through `SkewRibbonPeriod` | Diagram composition and class inflation for the fixed-mark argument. |
| `SkewCofactorIndependence` | reached transitively, through `SkewCoframeRigidity` | Independence of the cofactor coordinates, for the coframe modules. |
| `SkewCoframeRigidity` | reached transitively, through `SkewRestorationClock` | Nonvanishing of the actual coframe coordinates used to recover both boundary supports. |
| `SkewCornerDescent` | reached transitively, through `CornerGluing` | Corner descent: transport of the corner cofactor to the substituted children. |
| `SkewGluing` | Diagram, word-test and marked-fiber modules (`DegenerateDivisorTest`, `DiscreteSelectors`, `CorFiberFull`) | Diagram representation, legal composition, skew Schur functions, and the connected-double equality of Olson and Harris. |
| `SkewJacobiNegative` | reached transitively, through `SkewClassInflation` | Corner minors, weighted readings and strictly triangular paths for the class-inflation modules. |
| `SkewMarkedFactor` | `DiscreteSelectors`, `InnerRecovery`, `NonribbonChainStep`, `WeightedActivity` | Ordinary and mixed covariance, low normalizers, factor recovery, and the mark atlas. |
| `SkewPeriodComparison` | reached transitively, through `SkewAreaInduction` | Primitive least-common-multiple comparison of periods. |
| `SkewRestorationClock` | Word tests, proper operators, canonical strips, incident windows, ribbon private counts, and the nonribbon chain (`LemCellProved`, `NonribbonPrivateWords`, `NonribbonNativeSlots`, `FreeHeads`) | Closed words, chart recognition, padded inverses, prime-occurrence matching, block reflection, strip calibration, cell admission, and free-head analysis. |
| `SkewRibbonCoarsenings` | reached transitively, through `SkewClassInflation` | Ribbon coarsenings and the all-odd invariant. |
| `SkewRibbonPeriod` | `CornerSkewBridge`, `FiberClassAssembly` | Fixed-mark faithfulness for the marked-fiber assembly. |
| `SkewRibbonRecognition` | reached transitively, through `SkewRestorationClock` and `SkewAreaInduction` | The domino probe proof used by the ribbon probes. |
| `Vendor.AlgebraicCombinatorics.DeterminantsBasic` | Modules of `SkewBoundaryReconstruction`, `SkewCofactorIndependence`, `SkewJacobiNegative` | Basic properties of determinants. Vendored from [facebookresearch/algebraic-combinatorics](https://github.com/facebookresearch/algebraic-combinatorics) (Meta Platforms), a formalization of Grinberg's *An Introduction to Algebraic Combinatorics*. |
| `Vendor.AlgebraicCombinatorics.FPS.ExpLog` | reached transitively, through `Vendor.AlgebraicCombinatorics.FPS.NonIntegerPowers` | Exponentials and logarithms of formal power series. Vendored from [facebookresearch/algebraic-combinatorics](https://github.com/facebookresearch/algebraic-combinatorics) (Meta Platforms), a formalization of Grinberg's *An Introduction to Algebraic Combinatorics*. |
| `Vendor.AlgebraicCombinatorics.FPS.InfiniteProducts` | reached transitively, through `Vendor.AlgebraicCombinatorics.FPS.ExpLog` | Infinite products of formal power series. Vendored from [facebookresearch/algebraic-combinatorics](https://github.com/facebookresearch/algebraic-combinatorics) (Meta Platforms), a formalization of Grinberg's *An Introduction to Algebraic Combinatorics*. |
| `Vendor.AlgebraicCombinatorics.FPS.Limits` | reached transitively, through `Vendor.AlgebraicCombinatorics.FPS.InfiniteProducts` | Limits of formal power series. Vendored from [facebookresearch/algebraic-combinatorics](https://github.com/facebookresearch/algebraic-combinatorics) (Meta Platforms), a formalization of Grinberg's *An Introduction to Algebraic Combinatorics*. |
| `Vendor.AlgebraicCombinatorics.FPS.NonIntegerPowers` | Modules of `SkewCornerDescent` | Non-integer powers of formal power series. Vendored from [facebookresearch/algebraic-combinatorics](https://github.com/facebookresearch/algebraic-combinatorics) (Meta Platforms), a formalization of Grinberg's *An Introduction to Algebraic Combinatorics*. |
| `Vendor.AlgebraicCombinatorics.FPS.XnEquivalence` | reached transitively, through `Vendor.AlgebraicCombinatorics.FPS.Limits` | `x^n`-equivalence of formal power series. Vendored from [facebookresearch/algebraic-combinatorics](https://github.com/facebookresearch/algebraic-combinatorics) (Meta Platforms), a formalization of Grinberg's *An Introduction to Algebraic Combinatorics*. |
| `Vendor.AlgebraicCombinatorics.Permutations.Basics` | reached transitively, through `Vendor.AlgebraicCombinatorics.SymmetricFunctions.Definitions` | Cycles and involutions of permutations. Vendored from [facebookresearch/algebraic-combinatorics](https://github.com/facebookresearch/algebraic-combinatorics) (Meta Platforms), a formalization of Grinberg's *An Introduction to Algebraic Combinatorics*. |
| `Vendor.AlgebraicCombinatorics.SymmetricFunctions.Definitions` | Modules of `CornerGluing`, `GluingCore`, `SkewGluing` | Symmetric polynomials and the action of the symmetric group. Vendored from [facebookresearch/algebraic-combinatorics](https://github.com/facebookresearch/algebraic-combinatorics) (Meta Platforms), a formalization of Grinberg's *An Introduction to Algebraic Combinatorics*. |

## License

Code is made available under the MIT license (see `LICENSE.txt`).
The repository's patent and trademark terms also apply.

## References

Refer to the paper for references.
