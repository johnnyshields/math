# Lean 4 formalization — A parity-word criterion for equality of skew Schur functions

Formalizes `shields-2026-skew-parity-word.tex` against Mathlib
(`leanprover/lean4:v4.34.1`, namespace `SkewParityWord`).  **The development is unconditional: no
`sorry`, no project axiom anywhere in the tree.**  Every result below reports
`[propext, Classical.choice, Quot.sound]` under `#print axioms`.

The paper characterizes equality of skew Schur functions by counting histories of particles that
hop one slot to the right.  Two skew diagrams in a common finite boundary frame with the same row
count have equal skew Schur functions exactly when every parity word, the chronological record of
the parities of the departure slots, is produced by the same number of histories for both.  Every
proposition of the paper is proved here, from the history–interval-ideal bijection and the
compound-matrix proof of the criterion through the last-even reductions to the layer and run
statements of the final section.

The proofs in the paper are noncomputational and do not depend on the code here.

## Build

```
lake exe cache get   # fetch the pinned Mathlib build cache (once)
lake build
```

## Result coverage

The Lean names in this table are pinned to the standard footprint by a `#guard_msgs` in
`SkewParityWord/AxiomCheck.lean`, so a `sorry` or a stray axiom entering any dependency fails the
build rather than silently weakening a row here.

| Where | Result | Paper | Lean | Status |
|---|---|---|---|---|
| §1 Thm 1.1 | Equality of skew determinants is equality of every parity-word count, in a common frame with common row count | `thm:parity` | `parity_criterion`, from `parity_forward` and `parity_converse`; in terms of the finite-variable skew Schur polynomials, `schurEq_iff_C_eq` | ✅ Full |
| §1 Thm 1.1 | The same equivalence for connected diagrams in unpadded frames, either equality forcing the spans and row counts to agree | `thm:parity` | `parity_criterion_connected`, `eq_of_C_eq_connected`, `FlagPair.eq_of_s_eq_connected`; `schurEq_criterion_connected` | ✅ Full |
| §2 Prop 2.1 | Linear extensions of the interval ideal are the histories, matching parity words; every subideal is a weak flag pair | `prop:extensions` | `extensions_equiv`, `FlagPair.C_eq_card_linExts`, `subideal_flagPair` | ✅ Full |
| §4 Prop 4.1 | Last-even reduction, its residual states, and equivalence with ordinary equality | `prop:last-even` | `FlagPair.last_even`, `FlagPair.exists_residual`, `FlagPair.last_even_iff` | ✅ Full |
| §4 Prop 4.2 | Signed last-even sums of skew Schur functions | `prop:signed-last-even` | `signed_last_even` | ✅ Full |
| §5 Prop 5.1 | Shortened target is weak; rank-cut identity; equal states at each cut; strict area drop | `prop:rank-cut` | `FlagPair.cutTarget_weak`, `FlagPair.rank_cut`, `FlagPair.cut_s_eq`, `FlagPair.cut_area_lt` | ✅ Full |

## Structural coverage

The symmetric functions are carried as the polynomial ring `ℚ[h₁, h₂, …]` (`Lam`), the complete
homogeneous functions being independent generators, as the paper's proof of `thm:parity` uses them.
The bridge to `Λ_ℚ` is proved: equality in `Lam` is equality of the skew Schur polynomials in `n`
variables for every `n` (`s_eq_iff_schurEq`).

| Where | Result | Paper | Lean | Status |
|---|---|---|---|---|
| §1 eq. (1.1) | Weak flag pairs, `s_{X,Y} = det (h_{x_i - y_j})`, initial and target slot sets, hops, histories, the character `C_B(w)` | `eq:target` | `FlagPair`, `FlagPair.s`, `FlagPair.target`, `ground`, `histCount`, `FlagPair.C` | — |
| §1 | `s_{X,Y}` specialized at any numeric alphabet is the skew Schur function of the outer and inner partitions, and every skew diagram arises from a flag pair up to translation | `sec:intro` | `FlagPair.alphabetEval_s_eq_skewSchur`, `FlagPair.outer`, `FlagPair.inner`, `exists_flagPair_of_skew`, `FlagPair.alphabetEval_s_ofSkew` | ✅ Full |
| §1 | The complete homogeneous functions `h_1, …, h_n` of `n` variables are algebraically independent, so equality of the determinants `s_{X,Y}` in `Lam` is equality of skew Schur functions | `sec:intro` | `alphabetEval_X_injOn`, `FlagPair.s_mem_supported_Icc`, `s_eq_iff_schurEq` | ✅ Full |
| §1 | A nonempty connected diagram in its unpadded frame, in flag form and as a connected set of cells: connectivity of a skew diagram is `x_i ≥ y_{i+1}` between adjacent occupied rows, and every connected diagram arises from a flag pair using only its occupied rows | `sec:intro` | `cellsConnected_skewCells_iff`, `FlagPair.cellsConnected_iff`, `FlagPair.unpaddedConnected_iff`, `exists_unpaddedConnected_of_connected`, `exists_unpaddedConnected_of_cellsConnected` | ✅ Full |
| §1 | Equal word counts give equal skew Schur functions, as recalled after `thm:parity` | `sec:intro` | `parity_converse` | ✅ Full |
| §1 | Positivity of `s_{X,Y}` on an alphabet of `m ≥ r` ones | `sec:equivalence` | `FlagPair.onesEval_s_pos`, `completeHom_ones` | ✅ Full |
| §2 | Heights, displacements `d_i`, and the interval ideal is a lower ideal | `sec:intervals` | `FlagPair.two_mul_le_b`, `FlagPair.disp_last_le`, `FlagPair.disp_le_succ`, `FlagPair.disp_le`, `FlagPair.ideal_isLowerIdeal` | ✅ Full |
| §2 eq. (2.1) | Bidegree of every complete history | `eq:bidegree` | `FlagPair.bidegree`, `FlagPair.exists_hist` | ✅ Full |
| §2 | At `N = 2` two pairs with equal `h_1` and different bidegree | `sec:intervals` | `equal_s_different_bidegree` | ✅ Full |
| §2 | A half-turn preserves the chronological word | `sec:intervals` | `FlagPair.halfTurn`, `FlagPair.halfTurn_C` | ✅ Full |
| §3 eq. (3.1) | The target coordinate of a product of shears is a signed, scaled Toeplitz minor | `eq:minor` | `eq_minor`, `FlagPair.eps` | ✅ Full |
| §3 | Sorted monomial, degree `r`, extreme generator `h_N`, and the largest initial run of `O` | `sec:equivalence` | `FlagPair.coeff_sorted`, `FlagPair.totalDegree_s_eq`, `FlagPair.exists_support_N`, `FlagPair.initial_O_max` | ✅ Full |
| §4 eq. (4.1) | Last-even decomposition of a character | `eq:last-even` | `FlagPair.last_even`, `FlagPair.lastEvenSum` | ✅ Full |
| §4 | Reverse odd hops at vacancies, the reverse even hop and its residual flags | `sec:reduction` | `FlagPair.fill`, `FlagPair.RevEven`, `FlagPair.residual`, `FlagPair.height_residual`, `FlagPair.residual_weak_iff` | ✅ Full |
| §4 eq. (4.2) | Laplace sign of the target in terms of heights, and the relative sign of a residual | `eq:height-sign` | `FlagPair.sign_eq_pB`, `FlagPair.sign_residual`, `FlagPair.sign_fill` | ✅ Full |
| §4 eq. (4.3) | The signed sum `L_k(B)` | `eq:signed-last-even` | `FlagPair.signedLastEven` | ✅ Full |
| §4 eq. (4.4) | The eight-cell pair with equal signed sums and no equal summand, and the slot-8 test | `eq:four-residuals` | `Example.cellF_s_eq_cellZ_s`, `Example.residuals`, `Example.no_common_summand`, `Example.signed_sums_eq`, `Example.slot8` | ✅ Full |
| §5 eq. (5.1) | Greedy layers and the shortened-frame identity | `eq:rank-cut` | `FlagPair.greedy_block`, `FlagPair.take_gamma`, `FlagPair.rank_cut` | ✅ Full |
| §5 eq. (5.2) | Maximum next block, plateaus, and the unordered path sizes | `eq:runs` | `FlagPair.blocks_iff`, `FlagPair.isGreatest_maxBlock`, `FlagPair.plateau_widths`, `FlagPair.pathSizes_eq_of_maxBlock_eq`, `Paths.eq_of_edgesIn_largest` | ✅ Full |
| §5 eq. (5.3) | Maximizing two-block deletions | `eq:max-sum` | `FlagPair.max_sum`, `FlagPair.card_avail_eq_mVal`, `FlagPair.exists_suffix_iff`, `FlagPair.max_sum_unique`, `FlagPair.max_sum_unique_s` | ✅ Full |
| §5 | The unique four-vertex path on the eight-cell pair | `sec:batches` | `Example.fourPath_cellF`, `Example.fourPath_cellZ`, `Example.layerStarts_three_cellF` | ✅ Full |

## Differences from paper

| Where | Item | Lean declaration | Module | Description |
|---|---|---|---|---|
| §1 Thm 1.1 | `thm:parity`, `eq:minor` | `cmp`, `cmp_mul`, `phi`, `phi_lie`, `cmp_one_add_of_sq_zero` | `Compound`, `Compound.Phi` | the paper works in the exterior power `⋀^{N+1} R²` and its derivations; here the exterior power is its matrix of minors, multiplicative through the shared `Shields.compound_mul` (Cauchy–Binet), the derivation is the first-order part over the dual numbers, and the exponential of a square-zero derivation comes from a doubling identity |
| §1 Thm 1.1 | `thm:parity` | `parity_forward` | `Compound.Forward` | the paper adds an independent `e`-shear, continues a signed equality polynomially and sets the extra parameter to zero; here the shear parameters are nilpotent over an arbitrary `ℚ`-algebra and the chronological coefficient is peeled letter by letter |
| §3 eq. (3.1) | `eq:minor` | `eq_minor` | `Minor` | the paper changes columns by multiplication by `u⁻¹`, so needs `u(0)` invertible; here the columns are written through the lower triangular matrix of `u`, so the identity needs only `u K = v` through degree `N` |
| §1 | `sec:equivalence` | `FlagPair.onesEval_s_pos` | `Schur` | the paper reads positivity from the tableau filling by row number; here it is read from the shared hook criterion `Shields.skewSchur_pos` |
| §2 | `eq:bidegree` | `FlagPair.bidegree` | `Intervals` | the paper tracks `∑ ⌊c_i/2⌋` along a history; here the letter counts are read off the interval ideal through `C_eq_card_linExts` |
| §2 | `sec:intervals` half-turn | `FlagPair.halfTurn_C` | `Intervals` | the paper sends `[i, j]` to `[N - j, N - i]`; here the half-turn is reflection of the slots followed by complement |
| §4 Prop 4.2 | `prop:signed-last-even` | `linear_forward`, `linear_converse` | `SignedLastEven.Linear` | the paper substitutes `h_i ↦ K_i/K_0` on a generic open set and continues polynomially; here the shear parameters are nilpotent and the converse uses the universal coefficients of the generic shear |
| §5 Prop 5.1 | `prop:rank-cut` | `FlagPair.cutTarget_weak` | `Layers` | the paper reads weakness off the displacements `e_i`; here the shifted ideal is shown to be an ideal of the shortened frame |
| §5 Prop 5.1 | `prop:rank-cut` | `FlagPair.cut_s_eq`, `FlagPair.area_eq` | `Layers.Equal`, `Layers.Rows` | the paper reads the new native row count from the bidegree and the area from `eq:bidegree`; here the row count is an alternating sum of layer sizes and the area a sum of `⌊b/2⌋` over the target |
| §5 | `eq:runs` | `Paths.sup_edgesIn_eq` | `Layers.Paths` | the paper counts the edges of an induced forest as `k` minus the number of components; here the count is the number of vertices minus the number of block starts |
| §5 eq. (5.2) | `eq:runs` | `Paths.reachable_pathGraph_iff` | `Layers.Paths` | the paper calls the components of the graph on `A_j` paths; here a component is a maximal run of consecutive starts, shown to agree with reachability in the `SimpleGraph` on `ℕ` with those edges, and the statement that each run is a path is not formalized separately |

## Dependencies

This development depends on the repository-wide `_lean_shared/` tree, including two modules
vendored from open Mathlib pull requests, which reach it through the shared compound-matrix module.

| Component | Used by | Description |
|---|---|---|
| `Shields.Algebra.BigOperators.Finset` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | Sign-reversing involutions defined only off a subpredicate.  Shared library |
| `Shields.Combinatorics.Young.ElementarySymmetric` | `SkewParityWord.Schur.Independence`, for the elementary symmetric function as a skew Schur function of a column | Elementary symmetric functions as skew Schur functions of a column, and their monotonicity.  Shared library |
| `Shields.Combinatorics.Young.JacobiTrudi` | `SkewParityWord.Schur.CompleteHomOnes`, for `completeHom` and the Jacobi–Trudi determinant | The Jacobi–Trudi determinant and the minors of a Toeplitz matrix.  Shared library |
| `Shields.Combinatorics.Young.LGVInvolution` | reached transitively, through `Shields.Combinatorics.Young.LGVTableau` | The Lindström–Gessel–Viennot involution at every number of rows.  Shared library |
| `Shields.Combinatorics.Young.LGVPaths` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | Lattice paths, words and the two-path cancellation.  Shared library |
| `Shields.Combinatorics.Young.LGVSelection` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | Selecting the first crossing of a family of paths.  Shared library |
| `Shields.Combinatorics.Young.LGVTableau` | `SkewParityWord.Schur`, for skew Jacobi–Trudi over the even alphabet | Families of non-intersecting paths as bounded semistandard skew tableaux.  Shared library |
| `Shields.Combinatorics.Young.SchurPolynomial` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial.Basic` | Schur polynomials from semistandard tableaux.  Shared library |
| `Shields.Combinatorics.Young.SkewCells` | reached transitively, through `Shields.Combinatorics.Young.LGVTableau` | The cells of a skew shape, with its rows and columns as words.  Shared library |
| `Shields.Combinatorics.Young.SkewSchurPolynomial` | `SkewParityWord.Schur`, for `skewSchur` and the positivity criterion `skewSchur_pos` | Skew Schur polynomials and the supersymmetric hook criterion.  Shared library |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Basic` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial` | Skew Young diagrams, skew tableaux and the skew Schur polynomial.  Shared library |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Index` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial` | The hook criterion as a packing rule on a row set.  Shared library |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Super` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial` | Super skew Schur functions and the supersymmetric hook criterion.  Shared library |
| `Shields.LinearAlgebra.Matrix.CauchyBinet` | reached transitively, through `Shields.LinearAlgebra.Matrix.TotallyNonneg.Basic` | The Cauchy–Binet formula and the discrete Andréief identity.  Shared library |
| `Shields.LinearAlgebra.Matrix.TotallyNonneg.Basic` | reached transitively, through `Shields.LinearAlgebra.Matrix.TotallyNonneg.Compound` | Matrices all of whose minors are nonnegative.  Shared library |
| `Shields.LinearAlgebra.Matrix.TotallyNonneg.Compound` | `SkewParityWord.Compound`, for the compound matrix `Shields.compound` and its multiplicativity `Shields.compound_mul` | Compound matrices and the spectrum of a matrix with nonnegative minors.  Shared library |
| `Shields.LinearAlgebra.Matrix.UnitRowLaplace` | `SkewParityWord.Minor`, for Laplace expansion along unit rows with the surviving columns named | Laplace expansion along unit rows.  Shared library |
| `Vendor.MathlibPR.PR39834.SchurTriangulation` | reached transitively, through `Vendor.MathlibPR.PR39837.MatrixSchurTriangulation` | Schur triangulation, parts 1 and 2 of an open Mathlib pull request.  Vendored copy of PR 39834 with its author's attribution, to be deleted when the pull request merges |
| `Vendor.MathlibPR.PR39837.MatrixSchurTriangulation` | reached transitively, through `Shields.LinearAlgebra.Matrix.TotallyNonneg.Compound` | Unitary block-triangular Schur triangulation, part 3 of an open Mathlib pull request.  Vendored copy of PR 39837 with its author's attribution, to be deleted when the pull request merges |

## License

Code is made available under the MIT license (see `LICENSE.txt`).  This directory is also
subject to the patent and trademark terms in the `LICENSE.txt` at the root of the repository.

## References

Refer to the paper for references.
