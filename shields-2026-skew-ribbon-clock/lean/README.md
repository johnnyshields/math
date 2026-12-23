# Lean 4 formalization — A proof of ribbon Schur equivalence by mixed derivatives

Formalizes `shields-2026-skew-ribbon-clock.tex` against Mathlib
(`leanprover/lean4:v4.34.1`, namespace `SkewRibbonClock`).  **The development is unconditional:
no `sorry`, no project axiom anywhere in the tree.**  The guarded results report
`[propext, Classical.choice, Quot.sound]` under `#print axioms`.

The paper reproves the classification of ribbon Schur equivalence of Billera, Thomas and van
Willigenburg [1]: two connected ribbons have the same Schur function exactly when their canonical
lists of factors have the same length and corresponding factors are equal or reversals of one
another, and the class of a ribbon then has exactly `2^r` members up to translation.  The proof
finds a common inner factor of two distinct, non-rotated ribbons with equal Schur functions by
mixed derivatives of the two boundary series, and descends on the outer ribbons.  In fixed
orientations the gcd of the generic derivative orders gives the greatest common inner weight.
The reconstruction uses the reflected boundary quotient and a descending sequence of gcds.
Only its interpretation as the weight of the longest identical canonical suffix uses the
classification.

The proofs in the paper are noncomputational and do not depend on the code here.

## Build

```
lake exe cache get   # fetch the pinned Mathlib build cache (once)
lake build
```

## Result coverage

> **Work in progress.**  All proofs in the paper are unconditional and noncomputational.  A row
> marked **⚠️ Partial** below reflects the state of the Lean formalization, not of the paper.

The headline results are pinned to the standard footprint by `#guard_msgs` in
`SkewRibbonClock/AxiomCheck.lean`, so a `sorry` or a stray axiom entering any dependency fails the
build rather than silently weakening a row here.

Equality of ribbon Schur functions is carried through the unsigned inventory `G`; the two are
identified by `schur_eq_iff_G_eq`, and the classification is also stated directly for the Schur
function.  The `Assembly` theorems take no hypothesis other than the ribbons and their canonical
lists.

| Where | Result | Paper | Lean | Status |
|---|---|---|---|---|
| §1 Thm 1.1 | Common inner factor | `thm:common-inner` | `common_inner_clock` (the sibling's `CommonInnerStatement`) | ✅ Full |
| §1 Thm 1.2 | Ribbon Schur equivalence and class size | `thm:classification` | `Assembly.classification_iff`, `Assembly.classification_card`; inventory form `Assembly.main_iff_inventory`, `Assembly.main_card_inventory` | ✅ Full |
| §3 Prop 3.2 | Profile after at most one half-turn | `prop:profile` | `exists_profile` | ✅ Full |
| §4 Prop 4.2 | First partial period | `prop:first-period` | `first_period` | ✅ Full |
| §5 Prop 5.1 | Repetition of the internal steps and minimality under divisibility | `prop:repetition` | `repetition`, `least_shared_inner`, `SharedInner.dvd_profile` | ✅ Full |
| §6 Prop 6.1 | Paired factor lists | `prop:paired-lists` | `Assembly.paired_lists`, `pairedListsStatement_of_commonInner` | ✅ Full |
| §7 Prop 7.1 | The three gcds agree and give the unique greatest common inner factor with Schur-equal outers | `prop:generic-orders` | `generic_orders`, `generic_unique_factor`; `reversed_unit_example` includes a whole reversal with greatest weight one | ✅ Full |

## Structural coverage

| Where | Result | Paper | Lean | Status |
|---|---|---|---|---|
| §2 Lem 2.1 | Product of boundary series with `h_0` an invertible indeterminate, and the equality of the terminal coefficients | `lem:boundary-product`, `eq:boundary-product` | `boundary_product` (every ring and every `h` with `h 0` a unit), `boundary_product_universal` (the ring `ℤ[h_0^{±1}, h_1, …]`), `exists_isBoundary`, `IsBoundary.coeff_eq_of_isUnit`, `chi_eq_coeff`.  The chain uses the case `h_0 = 1`, through `consistent_of_G_eq` over `product_eq` | ✅ Full |
| §2 eq. (2.2) | Terminal coefficient: the ribbon Schur function is `(-1)^{|C|} χ` | `eq:terminal` | `ribbon_eq_chi` | ✅ Full |
| §2 eq. (2.3) | Coordinates `v_i` of the boundary pair: arbitrary values give a solution, a solution with vanishing terminal coefficient gives the values, and they are unique | `eq:coordinates` | `isBoundary_coord`, `coeff_last_coord`, `recover`, `coordinates_unique`, `coords_coordH`; `Aser`, `Vser`, `Hser`, `evH`, `evH_Rvec` for the chain | ✅ Full |
| §2 eq. (2.4) | The proper-index recurrence of the quotient series | `eq:recurrence` | `zp`, `zp_rec`, `coeff_A_noncut`, `coeff_V_cut`, `Consistent` | ✅ Full |
| §2 eq. (2.5) | Cut and noncut sums at the terminal index for `X`, `Y` and `X + Y + XY` | `eq:terminal-sums` | `terminal_boundary_product`, `zp_product_through`, `terminal_sums` | ✅ Full |
| §2 eq. (2.6) | The mixed recurrence for `XY`; `f + r = g + t` | `eq:mixed` | `mixed_eq`, `linear_rel` | ✅ Full |
| §3 | Admissible orderings: the mixed coefficient `X[I]`, the weight `k` of `X_k`, and the mixed derivative of the series at zero being `X[I] z^{σ(I)}` | — | `adm_singleton`, `adm_rec`, `mcoef_mul`, `mcoef_X_mul`, `zp_weight`, `mcoef_zp_of_ne`, `pderiv_zp_of_lt` | ✅ Full |
| §3 Lem 3.1, eq. (3.1) | Signed sums and the subgroup lemma | `eq:signed-sums`, `lem:signed-support` | `pair_rel`, `sum_rule`, `signed_support`, `closure_ne_top` | ✅ Full |
| §3 eq. (3.2) | The profile of `β` off `pℤ` | `eq:profile` | `Profile`, `exists_profile` | ✅ Full |
| §4 Lem 4.1, eq. (4.1), (4.2) | Propagation on a finite interval | `lem:propagation`, `eq:prefix`, `eq:propagation` | `propagation`, `prefix_identity`, `TestData.identity` | ✅ Full |
| §5 after Prop 5.1 | Order three for one switch, order `m + 4` at the bottom of the descent, and the logarithmic bound | — | `TestData.single_order`, `TestData.descent_order`, `TestData.order_bound` use local tests without assuming consistency | ✅ Full |
| §5 after Prop 5.1 | Differentiate in the next coordinate, then retain only the prefix variables.  The first nonzero coefficient is the prefix monomial, at the sum through the next entry.  This uses the local mismatches and periods, not `Consistent`. | — | `columnStart_of_gate`, `specialized_column`, `ColumnStart.order` | ✅ Full |
| §6 eq. (6.1) | Cut set of a composition product, associativity and reversal | `eq:cuts` | `compCuts`, `literal_factor_iff` (a divisor of the weight is an inner weight exactly when the cut word is constant on the nonzero residues), `partsCuts_compose`, `compCuts_assoc'`, `revCuts_compCuts'` | ✅ Full |
| §6 eq. (6.2) | Substitution laws and injectivity of the substitution | `eq:substitution` | `G_compCuts`, `Psi_compCuts'`, `Psi_revCuts'`, `Psi_injective` | ✅ Full |
| §6 proof of Thm 1.1 | Factorization from the period and the descent | `thm:common-inner` | `struct_common_inner`, `common_inner_clock` | ✅ Full |
| §7 | First departure from a grid and equality of the three prefix gcds, including the terminal index | `sec:generic-orders` | `colFinset`, `expFinset`, `supportFinset`, `first_departure_mem_colFinset`, `prefix_gcd_eq`, `order_gcd_eq` | ✅ Full |
| §7 | Noncancellation, reflected change of coordinates and fitting comparisons up to the last copy | `prop:generic-orders` | `zp_ne_of_step`, `evV_reflected_zp`, `reflected_zp_ne_iff`, `fitting_shift` | ✅ Full |
| §7 | Cyclic repetition at the support gcd, cancellation and the inclusive test through `N − e` for all three sets | `sec:generic-orders` | `grid_descent`, `SharedInner.outer_eq`, `truncated_test` | ✅ Full |
| §7 | For the aligned pair, support on multiples of `T` and `ℓ ∣ T ∣ gcd S ∣ p` | `sec:generic-orders` | `support_remark_of_repetition`, `aligned_weights` | ✅ Full |
| §7 | Span 36: `3 < 6 < 12` and the divisor two is not an inner weight | `sec:generic-orders` | `StrictExample.strict_weights`, `StrictExample.coeff_eighteen`, `StrictExample.divisor_not_inner` | ✅ Full |
| §7 | Greatest weight as the weight of the longest identical canonical suffix, including merges and the empty suffix | `sec:generic-orders` | `longestCommonSuffix_spec`, `common_suffix_normalize_append`, `generic_suffix`, `generic_weight_of_empty_suffix` | ✅ Full |

## Differences from paper

| `§` | `Item` | `Lean declaration` | `Module` | `Description` |
|---|---|---|---|---|
| `§2` | `Lem 2.1` `lem:boundary-product`, `eq:coordinates` | `consistent_of_G_eq` | `Bridge.Series` | the paper derives the recurrences from the product identity with `h_0` an indeterminate, in the coordinates `v_i`; here the copied product identity at `h_0 = 1` is evaluated along `h_j ↦ [z^j] V / A`, and the two paper statements are proved separately (`boundary_product`, `recover`) |
| `§3` | `Lem 3.1` `lem:signed-support` | `signed_support` | `Core.SignedSupport` | the paper passes to the quotient by `K = ⟨W⟩` and takes a smaller counterexample there; here the induction runs on `\|P\| + \|Q\|` inside the same group, replacing `(P, Q)` by `(P, L)`, and the group is any finite abelian group |
| `§5` | `prop:repetition` | `repetition` | `Core.Repetition` | The stopping weight divides every multiple `e` of `ℓ` for which the first word repeats off `eℤ`.  This implication needs neither `e ∣ p` nor agreement with the second word there. |
| `§6` | `eq:substitution` (injectivity of the substitution) | `Psi_injective` | `CommonInner` | the paper reads off the coefficient of the highest power of `h_{je}` and inducts on `j`; here injectivity follows from `depth_cancel_int`, which preserves the lowest nonzero homogeneous component |
| `§7` | `prop:generic-orders`, the set `S` | `mem_expFinset_iff_subfield` | `Core.GenericOrders` | The ambient field is the fraction field of the polynomial ring in all coordinates.  Restricting scalars to any subfield containing the proper coordinates, in particular `ℚ(v_1, …, v_{N-1})`, preserves the orders. |

## Dependencies

The development depends on the repository-wide `_lean_shared/` tree and on modules copied from a
sibling paper's formalization [2].  The copies live under `SkewRibbonCoarsenings/` and
`SkewRibbonAYB/` and are used unchanged; they supply the cut-word algebra of the unsigned
inventory, the ribbon Schur function, the boundary series, the descent and the canonical lists.
Their `-- TODO-COPIED` lines name the sources.

| Component | Used by | Description |
|---|---|---|
| `Shields.Algebra.BigOperators.Finset` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | Sign-reversing involutions defined only off a subpredicate.  Shared library, available to every paper in the repository |
| `Shields.Combinatorics.Young.JacobiTrudi` | reached transitively, through `Shields.Combinatorics.Young.LGVPaths` | The Jacobi–Trudi determinant and the minors of a Toeplitz matrix.  Shared library |
| `Shields.Combinatorics.Young.LGVInvolution` | reached transitively, through `Shields.Combinatorics.Young.LGVTableau` | The Lindström–Gessel–Viennot involution at every number of rows.  Shared library |
| `Shields.Combinatorics.Young.LGVPaths` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | Lattice paths, words and the two-path cancellation.  Shared library |
| `Shields.Combinatorics.Young.LGVSelection` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | Selecting the first crossing of a family of paths.  Shared library |
| `Shields.Combinatorics.Young.LGVTableau` | reached transitively, through `SkewRibbonCoarsenings.RibbonSchur` | Families of non-intersecting paths as bounded semistandard skew tableaux.  Shared library |
| `Shields.Combinatorics.Young.SchurPolynomial` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial.Basic` | Schur polynomials from semistandard tableaux.  Shared library |
| `Shields.Combinatorics.Young.SkewCells` | reached transitively, through `Shields.Combinatorics.Young.LGVTableau` | The cells of a skew shape, with its rows and columns as words.  Shared library |
| `Shields.Combinatorics.Young.SkewSchurPolynomial` | reached transitively, through `Shields.Combinatorics.Young.JacobiTrudi` | Skew Schur polynomials and the supersymmetric hook criterion.  Shared library |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Basic` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial` | Skew Young diagrams, skew tableaux and the skew Schur polynomial.  Shared library |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Index` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial` | The hook criterion as a packing rule on a row set.  Shared library |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Super` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial` | Super skew Schur functions and the supersymmetric hook criterion.  Shared library |
| `Shields.LinearAlgebra.Matrix.BlockMono` | reached transitively, through `Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor` | Permutations that split `Fin N` into a monotone block and its complement.  Shared library |
| `Shields.LinearAlgebra.Matrix.CauchyBinet` | reached transitively, through `Shields.LinearAlgebra.Matrix.TotallyNonneg.Basic` | The Cauchy–Binet formula and the discrete Andréief identity.  Shared library |
| `Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor` | reached transitively, through `Shields.LinearAlgebra.Matrix.TotallyNonneg.Reciprocal` | Jacobi's complementary-minor identity.  Shared library |
| `Shields.LinearAlgebra.Matrix.ToeplitzLower` | reached transitively, through `Shields.LinearAlgebra.Matrix.TotallyNonneg.Reciprocal` | Lower-triangular Toeplitz matrices, turning Cauchy convolution into matrix multiplication.  Shared library |
| `Shields.LinearAlgebra.Matrix.TotallyNonneg.Basic` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | Matrices all of whose minors are nonnegative.  Shared library |
| `Shields.LinearAlgebra.Matrix.TotallyNonneg.Reciprocal` | reached transitively, through `SkewRibbonAYB.MatrixSeries` | The reciprocal of a totally nonnegative power series.  Shared library |
| `SkewRibbonCoarsenings.AlternatingNear` | reached transitively, through `SkewRibbonCoarsenings.OddInvariant` | Alternating near-concatenations and the all-odd invariant.  Copied from the sibling paper [2] |
| `SkewRibbonCoarsenings.CompositionProduct` | reached transitively, through `SkewRibbonCoarsenings.LiteralFactor` | The composition product and its cut set.  Copied from [2] |
| `SkewRibbonCoarsenings.Coordinates` | reached transitively, through `SkewRibbonCoarsenings.LiftIdentity` | Composition coordinates.  Copied from [2] |
| `SkewRibbonCoarsenings.Defs` | `Core.Setting` | Compositions, cut sets and coarsening inventories, with the unsigned inventory `G`.  Copied from [2] |
| `SkewRibbonCoarsenings.DepthCancel` | `CommonInner` | Fixed-inner composition preserves the first ordinary degree.  Copied from [2] |
| `SkewRibbonCoarsenings.DepthDefs` | reached transitively, through `SkewRibbonCoarsenings.RibbonExpansion` | First distinguishing depth and the cumulative optimum.  Copied from [2] |
| `SkewRibbonCoarsenings.Labels` | reached transitively, through `SkewRibbonCoarsenings.TriangleIdentity` | Labeled counts and the label factor.  Copied from [2] |
| `SkewRibbonCoarsenings.LiftIdentity` | reached transitively, through `SkewRibbonCoarsenings.DepthDefs` | The lift identity, the extraction and the unit witness.  Copied from [2] |
| `SkewRibbonCoarsenings.LiteralFactor` | `Core.DescentStruct` | Literal inner factors.  Copied from [2] |
| `SkewRibbonCoarsenings.LowOrder` | reached transitively, through `SkewRibbonCoarsenings.DepthDefs` | Low-order balance.  Copied from [2] |
| `SkewRibbonCoarsenings.Nonlinear` | reached transitively, through `SkewRibbonCoarsenings.DepthCancel` | Near-squaring is not linear on inventories.  Copied from [2] |
| `SkewRibbonCoarsenings.OddInvariant` | reached transitively, through `SkewRibbonCoarsenings.LiftIdentity` | The all-odd invariant lifts.  Copied from [2] |
| `SkewRibbonCoarsenings.PartsAndCuts` | reached transitively, through `SkewRibbonCoarsenings.CompositionProduct` | Compositions as lists of parts, and their cut sets.  Copied from [2] |
| `SkewRibbonCoarsenings.RibbonExpansion` | reached transitively, through `SkewRibbonAYB.Cuts` | The ribbon expansion and ribbon equality.  Copied from [2] |
| `SkewRibbonCoarsenings.RibbonSchur` | reached transitively, through `SkewRibbonCoarsenings.RibbonExpansion` | The ribbon Schur function, defined independently of the coarsening polynomial.  Copied from [2] |
| `SkewRibbonCoarsenings.Seam` | reached transitively, through `SkewRibbonCoarsenings.PartsAndCuts` | The seam identity.  Copied from [2] |
| `SkewRibbonCoarsenings.Setting` | reached transitively, through `SkewRibbonCoarsenings.TriangleIdentity` | The normalized setting and the support-separation statement.  Copied from [2] |
| `SkewRibbonCoarsenings.TriangleIdentity` | reached transitively, through `SkewRibbonCoarsenings.LowOrder` | The triangle identity.  Copied from [2] |
| `SkewRibbonCoarsenings.Unsigned` | reached transitively, through `SkewRibbonAYB.Cuts` | Unsigned composition as substitution.  Copied from [2] |
| `SkewRibbonAYB.Canonical` | `Assembly` | Uniqueness of the canonical list and the class size.  Copied from [2] |
| `SkewRibbonAYB.CanonicalChains` | reached transitively, through `SkewRibbonAYB.Canonical` | Uniqueness of the canonical list.  Copied from [2] |
| `SkewRibbonAYB.CanonicalDefs` | `PairedLists`, `SharedFactor` | Canonical factor lists.  Copied from [2] |
| `SkewRibbonAYB.CanonicalExist` | reached transitively, through `SkewRibbonAYB.CanonicalLattice` | Existence of the canonical list.  Copied from [2] |
| `SkewRibbonAYB.CanonicalLattice` | reached transitively, through `SkewRibbonAYB.CanonicalChains` | Divisor lattice of inner weights.  Copied from [2] |
| `SkewRibbonAYB.Cuts` | `CommonInner` | Composition cut formula, associativity, reversal and the substitution laws.  Copied from [2] |
| `SkewRibbonAYB.Descent` | `CommonInner`, `PairedLists` | Descent from a common inner factor to paired factor lists.  Copied from [2] |
| `SkewRibbonAYB.MatrixBorder` | reached transitively, through `SkewRibbonAYB.MatrixRibbon` | Bordered determinant and its gradient.  Copied from [2] |
| `SkewRibbonAYB.MatrixProper` | reached transitively, through `SkewRibbonAYB.MatrixRiccati` | Proper inverse and the boundary series `R` and `L`.  Copied from [2] |
| `SkewRibbonAYB.MatrixRibbon` | `Bridge.Boundary` | Ribbon Schur function as the bordered determinant; product of boundary series.  Copied from [2] |
| `SkewRibbonAYB.MatrixRiccati` | reached transitively, through `SkewRibbonAYB.MatrixBorder` | Riccati system of the proper inverses.  Copied from [2] |
| `SkewRibbonAYB.MatrixSeries` | reached transitively, through `SkewRibbonAYB.MatrixProper` | Toeplitz series layer of the boundary series.  Copied from [2] |
| `SkewRibbonAYB.RibbonWeight` | `Assembly` | Weight of equal ribbon Schur functions.  Copied from [2] |
| `SkewRibbonAYB.Riccati` | reached transitively, through `SkewRibbonAYB.MatrixSeries` | Derivatives of proper inverses.  Copied from [2] |

## License

Code is made available under the MIT license (see `LICENSE.txt`).  This directory is also
subject to the patent and trademark terms in the `LICENSE.txt` at the root of the repository.

## References

1. L. J. Billera, H. Thomas and S. van Willigenburg, *Decomposable compositions, symmetric
   quasisymmetric functions and equality of ribbon Schur functions*, Advances in Mathematics
   **204** (2006), 204–240. [doi:10.1016/j.aim.2005.05.014](https://doi.org/10.1016/j.aim.2005.05.014)
2. J. Shields, *A common-factor proof of ribbon Schur equivalence*, preprint, 2026.
   [doi:10.5281/zenodo.24838091](https://doi.org/10.5281/zenodo.24838091)

Refer to the paper for references.
