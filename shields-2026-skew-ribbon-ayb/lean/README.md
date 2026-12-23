# Lean 4 formalization — A common-factor proof of ribbon Schur equivalence

Formalizes `shields-2026-skew-ribbon-ayb.tex` against Mathlib
(`leanprover/lean4:v4.34.1`, namespace `SkewRibbonAYB`).  **The development is
unconditional: no `sorry`, no project axiom anywhere in the tree.**  Every result below reports
`[propext, Classical.choice, Quot.sound]` under `#print axioms`.

The paper reproves the classification of ribbon Schur equivalence of Billera, Thomas and van
Willigenburg [1]: two connected ribbons have the same Schur function exactly when their canonical
lists of factors have the same length and corresponding factors are equal or reversals of one
another, and the class of a ribbon then has exactly `2^r` members up to translation, `r` being the
number of factors that differ from their reversals.  Every step is proved here, from the two
matrix readings of an equal pair and the polarized associative Yang–Baxter identity, through the
common inner factor and the descent on outer ribbons, to the uniqueness of the canonical list; the
assembly theorems carry no hypothesis beyond the ribbons themselves.

The proofs in the paper are noncomputational and do not depend on the code here.

## Build

```
lake exe cache get   # fetch the pinned Mathlib build cache (once)
lake build
```

## Result coverage

The Lean names in this table are pinned to the standard footprint by a `#guard_msgs` in
`SkewRibbonAYB/AxiomCheck.lean`, so a `sorry` or a stray axiom entering any dependency
fails the build rather than silently weakening a row here.

Equality of ribbon Schur functions is carried through the unsigned inventory `G`; the two are
identified by `schur_eq_iff_G_eq`, and the headline theorem is also stated directly for the Schur
function.  The `Assembly` theorems take no hypothesis other than the ribbons and their canonical
lists.

| Where | Result | Paper | Lean |
|---|---|---|---|
| §1 Thm 1.1 | Ribbon Schur equivalence and class size | `thm:main` | `Assembly.main_iff_schur`, `Assembly.main_card_schur`; inventory form `Assembly.main_iff_unconditional`, `Assembly.main_card_unconditional` |
| §2 Prop 2.2 | Substitution laws `G_{δ∘ε} = Ψ_ε(G_δ)`, `Ψ_{δ∘ε} = Ψ_ε Ψ_δ`, `Ψ_{ε*} = Ψ_ε` | `prop:substitution` | `G_compCuts`, `Psi_compCuts'`, `Psi_revCuts'`; list forms `Gparts_compose`, `Gparts_compProd_reverseFactors`, `ribbonParts_compProd_reverseFactors` |
| §3 Prop 3.1 | Private period of an equal pair | `prop:private-period` | `privatePeriodHyp`, over `private_period` |
| §4 Thm 4.1 | Common inner factor | `thm:common-inner` | `Assembly.common_inner_unconditional`, over `common_inner` |
| §5 Prop 5.1 | Paired factor lists | `prop:paired-lists` | `Assembly.paired_lists_unconditional`, `pairedListsStatement_of_commonInner`, `paired_lists`, `paired_lists_ribbon` |
| §6 Thm 6.1 | Uniqueness of the canonical list | `thm:canonical-list` | `Assembly.canonical_list_unconditional`, `canonical_list`, `Rib.exists_canonical`, `Rib.canonical_unique` |
| §6 Cor 6.2 | Near-power class bijection | `cor:near-power-class` | `Assembly.near_power_class_unconditional`, `near_power_class` |

## Structural coverage

| Where | Result | Paper | Lean |
|---|---|---|---|
| §2 Lem 2.1 | Cut set of a composition product; associativity and reversal; inner weights | `lem:cut-product`, `eq:cut-product` | `cut_product`, `cut_product_cuts`, `compCuts_assoc'`, `compose_assoc'`, `compose_reverse'`, `revCuts_compCuts'`, `inner_weight_iff`, `inner_weight_unique` |
| §2 eq. (2.1) | Inventory expansion; equality of Schur functions is equality of inventories | `eq:inventory` | `G_eq_sum_orderCount`, `ribbon_eq_sum_orderCount`, `schur_eq_iff_G_eq`, `G_rev`, `ribbon_weight_eq` |
| §3 eq. (3.1) | The proper inverse at the fixed unit | `eq:proper` | `Pmat`, `Qmat`, `Rvec`, `properInverse`, `ribbon_eq_chi` |
| §3 eq. (3.2), (3.3) | Gradient of the bordered determinant; terminal coefficient | `eq:border-gradient`, `eq:terminal` | `deriv_chi_eq_coeff_full`, `terminal_coeff` |
| §3 eq. (3.4) | Product of boundary series | `eq:product` | `product_eq`, `Wvec` |
| §3 eq. (3.5) | Riccati system for the proper inverses | `eq:riccati` | `deriv_Pmat`, `deriv_Qmat`, `deriv_Rvec`, `matrixDerivative_properInverse`, `Qmat_contract` |
| §3 Lem 3.2, eq. (3.6) | Skew-symmetry of `X`, `Y`; polarized associative Yang–Baxter identity, as coefficient sums, generating function and ideal membership | `lem:polarized-readings`, `eq:ayb` | `Qmat_rev_eq`, `Xmat_skew`, `Ymat_skew`, `polarized_readings`, `polarized_readings_ideal`, `aybPolarized_iff_genFun`, `aybGenFun_iff_ideal` |
| §3 eq. (3.7), (3.8) | Class sum; inclusive identity and its tensor reading | `eq:class-sum`, `eq:inclusive` | `class_sum`, `inclusive_B`, `inclusive_deriv_a`, `inclusive_deriv_b`, `tensor_zero`, `tensor_entry` |
| §3 eq. (3.9)–(3.11) | The cyclic and linear identities of the two contrasts; their parity, nonvanishing and disjoint supports | `eq:cyclic`, `eq:linear-slice`, `eq:linear` | `Origin.cyclic_nat`, `Origin.cyclic_identity`, `Origin.ddM_X_entry`, `Origin.ddM_Y_entry`, `Phi_eq_sliceL`, `Origin.linear_nat`, `aybIdentities`, `contrA_odd`, `contrB_odd`, `contrA_ne`, `contrB_ne`, `contr_disj` |
| §3 Lem 3.3 | Subgroup lemma | `lem:subgroup` | `subgroup_lemma`, `subgroup_lemma_sub` |
| §3 eq. (3.12)–(3.14) | Levels, stabilizer splitting, forced level | `eq:level`, `eq:stab-split`, `eq:forced-level` | `SwitchLemma.lev_alt`, `SwitchLemma.split_stab`, `SwitchLemma.exists_cert` |
| §3 eq. (3.15), (3.16) | Transport and edge difference | `eq:transport`, `eq:edge-difference` | `PPFacts.transport`, `PPFacts.edge` |
| §4 Lem 4.2, eq. (4.1) | Coefficient of the original ribbon at a switch.  Stated with the oddness of the switch contrast as a hypothesis, which `common_inner` supplies from equality of the inventories | `lem:excursion-coefficient`, `eq:excursion` | `excursion_coefficient`, `ExcSetting.excursion_core` |
| §4 Lem 4.3, eq. (4.2) | Complementary lengths, base case and step | `lem:complementary-lengths`, `eq:cubic` | `complementary_lengths_base`, `complementary_lengths_step`, `BaseCtx.cubic` |

## Differences from paper

| `§` | `Item` | `Lean declaration` | `Module` | `Description` |
|---|---|---|---|---|
| `§3` | `Lem 3.2` `lem:polarized-readings`, `eq:inclusive` | `inclusive_deriv_a`, `inclusive_deriv_b`, `polar_claim`, `polar_zero`, `lam_double_cancel` | `Polarized` | the paper halves `Q_F + Q_{F*}`; the ring `Λ_ℤ` has no `1/2`, so the identity is stated as `2 ∂_t D = B_t(Σ, D)` and `2 B_t(D_a, D_b) = Φ_F - Φ_H` is proved, then the factor `2` is cancelled in the domain, instead of passing through `Γ_U = (Q_{U*} - Q_U)/2` |
| `§4` | `Lem 4.3` `lem:complementary-lengths` | `IsLeastCommonPeriod` | `ExcursionsLists` | the paper takes `P` as the generator of the translation stabilizer of the word with the multiples of `T` omitted; here `P` is the least element of `{P' : T ∣ P' ∣ p, the word is P'-periodic}`, which coincides, and the minimum is what the base case and the step compare a smaller period against |
| `§4` | `Lem 4.3` `lem:complementary-lengths` | `period_of_block` | `ExcursionsPeriod` | in the induction step the paper argues that the block contains a full period, so a shift by `x` with `P ∤ x` must change a bit; here a shift by `x` fixing the word on the block gives the period `gcd(x, P)`, smaller than `P`, and the base case and the step both end against the minimality of `P` |
| `§6` | `Thm 6.1` `thm:canonical-list` | `Rib.normalize_eq_of_prod_eq`, `Rib.consNorm_merge`, `Rib.canonical_unique` | `CanonicalChains` | the paper joins saturated chains of the divisor lattice by diamond changes; here an induction on the weight of the product compares only the first factors of two lists through the inner weights of their tails, passing to their gcd when incomparable, so distributivity and the diamond lemma are not needed |

## Dependencies

This development depends on the repository-wide `_lean_shared/` tree and on modules copied from
a sibling paper's formalization.  The copies live under `SkewRibbonCoarsenings/` and are used
unchanged; they supply the cut-word algebra of the unsigned inventory and the ribbon Schur
function.

| Component | Used by | Description |
|---|---|---|
| `Shields.Algebra.BigOperators.Finset` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | Sign-reversing involutions defined only off a subpredicate.  Shared library, available to every paper in the repository |
| `Shields.Combinatorics.Young.JacobiTrudi` | reached transitively, through `Shields.Combinatorics.Young.LGVPaths` | The Jacobi–Trudi determinant and the minors of a Toeplitz matrix.  Shared library |
| `Shields.Combinatorics.Young.LGVInvolution` | reached transitively, through `Shields.Combinatorics.Young.LGVTableau` | The Lindström–Gessel–Viennot involution at every number of rows.  Shared library |
| `Shields.Combinatorics.Young.LGVPaths` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | Lattice paths, words and the two-path cancellation.  Shared library |
| `Shields.Combinatorics.Young.LGVSelection` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | Selecting the first crossing of a family of paths.  Shared library |
| `Shields.Combinatorics.Young.LGVTableau` | `SkewRibbonCoarsenings.RibbonSchur`, for the skew Jacobi–Trudi identity over the even alphabet | Families of non-intersecting paths as bounded semistandard skew tableaux.  Shared library |
| `Shields.Combinatorics.Young.SchurPolynomial` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial.Basic` | Schur polynomials from semistandard tableaux.  Shared library |
| `Shields.Combinatorics.Young.SkewCells` | reached transitively, through `Shields.Combinatorics.Young.LGVTableau` | The cells of a skew shape, with its rows and columns as words.  Shared library |
| `Shields.Combinatorics.Young.SkewSchurPolynomial` | reached transitively, through `Shields.Combinatorics.Young.JacobiTrudi` | Skew Schur polynomials and the supersymmetric hook criterion.  Shared library |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Basic` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial` | Skew Young diagrams, skew tableaux and the skew Schur polynomial.  Shared library |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Index` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial` | The hook criterion as a packing rule on a row set.  Shared library |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Super` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial` | Super skew Schur functions and the supersymmetric hook criterion.  Shared library |
| `Shields.LinearAlgebra.Matrix.BlockMono` | reached transitively, through `Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor` | Permutations that split `Fin N` into a monotone block and its complement.  Shared library |
| `Shields.LinearAlgebra.Matrix.CauchyBinet` | reached transitively, through `Shields.LinearAlgebra.Matrix.TotallyNonneg.Basic` | The Cauchy–Binet formula and the discrete Andréief identity.  Shared library |
| `Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor` | reached transitively, through `Shields.LinearAlgebra.Matrix.TotallyNonneg.Reciprocal` | Jacobi's complementary-minor identity.  Shared library |
| `Shields.LinearAlgebra.Matrix.ToeplitzLower` | `MatrixSeries`, for the convolution-to-product correspondence of lower-triangular Toeplitz matrices | Lower-triangular Toeplitz matrices, turning Cauchy convolution into matrix multiplication.  Shared library |
| `Shields.LinearAlgebra.Matrix.TotallyNonneg.Basic` | reached transitively, through `Shields.LinearAlgebra.Matrix.ToeplitzLower` | Matrices all of whose minors are nonnegative.  Shared library |
| `Shields.LinearAlgebra.Matrix.TotallyNonneg.Reciprocal` | `MatrixSeries`, for the reciprocal of a series | The reciprocal of a totally nonnegative power series.  Shared library |
| `SkewRibbonCoarsenings.AlternatingNear` | reached transitively, through `SkewRibbonCoarsenings.OddInvariant` | Alternating near-concatenations and the all-odd invariant.  Copied from the sibling paper [2] |
| `SkewRibbonCoarsenings.CompositionProduct` | reached transitively, through `SkewRibbonCoarsenings.LiteralFactor` | The composition product and its cut set.  Copied from [2] |
| `SkewRibbonCoarsenings.Coordinates` | reached transitively, through `SkewRibbonCoarsenings.LiftIdentity` | Composition coordinates.  Copied from [2] |
| `SkewRibbonCoarsenings.Defs` | reached transitively, through `SkewRibbonCoarsenings.Seam` | Compositions, cut sets and coarsening inventories, with the unsigned inventory `G`.  Copied from [2] |
| `SkewRibbonCoarsenings.DepthCancel` | reached transitively, through `SkewRibbonCoarsenings.Nonlinear` | Fixed-inner composition preserves the first ordinary degree.  Copied from [2] |
| `SkewRibbonCoarsenings.DepthDefs` | reached transitively, through `SkewRibbonCoarsenings.LowOrder` | First distinguishing depth and the cumulative optimum.  Copied from [2] |
| `SkewRibbonCoarsenings.Labels` | reached transitively, through `SkewRibbonCoarsenings.TriangleIdentity` | Labeled counts and the label factor.  Copied from [2] |
| `SkewRibbonCoarsenings.LiftIdentity` | reached transitively, through `SkewRibbonCoarsenings.OddInvariant` | The lift identity, the extraction and the unit witness.  Copied from [2] |
| `SkewRibbonCoarsenings.LiteralFactor` | reached transitively, through `SkewRibbonCoarsenings.Unsigned` | Literal inner factors.  Copied from [2] |
| `SkewRibbonCoarsenings.LowOrder` | reached transitively, through `SkewRibbonCoarsenings.TriangleIdentity` | Low-order balance.  Copied from [2] |
| `SkewRibbonCoarsenings.Nonlinear` | reached transitively, through `SkewRibbonCoarsenings.Unsigned` | Near-squaring is not linear on inventories.  Copied from [2] |
| `SkewRibbonCoarsenings.Normalization` | `OriginTau`, `PrivatePeriodDefs`, for the two-block count of equal ribbons | Normalization of cut words.  Copied from [2] |
| `SkewRibbonCoarsenings.OddInvariant` | reached transitively, through `SkewRibbonCoarsenings.Nonlinear` | The all-odd invariant lifts.  Copied from [2] |
| `SkewRibbonCoarsenings.PartsAndCuts` | reached transitively, through `SkewRibbonCoarsenings.RibbonSchur` | Compositions as lists of parts, and their cut sets.  Copied from [2] |
| `SkewRibbonCoarsenings.RibbonExpansion` | `Cuts`, `MatrixRibbon`, `OriginTau`, `RibbonWeight`, for `ribbon`, `G` and `ribbon_eq_iff` | The ribbon expansion and ribbon equality.  Copied from [2] |
| `SkewRibbonCoarsenings.RibbonSchur` | reached transitively, through `SkewRibbonCoarsenings.RibbonExpansion` | The ribbon Schur function, defined independently of the coarsening polynomial.  Copied from [2] |
| `SkewRibbonCoarsenings.Seam` | reached transitively, through `SkewRibbonCoarsenings.PartsAndCuts` | The seam identity.  Copied from [2] |
| `SkewRibbonCoarsenings.Setting` | reached transitively, through `SkewRibbonCoarsenings.TriangleIdentity` | The normalized setting and the support-separation statement.  Copied from [2] |
| `SkewRibbonCoarsenings.TriangleIdentity` | reached transitively, through `SkewRibbonCoarsenings.Normalization` | The triangle identity.  Copied from [2] |
| `SkewRibbonCoarsenings.Unsigned` | `Cuts`, for `Psi_G`, `Psi_compCuts` and `Psi_revCuts` | Unsigned composition as substitution.  Copied from [2] |

## License

Code is made available under the MIT license (see `LICENSE.txt`).  This directory is also
subject to the patent and trademark terms in the `LICENSE.txt` at the root of the repository.

## References

1. L. J. Billera, H. Thomas and S. van Willigenburg, *Decomposable compositions, symmetric
   quasisymmetric functions and equality of ribbon Schur functions*, Advances in Mathematics
   **204** (2006), 204–240. [doi:10.1016/j.aim.2005.05.014](https://doi.org/10.1016/j.aim.2005.05.014)
2. J. Shields, *Short coarsenings determine ribbon Schur equivalence*, preprint, 2026.
   [doi:10.5281/zenodo.23644543](https://doi.org/10.5281/zenodo.23644543)

Refer to the paper for references.
