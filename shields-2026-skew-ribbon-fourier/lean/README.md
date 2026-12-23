# Lean 4 formalization — A Fourier proof of ribbon Schur equivalence

Formalizes `shields-2026-skew-ribbon-fourier.tex` against Mathlib
(`leanprover/lean4:v4.34.1`, namespace `SkewRibbonFourier`).  **No `sorry` and no project axiom
anywhere in the tree.**  `SkewRibbonFourier/AxiomCheck.lean` guards the headline results
against the `#print axioms` footprint `[propext, Classical.choice, Quot.sound]`.

The paper reproves the classification of ribbon Schur equivalence of Billera, Thomas and van
Willigenburg [1]: two ribbons have the same Schur function exactly when their canonical factor
lists agree in order up to independent reversals.  A ribbon with `r` nonpalindromic canonical
factors has exactly `2^r` ribbons in its class up to translation.  For Schur-equal ribbons
unrelated by translation or a half-turn, the Fourier argument locates the differing cuts
after a possible turn.  The column and grid arguments then recover a common nonpalindromic
inner factor.  The proofs in the paper are noncomputational and do not depend on the code here.

## Build

```
lake exe cache get   # fetch the pinned Mathlib build cache (once)
lake build
```

## Result coverage

> **Work in progress.**  All proofs in the paper are unconditional and noncomputational.  A row
> marked **⚠️ Partial** below reflects the state of the Lean formalization, not of the paper.

Equality of ribbon Schur functions is carried through the unsigned inventory `G`; the
classification is also stated directly for the Schur function.

| Where | Result | Paper | Lean | Status |
|---|---|---|---|---|
| §1 Thm 1.1 | Unique canonical list, equality of Schur functions by reversals of corresponding factors, class size `2^r` | `thm:classification` | `Assembly.classification_iff`, `Assembly.classification_card`; inventory form `Assembly.main_iff_inventory`, `Assembly.main_card_inventory`; existence and uniqueness of the canonical list `canonical_list` | ✅ Full |
| §1 Thm 1.2 | Common inner factor with nonpalindromic `δ, ζ, ε` of weight at least three and less than the weight | `thm:common-inner` | `Grid.common_inner_fourier_unconditional`; without the nonpalindromic clauses `Assembly.commonInner`; second proof `common_inner_nonpal` | ✅ Full |
| §2 Prop 2.1 | Substitution `Ψ_ε`: `G_{δ∘ε} = Ψ_ε(G_δ)`, `Ψ_{δ∘ε} = Ψ_ε Ψ_δ`, `Ψ_{ε*} = Ψ_ε`, and reversal of factors preserving the Schur function | `prop:substitution` | `G_compCuts`, `Psi_compCuts'`, `Psi_revCuts'` | ✅ Full |
| §2 Prop 2.3 | Under two-part equality the Fourier supports of the cut differences are unions of packets, disjoint exactly when the folded three-part gap counts agree.  If the three-part inventories also agree and `β ∉ {α, α*}`, both supports are nonempty and disjoint. | `prop:spectral-support` | `spectral_support`, `spectral_support_iff`, `spectral_support_packets`, `spectral_support_nonempty_disjoint`, `gapCount3_add`, `spectralData_of_eqThroughThree` | ✅ Full |
| §3 Prop 3.3, §3 eq. (3.4) | If the two- and three-part inventories agree and `β ∉ {α, α*}`, then after at most one half-turn `N = dm` with `d, m ≥ 3`.  Off `dℤ`, `a` vanishes and `b` agrees with a nonzero odd function of least period `d`. | `prop:orientation`, `eq:orientation` | `orientation`, `orientation_of_eqThroughThree`, `orientation_of_G_eq`; non-vacuity `oriented_example` | ✅ Full |
| §3 Prop 3.3 | A weight `N` admits a pair of ribbons distinct up to translation and half-turn that agree through three parts exactly when `N = dm` with `d, m ≥ 3`.  The same weights admit such a pair with equal Schur functions. | Corollary after `prop:orientation` | `orientation_of_eqThroughThree` (necessity), `converse_inventory`, `spectralData_converse_pair` (two ribbons of equal inventory, neither equal nor reversed) | ✅ Full |
| §4 Prop 4.2, §4 eq. (4.4) | The columns at nonzero residues modulo `d` have cyclic period `p`.  Their least simultaneous cyclic period `L` divides `p`, and `R_i = 0` for `1 ≤ i ≤ m - L` with `L ∤ i`. | `prop:column-period`, `eq:cutoff` | `Grid.prop_column_period`, `Grid.column_period` | ✅ Full |
| §6 Prop 6.1 | Product presentations of Schur-equal ribbons with corresponding factors equal or reversed | `prop:presentations` | `Assembly.paired_lists` (cut-set form), `pairedListsStatement_of_commonInner` | ✅ Full |

## Structural coverage

| Where | Result | Paper | Lean | Status |
|---|---|---|---|---|
| §2 eq. (2.1) | Cut set of a composition product, associativity and reversal | `eq:cuts` | `compCuts`, `literal_factor_iff`, `compCuts_assoc'`, `revCuts_compCuts'` | ✅ Full |
| §2 eq. (2.2) | Equal two-part inventories give `c_i + c_{-i} = f_i + f_{-i}` | `eq:pairs` | `twoBlockEq_of_eqThroughThree`, `pairs_of_G_eq` | ✅ Full |
| §2 eq. (2.3) | Prefix series `U_α` determined by the slot equations | `eq:slots` | `Grid.bdry`, `Grid.rowSeries` | ✅ Full |
| §2 Lem 2.2, §2 eq. (2.4) | Marked-gap identity `U_α U_{α*} = U_β U_{β*}` | `lem:marked-gap`, `eq:marked` | `Grid.marked_of_G_eq`, `Grid.MarkedIdentity` | ✅ Full |
| §2 eq. (2.5) | Path identity `Φ_α Φ_{α*} = Φ_β Φ_{β*}` as polynomials, the coefficient at `N - 1 + s`, and equal multisets of vertical displacements at each separation | `eq:homometry` | `homometry`, `path_product_coeff`, `displacements_eq` | ✅ Full |
| §3 eq. (3.1) | Under two-part equality, the weighted three-part counts satisfy `W_f − W_c = ∑ μ_λ Δ_λ²`. | `eq:discrepancy` | `discrepancy_identity`, `xyWeight3_eq_iff`, `xyWeight3_eq_coeff`, `mem_threePartitions` | ✅ Full |
| §3 Lem 3.1, §3 eq. (3.2), §3 eq. (3.3) | Closure of the supports and constancy of the amplitudes along edges; the scalar identity and the sum of squares | `lem:energy`, `eq:scalar`, `eq:energy` | `spectral_hyp`, `energy_closure`, `scalar_int`, `scalar_sin`, `sineAmp_inversion` | ✅ Full |
| §3 Lem 3.2 | The subgroup generated by one support has order a proper divisor of the largest order | `lem:conductor` | `conductor`, `Conductor.order_dvd`; non-vacuity `conductorHyp_nine` | ✅ Full |
| §3 Ex 3.4 | Weight 15: agreement through three parts without a common proper inner factor.  Weight 45: Schur-equal products with inner weight 15 and reflected difference of least period five, but no inner weight five. | `ex:period` | Weight 15: `period_eqThroughThree`, `period_fe`, `period_support_a`, `period_b`, `period_not_inner_three`, `period_not_inner_five`, `spectralData_example`, `oriented_example`.  Weight 45: `period45_schur`, `period45_support_a`, `period45_b`, `period45_least`, `period45_not_inner_five`. | ✅ Full |
| §4 eq. (4.1) | The ratio `R = V_1/V_2 = V_3/V_4` of the row series | `eq:ratio` | `Grid.ratio`, `Grid.ratio_eq`, `Grid.Rcoef_spec`, `Grid.S_supported` | ✅ Full |
| §4 Lem 4.1, §4 eq. (4.2), §4 eq. (4.3) | Column comparison for neutral and active residues: the four-word relation and the cross identity | `lem:column-comparison`, `eq:four`, `eq:cross` | `Grid.column_diff_constant`, `Grid.diff_const_of_neutral`, `Grid.diff_zero_of_active`, `Grid.four_K`, `Grid.cross_K`, `Grid.active_K` | ✅ Full |
| §4 eq. (4.4), §4 eq. (4.5) | Cutoff of the supported rows and the first diagonal of the commutator | `eq:cutoff`, `eq:first-diagonal` | `Grid.column_period` (cutoff), `Grid.first_diagonal`, `Grid.first_diagonal_K`, `Grid.pmat_comm_pmat` | ✅ Full |
| §5 eq. (5.1), §5 eq. (5.2) | The divisors `T_n` and the stable value `T` | `eq:divisors`, `eq:stable` | `Grid.Tseq`, `Grid.exists_stable_chain` | ✅ Full |
| §5 Lem 5.1, §5 eq. (5.3) | For supported `i < m − T` and `0 < j < m − i` with `T ∤ j`, the bits at `dj` and `d(j+i)` agree.  The allowed entries of the row series are independent.  The common bits at `dj` for `T ∤ j` have cyclic period `T` in `j`. | `lem:grid`, `eq:coarse` | `Grid.lem_grid`, `Grid.row_grid_lemma`, `Grid.algebraicIndependent_entry`, `Grid.grid_period_T_abs` | ✅ Full |
| §6 Lem 6.2 | Each ribbon has exactly one canonical list | `lem:canonical` | `canonical_list`, `Rib.canonical_unique`, `Rib.exists_canonical` | ✅ Full |

## Differences from paper

| Where | Item | Lean declaration | Module | Description |
|---|---|---|---|---|
| §1 Thm 1.2 | `thm:common-inner` | `common_inner_nonpal` | `Nonpalindromic` | a second proof, by the mixed derivatives of the boundary series (the copied clock modules) in place of the column comparison; kept alongside `Grid.common_inner_fourier_unconditional`, which follows the paper |
| §2 Prop 2.3 | `prop:spectral-support` | `spectralData_of_eqThroughThree`, `corr_of_fe`, `sinTr_ne_zero_iff_of_addOrderOf_eq`, `sineAmp_mul_eq_zero_iff_corr` | `Counting`, `Spectrum`, `SpectralSupport` | the polarized correlation comes from the functional equation of the three-part inventories, not from the folded gap-count identity (proved separately as `gapCount3_add`); packets use the minimal polynomial of a primitive root of unity, not the prime-by-prime Galois argument |
| §3 Prop 3.3 | `prop:orientation` | `Orientation.offGrid`, `Orientation.descent` | `Orientation` | the function `b̃` is defined in the time domain from `b` off `dℤ`, so integrality is immediate; the paper takes the inverse transform of the retained amplitude |
| §5 Lem 5.1 | `lem:grid` | `algebraicIndependent_entry` | `Grid.RowSeries` | the independence of the allowed entries is shown inside the coefficient ring by a left inverse of the entries, not by an invertible polynomial change of variables |
| §6 Lem 6.2 | `lem:canonical` | `Rib.normEq_all`, `Rib.normalize_eq_of_prod_eq`, `Rib.canonical_unique` | `SkewRibbonAYB.CanonicalChains`, `SkewRibbonAYB.Canonical` | The paper connects saturated chains by diamond changes.  Lean inducts on the weight, comparing the two tail weights for equality, divisibility or incomparability to prove that normalization gives the same list. |

## Dependencies

The development depends on the repository-wide `_lean_shared/` tree and on modules copied from the
formalizations of [2] and [3].  The copies live under `SkewRibbonCoarsenings/`, `SkewRibbonAYB/`
and `SkewRibbonClock/` and are used unchanged; they supply the cut-word algebra of the unsigned
inventory, the ribbon Schur function, the boundary series, the descent, the canonical lists and the
shared-inner lemmas the closing argument ends in.  Their `-- TODO-COPIED` lines name the sources.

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
| `SkewRibbonAYB.Canonical` | `Assembly` | Uniqueness of the canonical list and the class size.  Copied from [2] |
| `SkewRibbonAYB.CanonicalChains` | reached transitively, through `SkewRibbonAYB.Canonical` | Uniqueness of the canonical list.  Copied from [2] |
| `SkewRibbonAYB.CanonicalDefs` | reached transitively, through `SkewRibbonAYB.CanonicalExist` | Canonical factor lists.  Copied from [2] |
| `SkewRibbonAYB.CanonicalExist` | reached transitively, through `SkewRibbonAYB.CanonicalLattice` | Existence of the canonical list.  Copied from [2] |
| `SkewRibbonAYB.CanonicalLattice` | reached transitively, through `SkewRibbonAYB.CanonicalChains` | Divisor lattice of inner weights.  Copied from [2] |
| `SkewRibbonAYB.Cuts` | reached transitively, through `SkewRibbonAYB.Descent` | Composition cut formula, associativity, reversal and the substitution laws.  Copied from [2] |
| `SkewRibbonAYB.Descent` | reached transitively, through `SkewRibbonAYB.CanonicalDefs` | Descent from a common inner factor to paired factor lists.  Copied from [2] |
| `SkewRibbonAYB.MatrixBorder` | reached transitively, through `SkewRibbonAYB.MatrixRibbon` | Bordered determinant and its gradient.  Copied from [2] |
| `SkewRibbonAYB.MatrixProper` | reached transitively, through `SkewRibbonAYB.MatrixRiccati` | Proper inverse and the boundary series `R` and `L`.  Copied from [2] |
| `SkewRibbonAYB.MatrixRibbon` | reached transitively, through `SkewRibbonClock.Bridge.Boundary` | Ribbon Schur function as the bordered determinant; product of boundary series.  Copied from [2] |
| `SkewRibbonAYB.MatrixRiccati` | reached transitively, through `SkewRibbonAYB.MatrixBorder` | Riccati system of the proper inverses.  Copied from [2] |
| `SkewRibbonAYB.MatrixSeries` | reached transitively, through `SkewRibbonAYB.MatrixProper` | Toeplitz series layer of the boundary series.  Copied from [2] |
| `SkewRibbonAYB.RibbonWeight` | `Assembly` | Weight of equal ribbon Schur functions.  Copied from [2] |
| `SkewRibbonAYB.Riccati` | reached transitively, through `SkewRibbonAYB.MatrixSeries` | Derivatives of proper inverses.  Copied from [2] |
| `SkewRibbonClock.Bridge.Boundary` | `Grid.MarkedSeries` | The boundary series as the solution of a triangular system.  Copied from [3] |
| `SkewRibbonClock.Bridge.Eval` | reached transitively, through `SkewRibbonClock.Bridge.Series` | Evaluating the boundary series in the coordinates `v_i`.  Copied from [3] |
| `SkewRibbonClock.Bridge.Series` | reached transitively, through `SkewRibbonClock.CommonInner` | From equal Schur functions to the consistent recurrences.  Copied from [3] |
| `SkewRibbonClock.CommonInner` | `Nonpalindromic` | The common inner factor.  Copied from [3] |
| `SkewRibbonClock.Core.DescentStruct` | reached transitively, through `SkewRibbonClock.CommonInner` | The structure of the common inner factor.  Copied from [3] |
| `SkewRibbonClock.Core.FirstPeriod` | reached transitively, through `SkewRibbonClock.Core.Repetition` | The first partial period.  Copied from [3] |
| `SkewRibbonClock.Core.Mcoef` | reached transitively, through `SkewRibbonClock.Core.Mixed` | Calculus of mixed coefficients.  Copied from [3] |
| `SkewRibbonClock.Core.Mixed` | reached transitively, through `SkewRibbonClock.Core.Propagation` | The mixed recurrence.  Copied from [3] |
| `SkewRibbonClock.Core.Profile` | reached transitively, through `SkewRibbonClock.Core.Mixed` | The profile of an equal pair.  Copied from [3] |
| `SkewRibbonClock.Core.ProfileExists` | reached transitively, through `SkewRibbonClock.Core.DescentStruct` | Existence of the profile.  Copied from [3] |
| `SkewRibbonClock.Core.Propagation` | reached transitively, through `SkewRibbonClock.Core.FirstPeriod` | Propagation on a finite interval.  Copied from [3] |
| `SkewRibbonClock.Core.Repetition` | reached transitively, through `SkewRibbonClock.Core.DescentStruct` | Repetition of the internal steps.  Copied from [3] |
| `SkewRibbonClock.Core.RepetitionConds` | reached transitively, through `SkewRibbonClock.Core.Repetition` | The hypotheses of propagation for the descent list.  Copied from [3] |
| `SkewRibbonClock.Core.RepetitionDescent` | reached transitively, through `SkewRibbonClock.Core.RepetitionConds` | The descent list of the repetition argument.  Copied from [3] |
| `SkewRibbonClock.Core.RepetitionLayer` | reached transitively, through `SkewRibbonClock.Core.RepetitionDescent` | One layer of the descent in the repetition argument.  Copied from [3] |
| `SkewRibbonClock.Core.RepetitionPeriod` | reached transitively, through `SkewRibbonClock.Core.RepetitionLayer` | Translations preserving a sign word off a subgroup.  Copied from [3] |
| `SkewRibbonClock.Core.Setting` | reached transitively, through `SkewRibbonClock.Bridge.Eval` | Sign words, the boundary recurrences and mixed coefficients.  Copied from [3] |
| `SkewRibbonClock.Core.SignedSupport` | reached transitively, through `SkewRibbonClock.Core.Support` | Signed sum-closed pairs generate a proper subgroup.  Copied from [3] |
| `SkewRibbonClock.Core.Support` | reached transitively, through `SkewRibbonClock.Core.ProfileExists` | Signs of the two differences.  Copied from [3] |
| `SkewRibbonClock.Core.ZModSubgroup` | reached transitively, through `SkewRibbonClock.Core.Support` | Subgroups of `ℤ/N` and of subgroups.  Copied from [3] |
| `SkewRibbonClock.PairedLists` | `Assembly` | Paired factor lists from the common inner factor.  Copied from [3] |
| `SkewRibbonCoarsenings.AlternatingNear` | reached transitively, through `SkewRibbonCoarsenings.OddInvariant` | Alternating near-concatenations and the all-odd invariant.  Copied from the sibling paper [2] |
| `SkewRibbonCoarsenings.CompositionProduct` | reached transitively, through `SkewRibbonCoarsenings.LiteralFactor` | The composition product and its cut set.  Copied from [2] |
| `SkewRibbonCoarsenings.Coordinates` | reached transitively, through `SkewRibbonCoarsenings.LiftIdentity` | Composition coordinates.  Copied from [2] |
| `SkewRibbonCoarsenings.Defs` | reached transitively, through `SkewRibbonClock.Core.Setting` | Compositions, cut sets and coarsening inventories, with the unsigned inventory `G`.  Copied from [2] |
| `SkewRibbonCoarsenings.DepthCancel` | reached transitively, through `SkewRibbonClock.CommonInner` | Fixed-inner composition preserves the first ordinary degree.  Copied from [2] |
| `SkewRibbonCoarsenings.DepthDefs` | `Counting` | First distinguishing depth and the cumulative optimum.  Copied from [2] |
| `SkewRibbonCoarsenings.Labels` | reached transitively, through `SkewRibbonCoarsenings.TriangleIdentity` | Labeled counts and the label factor.  Copied from [2] |
| `SkewRibbonCoarsenings.LiftIdentity` | reached transitively, through `SkewRibbonCoarsenings.DepthDefs` | The lift identity, the extraction and the unit witness.  Copied from [2] |
| `SkewRibbonCoarsenings.LiteralFactor` | reached transitively, through `SkewRibbonClock.Core.DescentStruct` | Literal inner factors.  Copied from [2] |
| `SkewRibbonCoarsenings.LowOrder` | reached transitively, through `SkewRibbonCoarsenings.DepthDefs` | Low-order balance.  Copied from [2] |
| `SkewRibbonCoarsenings.Nonlinear` | reached transitively, through `SkewRibbonCoarsenings.DepthCancel` | Near-squaring is not linear on inventories.  Copied from [2] |
| `SkewRibbonCoarsenings.OddInvariant` | reached transitively, through `SkewRibbonCoarsenings.LiftIdentity` | The all-odd invariant lifts.  Copied from [2] |
| `SkewRibbonCoarsenings.PartsAndCuts` | reached transitively, through `SkewRibbonCoarsenings.CompositionProduct` | Compositions as lists of parts, and their cut sets.  Copied from [2] |
| `SkewRibbonCoarsenings.RibbonExpansion` | `Period` | The ribbon expansion and ribbon equality.  Copied from [2] |
| `SkewRibbonCoarsenings.RibbonSchur` | reached transitively, through `SkewRibbonCoarsenings.RibbonExpansion` | The ribbon Schur function, defined independently of the coarsening polynomial.  Copied from [2] |
| `SkewRibbonCoarsenings.Seam` | `Counting` | The seam identity.  Copied from [2] |
| `SkewRibbonCoarsenings.Setting` | reached transitively, through `SkewRibbonCoarsenings.TriangleIdentity` | The normalized setting and the support-separation statement.  Copied from [2] |
| `SkewRibbonCoarsenings.TriangleIdentity` | `Setting` | The triangle identity.  Copied from [2] |
| `SkewRibbonCoarsenings.Unsigned` | `Counting` | Unsigned composition as substitution.  Copied from [2] |

## License

Code is made available under the MIT license (see `LICENSE.txt`).  This directory is also
subject to the patent and trademark terms in the `LICENSE.txt` at the root of the repository.

## References

1. L. J. Billera, H. Thomas and S. van Willigenburg, *Decomposable compositions, symmetric
   quasisymmetric functions and equality of ribbon Schur functions*, Advances in Mathematics
   **204** (2006), 204–240. [doi:10.1016/j.aim.2005.05.014](https://doi.org/10.1016/j.aim.2005.05.014)
2. J. Shields, *A common-factor proof of ribbon Schur equivalence*, preprint, 2026.
   [doi:10.5281/zenodo.24838091](https://doi.org/10.5281/zenodo.24838091)
3. J. Shields, *A proof of ribbon Schur equivalence by mixed derivatives*, preprint, 2026.
   [doi:10.5281/zenodo.25154711](https://doi.org/10.5281/zenodo.25154711)

Refer to the paper for references.
