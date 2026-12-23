# Lean 4 formalization — Gap positions in coarsenings of Schur-equivalent ribbons

Formalizes `shields-2026-skew-ribbon-cuts.tex` against Mathlib
(`leanprover/lean4:v4.34.1`, namespace `SkewRibbonCuts`).  **No `sorry` and no project axiom
anywhere in the tree.**  Every guarded result reports `[propext, Classical.choice, Quot.sound]`
under `#print axioms`.

The paper determines the finest coherent partitions of gap starts for two Schur-equivalent
ribbons. A single bijection preserves the length and start class of every gap. Prefix exchanges
and insertions recover a common inner factor and give the classification of Billera, Thomas and
van Willigenburg [1]. Independent factor reversals lift to commuting involutions on coarsenings.
The proofs in the paper are noncomputational and do not depend on the code here.

## Build

```
lake exe cache get   # fetch the pinned Mathlib build cache (once)
lake build
```

## Result coverage

The headline results are pinned to the standard footprint by `#guard_msgs` in
`SkewRibbonCuts/AxiomCheck.lean`.  Equality of ribbon Schur functions is carried through the
unsigned inventory `G` (`SkewRibbonAYB.schur_eq_iff_G_eq`); a ribbon is its
cut set `P ⊆ {1, …, n - 1}`, a coarsening is a subset `T ⊆ P`, and a gap is `IsGap n T a j`.

| Where | Result | Paper | Lean | Status |
|---|---|---|---|---|
| §1 Thm 1.2 | Positions of gaps: the components of the graphs `H_t` form the unique finest coherent balanced family; at `t = n - 1` the classes are the residues modulo `D(P, Q)`, and every common inner weight divides `D(P, Q)`; a bijection of coarsenings preserves the length and the class of the start of every gap | `thm:positions` | `finest_partition_coherent`, `finest_balanced`, `finest_le`; `finest_residues`, `commonInner_dvd`; `positions_bijection` | ✅ Full |
| §1 Thm 1.3 | The first asymmetric step selects the reading; the greatest common inner weight is the weight of the common factor, and all three factors are nonpalindromic and strictly smaller | `thm:common-inner` | `geometric_modulus`, `common_inner_full`, `Assembly.common_inner_cuts`; non-vacuity `Examples.ci_instance`, `Examples.ci_witness` | ✅ Full |
| §3 Cor 3.1 | A divisor `h` of `n` divides `D(P, Q)` exactly when it divides every birth below `n - h` and exactly when the contexts at the multiples of `h` agree | `cor:short-test` | `short_test` | ✅ Full |
| §4 Prop 4.2 | Lifting criterion: four equivalent conditions on the sampled windows; the greatest common inner weight is `d D(P, Q)`, the outers have equal Schur functions | `prop:lift` | `lift_equivalent`, `commonInnerWeight_lift`, `lift_outers` | ✅ Full |
| §5 Prop 5.4 | At a first birth moving a decoration, a three-part `B` gives a difference of absolute value one or two, with at most `3 + ⌊log₂(n - 1)⌋` parts; the four conditions of `prop:lift` are then equivalent to `s_F = s_G` | `prop:obstruction` | `obstruction_fitted`; `obstruction`, `lift_iff_inventory`; `two_pow_card_le`, `birthData_sums_nodup`, `not_column_const`; non-vacuity `Examples.obs_hypotheses`, `Examples.obs_obstruction`, `Examples.obs_fitted` | ✅ Full |
| §6 Thm 6.1 | Unique canonical list; Schur equality by reversals of corresponding factors; class size `2^r` | `thm:classification` | `SkewRibbonAYB.Assembly.canonical_list_unconditional` (unique canonical list); `Assembly.classification_iff`, `Assembly.classification_card`; inventory forms `Assembly.main_iff_inventory`, `Assembly.main_card_inventory`; `Assembly.paired_lists` | ✅ Full |
| §6 Prop 6.2 | Births of the pair and the common weight from the innermost differing canonical entries | `prop:layer` | `layer_canonical`, `layer_abstract` | ✅ Full |
| §7 Thm 7.1 | Commuting involutions on the disjoint unions of orders and marked orders, preserving the finest classes between each pair | `thm:action` | `cube_class`, `commuting_reversals`, `action_system`, `sigma_involutive`, `sigma_comm`, `sigma_gaps`, `sigma_classes`, `chain_classes`; non-vacuity `ActionExample.K3_witness`, `ActionExample.K34_witness` | ✅ Full |

## Structural coverage

| Where | Result | Paper | Lean | Status |
|---|---|---|---|---|
| §1 Ex 1.1 | The half-turns `101111`, `111101`: births `2` and `5`, the parity classes of `H_3`, the move of the four, and the image `(2,1,4)` | `ex:turn` | `Examples.turn_halfturns`, `Examples.turn_reversal`, `Examples.turn_reversal_141`, `Examples.turn_births`, `Examples.turn_H3`, `Examples.turn_H5_H6_connected`, `Examples.turn_image_214` | ✅ Full |
| §1 eq. (1.1) | Coherence of the partitions of the starts | `eq:clip` | `CoherentThrough`, `IsPartitionThrough`, `finest_coherent`, `finest_partition` | ✅ Full |
| §2 Lem 2.1 | Equal Schur functions are equal inventories | `lem:inventory` | `SkewRibbonAYB.schur_eq_iff_G_eq` (copied from [2]) | ✅ Full |
| §2 eq. (2.1) | The marked-block formula: the marked coarsenings with a given exterior are the pairs of prefixes on `P` and `P*` | `eq:marked` | `markedPoly_eq`, `markedPoly_sum_coeff`, `ctxPoly_univ_eq` | ✅ Full |
| §2.1 | The births, the graphs `H_t`, reflection and translation, the component property of the births, and that every switch is joined to 0 | `subsec:graphs` | `births`, `finest`, `reach_reflect`, `reach_shift`, `hcp_births`, `switch_reach` | ✅ Full |
| §2 Lem 2.2 | The exchange of prefixes preserves the component of the first weight | `lem:exchange` | `Exchange.exchange`, `Exchange.go_spec`, `Exchange.exchange_component`, `exchange_abstract`, `exchange_births` | ✅ Full |
| §2 eq. (2.2) | The exterior `M_t` and the sign `ε_t` of a birth | `eq:birth` | `birthData`, `birthData_eps` | ✅ Full |
| §2 Lem 2.3 | The partial matching leaves one pair on either side, with opposite signed discrepancies at the endpoints | `lem:unit` | `Exchange.exceptional_pairs`, `Exchange.pair_count`, `unit_discrepancy`, `birth_not_reach`, `birthData_reach`, `reach_births_cases`, `two_pow_card_le`, `birthData_sums_nodup` | ✅ Full |
| §2 eq. (2.3) | Contexts minus pairs: `C_P(K) - C_Q(K) = J_P(K) - J_Q(K)` | `eq:bridge` | `bridge`, `ctx_balanced`, `finest_balanced'` | ✅ Full |
| §2 | Testing the parity of the count in the class of zero at each birth suffices at every horizon | after `eq:bridge` | `BirthParity`, `balanced_iff_parity` | ✅ Full |
| §2 eq. (2.4) | Invariance of the births under turning both ribbons | `eq:reflection` | `births_reflect`, `births_comm` | ✅ Full |
| §2 Lem 2.4 | The return map preserves components; the exceptional path gives the two unmatched contexts with their signed components | `lem:buffer` | `Exchange.recursiveBuffer`, `Exchange.punctured_buffer`, `Buffer.buffer_bijection`, `Buffer.buffer_birth` | ✅ Full |
| §2 eq. (2.5) | Invertible triple step and termination at the empty spare | `eq:buffer` | `Exchange.tripleStep`, `Exchange.step_reach`, `Exchange.close_buffer`, `ReturnPath.boundary`, `ReturnPath.one_crossing` | ✅ Full |
| §3 eq. (3.1) | `P_i + P_{n-i} = Q_i + Q_{n-i}` | `eq:reflected-sums` | `refl_sum` | ✅ Full |
| §3 | Inventory descent, dilation at divisors of the modulus and the truncated residue copies | after `cor:short-test` | `sample_inventory`, `births_sample_of_dvd`, `finest_residue_copy` | ✅ Full |
| §4 Lem 4.1 | The odd profile word of least period `d ≥ 2p + 1` | `lem:fold`, `eq:profile` | `fold_statement`; `foldCore` | ✅ Full |
| §4 eq. (4.2) | The fold relation `τ_i = -τ_j` | `eq:fold` | `foldRelation` | ✅ Full |
| §4 eq. (4.3) | The window attached to a sampled gap | `eq:window` | `windowFam`, `windowX`, `windowY` | — |
| §4 Ex 4.3 | Spacing 3 gives the full inner weight 3; spacing 6 has a connected terminal graph but fails the criterion | `ex:pitch` | `Examples.pitch_inventories`, `Examples.pitch_switches`, `Examples.pitch_spacing3_births`, `Examples.pitch_inner_weight`, `Examples.pitch_spacing6`, `Examples.pitch_lift_fails_spacing6`, `Examples.pitch_colors_spacing6`, `Examples.pitch_hasProfile3` | ✅ Full |
| §4 Ex 4.4 | The exchange preserves all fitting clips at smaller totals; equal restrictions can have different starts | `ex:clips` | `window_coherent`, `exchange_clips`, `Examples.clips_lift`, `Examples.clips_windows` | ✅ Full |
| §4 Fig 1 | The two restrictions of `ex:clips` | `fig:clips` | `Examples.clips_windows` | — |
| §5 Lem 5.1, eq. (5.1) | Insertion into a marked gap: the whole-ribbon count difference is `ε_t (I_Y(B) - I_X(B))` | `lem:insertion`, `eq:insertion` | `insertion`; `collapse_count`, `mult_grid` | ✅ Full |
| §5 Ex 5.2 | Ribbons with equal windows but unequal whole counts at `{2, 2, 5, 6}` | `ex:seat` | `Examples.seat_counts`, `Examples.seat_not_equivalent`, `Examples.seat_interleavings`, `Examples.seat_samples`, `Examples.seat_insertion` | ✅ Full |
| §5 Fig 2 | The missing cut of `ex:seat` | `fig:insertion` | `Examples.seat_insertion` | — |
| §5 eq. (5.2) | The windows differ by the odd word at a colored residue | `eq:contacts` | `WinData` | ✅ Full |
| §5 Lem 5.3, eq. (5.3) | Either a three-part multiset gives a count difference of absolute value one or two, or the window difference is constant on the residues | `lem:contacts`, `eq:fitted` | `contacts`, `window_contacts`, `class_A_fitted` | ✅ Full |
| §5 Lem 5.5 | Recursive transport on retained joins and the smaller sampled bijection in the insertion comparison | `lem:ordinary` | `Runs.ordinary`, `Runs.lift_runs`, `Runs.fiber_count`, `Assembly.ordinary_bijection`, `Exchange.encode_bijective`, `Exchange.ordinal`, `Exchange.sampled_buffer` | ✅ Full |
| §6 eq. (6.1) | `𝒜(F, G) = e 𝒜(K, K*)` | `eq:layer` | `layer_canonical`, `births_sample` | ✅ Full |
| §7 | A coherent family is balanced exactly when the joint inventories of lengths and start classes agree; the specified image extends to a bijection | after `thm:positions`(iii), `ex:turn` | `balanced_iff_joint`, `Examples.prescribed_turn` | ✅ Full |
| §7 | Trees of runs, the local near-power bijections, and the lifted path of a leaf | `thm:action` | `Runs.treeEquiv`, `node_maps`, `node_births`, `leaf_transport`, `Runs.tree_commutes` | ✅ Full |

## Differences from paper

| `§` | `Item` | `Lean declaration` | `Module` | `Description` |
|---|---|---|---|---|
| `§1` | `Thm 1.2(ii)` `thm:positions` | `finest_residues` | `Positions`, `Residues` | the least modulus connecting every residue is taken over all divisors of `n`, not only the divisors of the gcd of the switches, and the bound `3g ≤ n` is not used |
| `§1` | `Thm 1.2(iii)` `thm:positions` | `positions_bijection` | `Positions`, `Transport` | the bijection comes from equal counts of coarsenings by multiset of labeled gaps, proved by a weighted exchange and an induction on the label degree, instead of the three-prefix exchange with named occurrences and an alternating-path argument |
| `§2` | `Lem 2.2` `lem:exchange` | `exchange_births` | `Exchange`, `ExchangeW` | the weighted identity uses induction on remaining weight; `RecursiveExchange` separately constructs the list bijection |
| `§2` | `Lem 2.3` `lem:unit` | `unit_discrepancy` | `Unit`, `UnitMark` | the coefficient at `M_t` is taken as a derivative in the new part, summed over the weight of the tail; distinctness of the subset sums of `M_t` is not used, and is proved separately as `birthData_sums_nodup` |
| `§2` | `Lem 2.4` `lem:buffer` | `Buffer.buffer_bijection`, `Buffer.buffer_birth` | `Buffer` | the cut-set proofs use class counts; `RecursiveBuffer` and `PuncturedBuffer` give the three-prefix constructions on lists |
| `§5` | `Lem 5.3` `lem:contacts` | `class_A_fitted` | `ContactsWindow` | explicit integer formulas for the counts of the six orders of the three inserted lengths replace the bijections between the middle families |
| `§5` | `Lem 5.5` `lem:ordinary` | `Assembly.ordinary_bijection` | `Assembly`, `Ordinary`, `RunFibers` | after recursion on the outer order, equal refinement counts replace ordinal movement of equal runs |
| `§7` | `Thm 7.1` `thm:action` | `action_system` | `Action`, `ActionGlue`, `ClassAction` | the simultaneous class and occurrence guarantees use nested label counts; the tree construction on orders is separate, with no claim that the two choices agree |

## Dependencies

The development depends on the repository-wide `_lean_shared/` tree and on modules copied from the
formalization of [2].  The copies live under `SkewRibbonCoarsenings/` and `SkewRibbonAYB/` and are
used unchanged; they supply the cut-word algebra of the unsigned inventory, the ribbon Schur
function, the descent from a common inner factor to paired factor lists, and the canonical lists.
The input to that descent is proved here by folding, insertion and lifting.
Their `-- TODO-COPIED` lines name the sources.

| Component | Used by | Description |
|---|---|---|
| `Shields.Algebra.BigOperators.Finset` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | An involution defined only off a subpredicate.  Shared library |
| `Shields.Combinatorics.Young.JacobiTrudi` | reached transitively, through `Shields.Combinatorics.Young.LGVPaths` | The Jacobi--Trudi determinant, and the minors of a Toeplitz matrix.  Shared library |
| `Shields.Combinatorics.Young.LGVInvolution` | reached transitively, through `Shields.Combinatorics.Young.LGVTableau` | The Lindström--Gessel--Viennot involution at every number of rows.  Shared library |
| `Shields.Combinatorics.Young.LGVPaths` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | Lindström--Gessel--Viennot: paths, words, and the cancellation at two paths.  Shared library |
| `Shields.Combinatorics.Young.LGVSelection` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | Selecting the first crossing of a family of paths.  Shared library |
| `Shields.Combinatorics.Young.LGVTableau` | reached transitively, through `SkewRibbonCoarsenings.RibbonSchur` | Lindström--Gessel--Viennot at every number of rows: families of paths and skew tableaux.  Shared library |
| `Shields.Combinatorics.Young.SchurPolynomial` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial.Basic` | Schur polynomials from semistandard Young tableaux.  Shared library |
| `Shields.Combinatorics.Young.SkewCells` | reached transitively, through `Shields.Combinatorics.Young.LGVTableau` | The cells of a skew shape, and its rows and columns as words.  Shared library |
| `Shields.Combinatorics.Young.SkewSchurPolynomial` | reached transitively, through `Shields.Combinatorics.Young.JacobiTrudi` | Skew Schur polynomials and the supersymmetric hook criterion.  Shared library |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Basic` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial` | Skew Young diagrams, skew tableaux, and the skew Schur polynomial.  Shared library |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Index` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial` | The index dictionary: the hook criterion as a packing rule on a row set.  Shared library |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Super` | reached transitively, through `Shields.Combinatorics.Young.SkewSchurPolynomial` | Super skew Schur functions and the supersymmetric hook criterion.  Shared library |
| `Shields.LinearAlgebra.Matrix.BlockMono` | reached transitively, through `Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor` | Permutations that split `Fin N` into a monotone block and its complement.  Shared library |
| `Shields.LinearAlgebra.Matrix.CauchyBinet` | reached transitively, through `Shields.LinearAlgebra.Matrix.TotallyNonneg.Basic` | The Cauchy--Binet formula and the discrete Andréief identity.  Shared library |
| `Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor` | reached transitively, through `Shields.LinearAlgebra.Matrix.TotallyNonneg.Reciprocal` | Jacobi's complementary-minor identity.  Shared library |
| `Shields.LinearAlgebra.Matrix.ToeplitzLower` | reached transitively, through `Shields.LinearAlgebra.Matrix.TotallyNonneg.Reciprocal` | Lower-triangular Toeplitz matrices.  Shared library |
| `Shields.LinearAlgebra.Matrix.TotallyNonneg.Basic` | reached transitively, through `Shields.Combinatorics.Young.LGVInvolution` | Matrices all of whose minors are nonnegative.  Shared library |
| `Shields.LinearAlgebra.Matrix.TotallyNonneg.Reciprocal` | reached transitively, through `SkewRibbonAYB.MatrixSeries` | The reciprocal of a totally nonnegative power series.  Shared library |
| `SkewRibbonAYB.Assembly` | `CommonInnerAux` | Assembly of the main results.  Copied from [2] |
| `SkewRibbonAYB.Bridges` | `Assembly` | Bridges between the sections.  Copied from [2] |
| `SkewRibbonAYB.Canonical` | `Assembly` | Canonical lists and class size.  Copied from [2] |
| `SkewRibbonAYB.CanonicalChains` | reached transitively, through `SkewRibbonAYB.Canonical` | Canonical lists: normalization is independent of the chain.  Copied from [2] |
| `SkewRibbonAYB.CanonicalDefs` | reached transitively, through `SkewRibbonAYB.Bridges` | Canonical lists: ribbons and factorizations.  Copied from [2] |
| `SkewRibbonAYB.CanonicalExist` | reached transitively, through `SkewRibbonAYB.CanonicalLattice` | Canonical lists: existence by normalization.  Copied from [2] |
| `SkewRibbonAYB.CanonicalLattice` | reached transitively, through `SkewRibbonAYB.CanonicalChains` | Canonical lists: the divisor lattice of inner weights.  Copied from [2] |
| `SkewRibbonAYB.Cuts` | `PairInventory` | Cuts, coarsenings and substitution.  Copied from [2] |
| `SkewRibbonAYB.Descent` | reached transitively, through `SkewRibbonAYB.Bridges` | Descent on outer ribbons.  Copied from [2] |
| `SkewRibbonAYB.Excursions` | reached transitively, through `SkewRibbonAYB.Bridges` | Recovering a common inner factor.  Copied from [2] |
| `SkewRibbonAYB.ExcursionsBase` | reached transitively, through `SkewRibbonAYB.ExcursionsLengths` | The complementary lengths: reflection facts and the cubic identity.  Copied from [2] |
| `SkewRibbonAYB.ExcursionsBlock` | reached transitively, through `SkewRibbonAYB.ExcursionsLengths` | The cyclic block of length `x + y`.  Copied from [2] |
| `SkewRibbonAYB.ExcursionsCoefficient` | reached transitively, through `SkewRibbonAYB.ExcursionsBase` | A coefficient of the original ribbon.  Copied from [2] |
| `SkewRibbonAYB.ExcursionsConst` | reached transitively, through `SkewRibbonAYB.ExcursionsBase` | Constancy of the cut difference on private residue classes.  Copied from [2] |
| `SkewRibbonAYB.ExcursionsCore` | reached transitively, through `SkewRibbonAYB.ExcursionsCoefficient` | The four block orders of `lem:excursion-coefficient`.  Copied from [2] |
| `SkewRibbonAYB.ExcursionsCubic` | reached transitively, through `SkewRibbonAYB.ExcursionsBase` | Labeled orders of a triple and the cubic identity.  Copied from [2] |
| `SkewRibbonAYB.ExcursionsExtend` | reached transitively, through `SkewRibbonAYB.ExcursionsInner` | Extending the periodicity of the common word.  Copied from [2] |
| `SkewRibbonAYB.ExcursionsInner` | reached transitively, through `SkewRibbonAYB.Excursions` | The iteration `T = ℓ → P → ⋯ → p` and the reconstruction of the common inner factor.  Copied from [2] |
| `SkewRibbonAYB.ExcursionsLengths` | reached transitively, through `SkewRibbonAYB.ExcursionsExtend` | The two complementary lengths.  Copied from [2] |
| `SkewRibbonAYB.ExcursionsLists` | reached transitively, through `SkewRibbonAYB.ExcursionsPrim` | Orders of a multiset: shifted partial-sum predicate and the position split.  Copied from [2] |
| `SkewRibbonAYB.ExcursionsPeriod` | reached transitively, through `SkewRibbonAYB.ExcursionsLengths` | A word invariant under the shift `x` on the block has period `gcd(x, P)`.  Copied from [2] |
| `SkewRibbonAYB.ExcursionsPrim` | reached transitively, through `SkewRibbonAYB.ExcursionsShift` | Primitive multisets and the segments of an order.  Copied from [2] |
| `SkewRibbonAYB.ExcursionsShift` | reached transitively, through `SkewRibbonAYB.ExcursionsCore` | Indicators of orders, prefixes off the grid, and shifts by a period.  Copied from [2] |
| `SkewRibbonAYB.ExcursionsStep` | reached transitively, through `SkewRibbonAYB.ExcursionsLengths` | Adjoining a part to a primitive multiset.  Copied from [2] |
| `SkewRibbonAYB.MatrixBorder` | reached transitively, through `SkewRibbonAYB.MatrixRibbon` | The bordered determinant, its gradient, and the terminal coefficient.  Copied from [2] |
| `SkewRibbonAYB.MatrixProper` | reached transitively, through `SkewRibbonAYB.MatrixRiccati` | The proper inverse at the fixed unit.  Copied from [2] |
| `SkewRibbonAYB.MatrixRibbon` | reached transitively, through `SkewRibbonAYB.OriginValues` | The bordered determinant is the ribbon Schur function.  Copied from [2] |
| `SkewRibbonAYB.MatrixRiccati` | reached transitively, through `SkewRibbonAYB.MatrixBorder` | The Riccati system for the proper inverses.  Copied from [2] |
| `SkewRibbonAYB.MatrixSeries` | reached transitively, through `SkewRibbonAYB.MatrixProper` | Truncated series as coefficient columns.  Copied from [2] |
| `SkewRibbonAYB.Origin` | reached transitively, through `SkewRibbonAYB.Bridges` | The constant and linear equations at the origin.  Copied from [2] |
| `SkewRibbonAYB.OriginTau` | reached transitively, through `SkewRibbonAYB.ExcursionsInner` | The two contrasts of an equal pair of ribbons.  Copied from [2] |
| `SkewRibbonAYB.OriginValues` | reached transitively, through `SkewRibbonAYB.Origin` | The proper inverse and its reflections at the origin.  Copied from [2] |
| `SkewRibbonAYB.Polarized` | reached transitively, through `SkewRibbonAYB.Origin` | Polarization and reflection.  Copied from [2] |
| `SkewRibbonAYB.PrivatePeriod` | reached transitively, through `SkewRibbonAYB.Bridges` | Private period.  Copied from [2] |
| `SkewRibbonAYB.PrivatePeriodCore` | reached transitively, through `SkewRibbonAYB.ExcursionsBase` | Private period: the descended contrast.  Copied from [2] |
| `SkewRibbonAYB.PrivatePeriodDefs` | reached transitively, through `SkewRibbonAYB.ExcursionsLists` | Private period: statements.  Copied from [2] |
| `SkewRibbonAYB.PrivatePeriodGraph` | reached transitively, through `SkewRibbonAYB.PrivatePeriodNat` | Private period: the Cayley graph argument.  Copied from [2] |
| `SkewRibbonAYB.PrivatePeriodNat` | reached transitively, through `SkewRibbonAYB.PrivatePeriod` | Private period: transport and edge differences.  Copied from [2] |
| `SkewRibbonAYB.RibbonWeight` | `Assembly` | Equal ribbon Schur functions have equal weight.  Copied from [2] |
| `SkewRibbonAYB.Riccati` | reached transitively, through `SkewRibbonAYB.MatrixSeries` | Derivatives of proper inverses and the Riccati equations.  Copied from [2] |
| `SkewRibbonAYB.Subgroup` | reached transitively, through `SkewRibbonAYB.PrivatePeriodDefs` | The subgroup generated by the switches.  Copied from [2] |
| `SkewRibbonCoarsenings.AlternatingNear` | reached transitively, through `SkewRibbonCoarsenings.OddInvariant` | Alternating near-concatenations and the all-odd invariant.  Copied from [2] |
| `SkewRibbonCoarsenings.CompositionProduct` | reached transitively, through `SkewRibbonCoarsenings.LiteralFactor` | The composition product and its cut set.  Copied from [2] |
| `SkewRibbonCoarsenings.Coordinates` | `Exchange`, `InsertionGaps` | Composition coordinates.  Copied from [2] |
| `SkewRibbonCoarsenings.Defs` | `Defs` | Compositions, cut sets, and coarsening inventories.  Copied from [2] |
| `SkewRibbonCoarsenings.DepthCancel` | `CommonInnerAux` | Fixed-inner composition preserves the first ordinary degree.  Copied from [2] |
| `SkewRibbonCoarsenings.DepthDefs` | reached transitively, through `SkewRibbonCoarsenings.RibbonExpansion` | First distinguishing depth and the cumulative optimum.  Copied from [2] |
| `SkewRibbonCoarsenings.Labels` | reached transitively, through `SkewRibbonCoarsenings.TriangleIdentity` | Labeled counts and the label factor.  Copied from [2] |
| `SkewRibbonCoarsenings.LiftIdentity` | reached transitively, through `SkewRibbonCoarsenings.DepthDefs` | The lift identity, the extraction, and the unit witness.  Copied from [2] |
| `SkewRibbonCoarsenings.LiteralFactor` | `LiftInner`, `ResiduesAux` | Literal inner factors.  Copied from [2] |
| `SkewRibbonCoarsenings.LowOrder` | reached transitively, through `SkewRibbonCoarsenings.DepthDefs` | Low-order balance.  Copied from [2] |
| `SkewRibbonCoarsenings.Nonlinear` | `Prefix` | Near-squaring is not linear on inventories.  Copied from [2] |
| `SkewRibbonCoarsenings.Normalization` | reached transitively, through `SkewRibbonAYB.OriginTau` | Normalization.  Copied from [2] |
| `SkewRibbonCoarsenings.OddInvariant` | reached transitively, through `SkewRibbonCoarsenings.LiftIdentity` | The all-odd invariant lifts.  Copied from [2] |
| `SkewRibbonCoarsenings.PartsAndCuts` | reached transitively, through `SkewRibbonCoarsenings.CompositionProduct` | Compositions as lists of parts, and their cut sets.  Copied from [2] |
| `SkewRibbonCoarsenings.RibbonExpansion` | reached transitively, through `SkewRibbonAYB.Cuts` | The ribbon expansion and ribbon equality.  Copied from [2] |
| `SkewRibbonCoarsenings.RibbonSchur` | reached transitively, through `SkewRibbonCoarsenings.RibbonExpansion` | The ribbon Schur function, defined independently of the coarsening polynomial.  Copied from [2] |
| `SkewRibbonCoarsenings.Seam` | `Exchange`, `InsertionGaps`, `ResiduesAux` | The seam identity.  Copied from [2] |
| `SkewRibbonCoarsenings.Setting` | reached transitively, through `SkewRibbonCoarsenings.TriangleIdentity` | The normalized setting and the support-separation statement.  Copied from [2] |
| `SkewRibbonCoarsenings.TriangleIdentity` | `FoldCount`, `InsertionGaps`, `ResiduesAux` | The triangle identity.  Copied from [2] |
| `SkewRibbonCoarsenings.Unsigned` | `LiftInner` | Unsigned composition as substitution.  Copied from [2] |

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
