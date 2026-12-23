# Lean 4 formalization — Coframe rigidity and finite stationary separation for skew Schur functions

Lean 4 formalization (Lean `v4.34.1`, Mathlib `v4.34.1`, namespace `SkewCoframeRigidity`) of `shields-2026-skew-coframe-rigidity.tex`.  Everything here is `sorry`-free, and every headline result is pinned by `AxiomCheck` to exactly `[propext, Classical.choice, Quot.sound]`.

The paper proves that a connected skew diagram is determined by its skew Schur function and the function of the same fixed connected cap spliced onto it.  For a positive row cap, the exact ratio alone recovers the flags, even when observed modulo polynomials.  The formalization includes these results, the finite coefficient system for cap reconstruction, and the unit restoration, finite stationary separation, and unshifted exclusion theorems.  It also covers two-cap rigidity at a literal 11-splice, the last common cut, the whole terminal transfer, and the periodic refinements of coframe exchange: the finite causal commutant, the periodic gcd, componentwise erasure of common flags, and the chronological departure colors.

The proofs in the paper are noncomputational and do not depend on the code here.

## Build

```
lake exe cache get
lake build
```

## Result coverage

**Work in progress.**  All proofs in the paper are unconditional and noncomputational.  A row marked **⚠️ Partial** below reflects the state of the Lean formalization, not of the paper.

| Where | Paper | Result | Status | Lean declaration | Note |
|---|---|---|---|---|---|
| §3 Thm 3.2 | `sc:fixed-cap` | Fixed-cap rigidity | ✅ Full | `FixedCap.fixed_cap_rigidity_unconditional`, `Coframe.rowCount_eq_of_schur_eq`, `BetaDiagram.connected_of_schur_eq`, `FixedCap.dCoframe_eq`, `capDescent`, `capVanishing` | Strong induction on child span.  To pass from the paper statement to the rigidity declaration, align the ranks and derive connectedness of the second diagram from equality. |
| §3 Thm 3.4 | `sc:11-two-cap` | Two-cap rigidity at a literal 11-splice | ✅ Full | `OneOneSplice.two_cap_rigidity`, `OneOneSplice.two_cap_rigidity_same_rows`, `OneOneSplice.two_cap_rigidity_normalized`, `OneOneSplice.equal_data_of_splice_eq`, `OneOneSplice.two_cap_rigidity_empty`, `OneOneSplice.one_cap_not_enough` | Needs only the first board connected with top row `a`, the second with top row `a`, and two caps with different terminals.  The second board's connectedness, normalization and proper determinant, the row count, and the first board's normalization are derived.  Connectedness of the first board is necessary, and one cap is not enough (`one_cap_not_enough`). |
| §3 Thm 3.6 | `sc:row-cap-inverse` | Positive row-cap inversion | ✅ Full | `RowCap.Flags.ratio_injective`, `ratio_largest_dependent_index`, `ratio_steps_le` | Both flag lists and their length, with a step bound from the input generators. |
| §3 Cor 3.7 | `sc:row-cap-modular` | Rigidity modulo polynomials | ✅ Full | `RowCap.Flags.ratio_sub_polynomial_iff_sameFlags`, `ratio_not_polynomial`, `dvd_cap_sub_iff_sameFlags`, `oppositeRatio_sub_polynomial_iff_sameFlags`, `oppositeRatio_not_polynomial`, `dvd_oppositeCap_sub_iff_sameFlags` | Polynomial congruence, nonpolynomiality, and divisibility at both ends. |
| §3 Prop 3.8 | `sc:row-cap-lift` | Canonical residue lift | ✅ Full | `RowCap.eq_of_high_representatives`, `liftMatrix_injective`, `residueLift_congr`, `RowCap.Flags.cap_unique_high_representative`, `cap_lift_existsUnique`, `residueLift_eq_cap` | Unique high-valuation representative; a finite rational coefficient system recovers a genuine cap. |
| §3 Thm 3.10 | `sc:last-common-cut` | Last common cut | ✅ Full | `LastCut.last_common_cut` | Two distinct connected normalized diagrams of equal span, not necessarily coequal: the order of the quotient of the coframes is the first proper column after the last common height-one cut, and the cut is one before it. |
| §4 Thm 4.3 | `sc:linearized-cap` | Zero-free linearized fixed-cap rigidity | ✅ Full | `UnitRestoration.linearized_cap` | |
| §5 Thm 5.4 | `sc:positive-power` | One-power stationary separation | ✅ Full | `Coframe.positive_power` | |
| §5 Cor 5.5 | `cor:stationary-field-descent` | Whole moving potential | ✅ Full | `Coframe.stationary_field_descent` | Base field `ℚ`; ambient field an arbitrary extension. |
| §7 Cor 7.1 | `sc:coequal-cut-window` | Cut window of a coequal comparison | ✅ Full | `Periods.coequal_cut_window` | Both cuts and the window of changed flags, at every point of the graph; it also gives `1 ≤ q` and `2q ≤ M`. |
| §7 Prop 7.2 | `sc:middle-transfer` | Whole terminal transfer | ✅ Full | `Transfer.schur_eq_iff_transfer_physical`, `Transfer.schur_eq_iff_transfer_coherent`, `Transfer.TransferHyp.normalized_right`, `Transfer.TransferHyp.span_right` | Over the generic letters, without assuming equal functions.  Height one is assumed for the first diagram only; the second diagram's heights, normalization and span follow from the flag agreement. |
| §7 Thm 7.4, §7 eq. (7.5) | `thm:finite-exchange`, `eq:exchange-minors` | Finite causal commutant | ✅ Full | `Exchange.finite_exchange_minors`, `Exchange.finite_exchange_commutant`, `Exchange.finite_exchange_commutant_rat`, `Exchange.finite_exchange`, `Exchange.Point.top_gap_independent`, `Exchange.Point.top_gap_tied`, `Exchange.Setting.ofSchurEq` | At every point of the graph over any field of characteristic zero; the paper's function field carries one (`Exchange.genericPoint`).  The commutant holds for constants in any subfield algebraic over the rationals. |
| §7 Thm 7.5 | `thm:periodic-gcd` | Periodic gcd and the periodic alphabet | ✅ Full | `Periods.first_nonzero_rowPoly`, `Periods.periodic_gcd`, `Periods.periodic_gcd_eq`, `Periods.sigma_eq_empty_iff_rowPoly_eq_zero`, `Periods.periodicMinor_eq_iff`, `Periods.dvd_gcd_of_periodicMinor_eq` | All three claims, for every comparison including a literal one (the gcd of the empty set is zero).  The converse of the periodic-alphabet equivalence does not use the commutant. |
| §7 Cor 7.6 | `sc:first-rejecting-row` | First rejecting strict row | ✅ Full | `Periods.first_rejecting_row`, `Periods.remainders_zero_iff` | The remainder criterion also supplies the stopping test for the subsequent gcd refinement. |
| §7 Thm 7.8 | `sc:componentwise-erasure` | Erasing common flags componentwise | ✅ Full | `Periods.componentwise_erasure`, `Periods.exists_erased_board_of_any`, `Periods.four_counts_eq`, `Periods.commonFlags_card_eq` | The erased board exists for any set of positions. The four counts concern the original boards and use only the chosen gap-zero component. Equal erasure counts, equality of erased minors, and gcd divisibility use a union of components. Lean includes the literal case with gcd zero. |
| §7 Thm 7.10 | `thm:chronological-periods` | Chronological departure colors | ✅ Full | `Chronological.chronological_periods`, `Chronological.colorCount_forward`, `Chronological.colorCount_converse`, `Chronological.colorCount_converse_of_flags`, `Chronological.s_eq_of_colorCount_eq`, `Chronological.chronological_periods_zero_fails`, `Chronological.colorCount_one` | Stated at every point of the graph.  The converse needs no equal-function hypothesis: equal colored counts force equal Schur functions.  Positivity of `d` is needed exactly for the converse (`chronological_periods_zero_fails`).  The hop-history model is copied from the parity-word formalization (`SkewParityWord`); `d = 1` recovers its parity counts. |

## Structural coverage

| Where | Paper | Item | Status | Lean declaration | Note |
|---|---|---|---|---|---|
| §2 eq. (2.3) | `sc:exact-shift-cap` | Exact shift identity of the clipped operator | ✅ Full | `clippedOp_X_mul` | |
| §2 Lem 2.1 | `sc:row-degree` | Row degree, largest generator and signed proper corner, irreducibility; coherent homogenization irreducible and relatively prime to its corner | ✅ Full | `BetaDiagram.rowDegree`, `largestGenerator`, `connected_irreducible`, `cohSchur_posRowDegree`, `not_theta_dvd_cohSchur`, `cohSchur_irreducible`, `cohSchur_isRelPrime_cohCorner`, `cohSchur_eq_of_schur_eq'`, `cohSchur_primitive`, `cohSchurFrac_irreducible`, `cohSchurFrac_isRelPrime_cohCornerFrac` | Both forms proved: in `ℚ[ϑ, H₁, H₂, …]`, and over `ℚ(ϑ)` as a polynomial in the positive letters, via a Gauss lemma for `MvPolynomial`. |
| §2 Lem 2.2 | `sc:atlas` | Support, algebraic independence and inverse of the coframe coordinates | ✅ Full | `Coframe.atlasCoords_algebraicIndependent`, `numerator_coeff_eq_zero_iff`, `schur_eq_corner_mul_topQuotient` | |
| §2 Lem 2.3 | `sc:coprime` | Irreducibility and coprimality of coframes | ✅ Full | `Coframe.coframe_irreducible`, `coframe_isCoprime`, `eq_of_coframe_eq` | |
| §2 Lem 2.4 | `sc:coequal-data` | Defect orders for coequal pairs | ✅ Full | `Coframe.coequal_data`, `coequal_distinct` | |
| §2 Lem 2.5 | `lem:cap-recognition` | Weak-cap recognition and absolute flags | ✅ Full | `CapRecognition.WeakCap.numerator_irreducible`, `ratio_injective`, `ratio_empty` | The proof replaces staged elimination for `gcd(D,R)=1` with induction on cap length through Desnanot–Jacobi. |
| §3 eq. (3.1) | `sc:splice-flags` | The `00`-splice is an actual connected normalized diagram | ✅ Full | `splice`, `splice_connected`, `splice_norm`, `splice_span` | |
| §3 eq. (3.2) | `sc:splice-identity` | `s_{K◁B} = κ_K κ_B [z^{c+a}] H C_K G_B` | ✅ Full | `FixedCap.schurOf_splice` | |
| §3 Ex 3.1 | `ex:same-cell-cap` | The cell cap separates the equal hooks | ✅ Full | `hooks_schur_eq`, `hooks_ne`, `cellSplice_schur_ne` | |
| §3 eq. (3.8), §3 Lem 3.3, §3 eq. (3.9) | `sc:11-splice`, `sc:11-observation`, `sc:11-product` | Literal 11-cap, its splice and the product formula | ✅ Full | `OneOneSplice.RightCap`, `OneOneSplice.splice`, `OneOneSplice.splice_connected`, `OneOneSplice.schurOf_splice`, `OneOneSplice.algebraMap_schur_splice_phys`, `OneOneSplice.physW_coeff_mem` | A literal cap needs only `X_K ⊆ (a,e]`, `Y_K ⊆ [a,∞)`, `|X_K| = |Y_K|+1` and `T_K` nonsingular.  The splice is proved to be a connected diagram.  The product formula holds in coherent and physical letters, with its sign, and the terminal response `W_K` uses only raw indices at most `e - a`. |
| §3 eq. (3.10), §3 eq. (3.11) | `sc:11-observations`, `sc:11-zero-range` | Two observations and the zero range | ✅ Full | `OneOneSplice.observation_of_schur_eq`, `OneOneSplice.zeroRange_gen`, `OneOneSplice.zero_range_ceiling` | The zero range is a descending induction on the ceiling, with the single-ceiling form as a corollary. |
| §3 eq. (3.12), §3 eq. (3.14), §3 eq. (3.15) | `sc:11-prefix-solve`, `sc:11-numerator-flags`, `sc:11-normalized-cofactor` | Prefix solve, numerator flags and normalized cofactor of the two-cap descent | ✅ Full | `OneOneSplice.prefix_solve`, `OneOneSplice.numerator_rows`, `OneOneSplice.numerator_cols`, `OneOneSplice.cornerOf_prefixCap`, `OneOneSplice.betaCap_eq_cofactor`, `OneOneSplice.normalized_cofactor` | The corner of the combined cap factors as the paper states, and the cofactor has the displayed form and sign. |
| §3 eq. (3.13) | `sc:11-derivative` | Derivative of the second observation at the next row | ✅ Full | `OneOneSplice.derivative_display`, `OneOneSplice.derivative_obs`, `OneOneSplice.coeff_W_rhsResponse`, `OneOneSplice.betaCap_none` | The response is zero where the row is absent. |
| §3 Lem 3.5 | `sc:row-cap-prefix` | Initial form and exact stopping of prefix residuals | ✅ Full | `RowCap.Flags.prefix_residual`, `prefix_residual_self`, `fracInitial_ratio`, `cap_eq_straight_row_splice` | The initial form also covers overlap index zero. |
| §3 Lem 3.9 | `sc:shifted-cap-separation` | Valuation separation of shifted row-cap ratios | ✅ Full | `RowCap.Component.shifted_cap_separation`, `RowCap.Component.shifted_cap_separation_of_firstRow_ne`, `RowCap.Flags.block_separation` | The constant `α` is the smaller first row length, and `K = 0` when the first row lengths differ. |
| §3 eq. (3.17) | `sc:last-cut-difference` | First differing coframe coefficient | ✅ Full | `LastCut.PrefixData.last_cut_difference` | Stated for the physical coframes; the array form is `LastCut.ForkBase.coeff_sub`. |
| §4 Lem 4.1 | `sc:unit-expansion` | Scaled determinant expansion, core diagram, regularity, coequal core data | ✅ Full | `UnitRestoration.coequal_core`, `scaled_schur_expansion`, `coframe_regular_at_zero`, `det_scaledMatrix_series` | |
| §4 Lem 4.2 | `sc:finite-injectivity` | Finite injectivity, with and without units | ✅ Full | `Coframe.finite_injectivity`, `finite_injectivity_unitFree` | |
| §4 Lem 4.4 | `sc:splice-nonzero` | First cell-splice grade | ✅ Full | `UnitRestoration.splice_nonzero`, `adjugate_difference_order`, `contraction_order_ge`, `adjDifference_unit_exact`, `adjDifference_core_exact`, `adjDifference_self_exact`, `contraction_unit_exact`, `contraction_core_exact` | The lower bounds are attained at single adjugate entries and single-entry contractions. |
| §5 Lem 5.1 | `sc:component-remainder` | Highest-component remainder | ✅ Full | `Coframe.component_remainder` | |
| §5 Lem 5.2 | `sc:top-matching` | Highest-component matching | ✅ Full | `Coframe.top_matching` | |
| §5 Lem 5.3 | `sc:top-support` | Highest-component support | ✅ Full | `Coframe.top_support` | |
| §5 Ex 5.6 | `ex:terminal-coframes` | Terminal coframes of the equal hooks | ✅ Full | `Coframe.hooks_defect` | |
| §6 Lem 6.1 | `ph:unshifted-exclusion` | Unshifted opposite-end exclusion | ✅ Full | `Unshifted.unshifted_exclusion` | |
| §7 eq. (7.1) | `eq:exchange-supports` | Exact supports of the coframes at a point | ✅ Full | `Exchange.Point.U_coeff_ne_zero_iff`, `Exchange.Point.V_coeff_ne_zero_iff` | The support of the truncated numerator is the complement of the row flags in the frame. |
| §7 eq. (7.2), §7 eq. (7.3) | `eq:exchange-cofactor`, `eq:inclusive-exchange` | Exchange cofactor and inclusive exchange | ✅ Full | `Exchange.exchange_cofactor`, `Exchange.inclusive_exchange` | |
| §7 eq. (7.4) | `sc:whole-terminal-transfer` | Terminal transfer and the signed-corner factorization | ✅ Full | `Transfer.wholeTransfer`, `Transfer.schurOf_eq_blocks` | |
| §7 Ex 7.3 | `sc:middle-transfer-foil` | Foil: equal middle minors, distinct transfers | ✅ Full | `Transfer.foil_hyp`, `Transfer.foil_middleDet_eq`, `Transfer.foil_schur_ne`, `Transfer.foil_transfer_ne` | |
| §7 eq. (7.6) | `eq:strict-exchange-series` | Strict exchange series | ✅ Full | `Periods.rowPoly_map_eq_strictW` | |
| §7 Rmk 7.7 | `rem:period-gcd-refinement` | Exact gcd refinement by successive strict-row rejections | ✅ Full | `Periods.refineStep`, `Periods.refineStep_eq_self_iff`, `Periods.refineStep_lt`, `Periods.g_dvd_refineStep`, `Periods.refine_terminates`, `Periods.q_initial_multiple`, `Periods.refine_terminates_from_q` | The step is the remark's remainder test, which agrees with `d ∣ g` (`Periods.remaindersVanish_iff`).  For `0 < d` with `g ∣ d` each step strictly decreases and keeps `g` as a divisor, and the iteration reaches `g` in at most `d - g` steps; `q = min Σ` is a valid start.  The final grid can be trivial (`Periods.hooks_refine_from_q`).  The last two sentences of the remark are not formalized: one is expository, and the other names a raw roof that the paper does not define. |
| §7 Rmk 7.9 | `rem:residue-erasure` | Erasure on a residue class | ✅ Full | `Periods.residue_isGapZeroUnion`, `Periods.erased_support_bits`, `Periods.erased_support_sets`, `Periods.residue_erasure_setting` | For `d ∣ g` every residue class is a union of gap-zero components, so the erased pair is a setting.  On the erased set the supports become the intersection and the union and only the bit `(1,0)` changes to `(0,1)`; this holds for any set of positions.  On the equal hooks the new common function `h₃` differs from the old one (`Periods.hooks_residue_erasure_schur_ne`), and the boards' own common flags are `{1}` and `{2}` (`Periods.hooks_own_common_flags`).  The two negative sentences about the new positive support and about nonrotation are not formalized. |

## Differences from the paper

- `RowCap.Flags.prefix_residual` (`sc:row-cap-prefix`) uses Desnanot–Jacobi on adjacent prefixes and compares the resulting costs in a telescoping sum. The paper compares the terms of a block-inverse expansion.
- The Lean proof of the first defect coefficient does not pass through the display `[z^{M+1}]D = -J₂|_{e=0}/κ`; it argues from the cell-splice difference directly.
- In the two-cap descent, `OneOneSplice.step_aux` uses `FixedCap.dCoframe_eq` for the higher-letter derivative and reads the response at the next row through the combined cap and `betaOf_block`.  The manuscript reads the response directly from a signed cofactor.
- `OneOneSplice.RightCap.col_le_row_succ` (`sc:11-splice`) gets the weak sorted diagonal from the strict Monge criterion for a nonsingular Jacobi–Trudi matrix, not from the paper's deficiency count.
- `LastCut.PrefixData.coeff_ne_left` (`sc:last-common-cut`) proves the physical coefficient nonzero from the sorted-diagonal Cramer numerator, so no passage from the coherent coframe is needed.  `RowCap.Flags.block_separation` (`sc:shifted-cap-separation`) reads the valuation of each prefix residual from the adjacent-prefix cost and compares initial forms only when costs tie.
- `Transfer.blocks_det_ne_zero` and `Transfer.TransferHyp.transfer_of_schur_eq_free` (`sc:middle-transfer`) get nonsingularity of the diagonal blocks from the block-triangular determinant of the proper matrix, and extract the top letter by specializing it at two values in place of taking its coefficient.
- `Exchange.Minors.hF_indep` and `Exchange.Point.sigma_nonempty_of_ne` (`thm:finite-exchange`) reduce to independence of the letters at the generic point and to the case of all-independent variables, so the atlas coordinates of the paper are not used.  The commutant is proved at every point by rescaling the letters at infinitely many rational values, which gives independence over the rationals of the coefficients of distinct weights.
- `Exchange.Point.U_coeff_ne_zero_iff` and `V_coeff_ne_zero_iff` (`eq:exchange-supports`) count the available coordinates against the transcendence degree at the generic point and transport the result to every point, in place of the atlas support test and inverse at `h_0 = 1`.
- `Periods.periodic_gcd` (`thm:periodic-gcd`) checks cyclotomic factors separately, applying weight injectivity to each rational remainder; the manuscript works with an arbitrary divisor of `T^q - 1`.
- `Periods.exists_erase` and `Periods.erased_minors_eq` (`sc:componentwise-erasure`) delete one common flag at a time and take the top coefficient by induction, and remove the sign ratio by evaluating the square initial forms at the all-ones alphabet, not by positivity at a large alphabet.
- `Chronological.colorCount_eq_of_exchange` (`thm:chronological-periods`, forward direction) appends the shear of all even hops to make the odd block invertible.  The manuscript uses polynomial continuation to a singular block instead.

## Dependencies

The tree wires `_lean_shared/Shields` and `_lean_shared/Vendor` through the lakefile.  The `SkewCofactorIndependence` and `SkewParityWord` modules are copied from the sibling formalizations of the cofactor-independence and parity-word papers, each marked `TODO-COPIED`.

| Module | Provenance |
|---|---|
| `SkewCofactorIndependence.Base.*`, `BetaDiagrams`, `CompleteAlgebra`, `ConnectedIrreducibility`, `CornerAlgebra`, `CornerMinors`, `OrdinaryReadings`, `PolynomialReadings`, `WeightedReadings` | copied from `skew-cofactor-independence/lean` |
| `SkewParityWord.*` (the hop-history model and the parity criterion: `Basic`, `Compound`, `Intervals`, `Minor`, `Schur`, `Degree`, `Example` and their submodules) | copied from `skew-parity-word/lean` |
| `Shields.LinearAlgebra.Matrix.DesnanotJacobi` | `_lean_shared/Shields` |
| `Shields.LinearAlgebra.Matrix.UnitRowLaplace`, `Shields.LinearAlgebra.Matrix.TotallyNonneg.Compound`, `Shields.Combinatorics.Young.JacobiTrudi`, `Shields.Combinatorics.Young.LGVTableau`, `Shields.Combinatorics.Young.SkewSchurPolynomial` | `_lean_shared/Shields`, imported by `SkewParityWord` |
| `Vendor.AlgebraicCombinatorics.DeterminantsBasic` | `_lean_shared/Vendor` |

## License

The files in this directory are released under the MIT license; see `LICENSE.txt`.
This directory is also subject to the patent and trademark terms in the `LICENSE.txt` at the root of the repository.

## References

1. V. Reiner, K. M. Shaw, and S. van Willigenburg, *Coincidences among skew Schur functions*, Adv. Math. 216 (2007).
2. F. Barekat, V. Reiner, and S. van Willigenburg, *Corrigendum to “Coincidences among skew Schur functions”*, Adv. Math. 220 (2009).
3. J. Shields, *Boundary reconstruction and cofactor rigidity for skew Schur functions*.

Refer to the paper for references.
