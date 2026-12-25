# Lean 4 formalization — A classification of skew diagrams up to Schur equivalence

Formalizes `shields-2026-skew-existence-ayb.tex` against Mathlib (`leanprover/lean4:v4.34.1`, Mathlib
`v4.34.1`, namespace `SkewExistenceAyb`).  **The formalization of the classification is not
complete.**  There is no `sorry` and no project axiom, and every Lean name below reports at most
`[propext, Classical.choice, Quot.sound]` under `#print axioms`; what is not proved appears as an
explicit hypothesis of the statement that uses it, or is absent.

The paper classifies connected diagrams with equal skew Schur functions by iterated marked
compositions, counts the class, and derives the disconnected, Specht module and descent set forms.
In Lean, the sufficiency direction of the classification, the polarized identity with the ordering of
its two readings, and most of the representation and descent criteria are proved outright.  The
statements the paper cites from the companion papers [1] and [2] are proved from copies of their
formalizations.  Both cases with a full carrier total are proved. The necessity direction and
the class count still depend on the outstanding cases of `thm:first-mark`.

The proofs in the paper are noncomputational and do not depend on the code here.

## Build

```
lake exe cache get   # fetch the pinned Mathlib build cache (once)
lake build
```

## Result coverage

**Work in progress.**  All proofs in the paper are unconditional and noncomputational.  A row
marked **⚠️ Partial** or **❌ Missing** below reflects the state of the Lean formalization, not of
the paper.

The declarations below are pinned to the standard axiom footprint in `SkewExistenceAyb/AxiomCheck.lean`.

### Results

| Where | Result | Status | Paper | Lean |
| --- | --- | --- | --- | --- |
| §1 Thm 1.1 | (i), sufficiency: two presentations related factor by factor give equal functions | ✅ Full | `thm:connected` | `Classification.cellSchur_eq_of_presentations` |
| §1 Thm 1.1 | (i), necessity: assumes `thm:first-mark` | ⚠️ Partial | `thm:connected` | `Cited.exists_presentations_of_cellSchur_eq`, `Cited.connectedPresentation` |
| §1 Thm 1.1 | (ii), the count of the connected class: assumes `thm:first-mark` | ⚠️ Partial | `thm:connected` | `Cited.connectedCount`, `Cited.connected`, `Closeout.asymmetryCount_unique` |
| §1 Thm 1.2 | A connected diagram with a mate outside its turn pair has a proper chart: assumes the five open cases | ⚠️ Partial | `thm:first-mark` | `WideCross.firstMarkStatement_of_remaining`, `WideCross.connectedStatement_of_remaining`, `Cited.firstMark_and_oriented` |
| §4 Thm 4.1 | The oriented common template: assumes the five open cases | ⚠️ Partial | `thm:oriented` | `Cited.firstMark_and_oriented` |
| §5 Prop 5.1 | Skewness, the polarized identity and the log rows | ✅ Full | `prop:polarization` | `Coequal.polarized`, `Coequal.xM_transpose`, `Coequal.log_row` |
| §8 Prop 8.2 | The induction case after the two-loss exit gives the dichotomy with an existential common substitution and the reduced centered profile. The printed fixed-normalization conclusion is not exported at that scope. | ⚠️ Partial | `prop:two-boxes` | `Boxes.twoBoxes`, `Boxes.twoBoxes_induction` |
| §9 Prop 9.4 | Confinement at every positive reach, from a positive item at each end, assuming the grids reach \(b\) and periodicity and width conditions stronger than the paper's; the chart is not derived | ⚠️ Partial | `prop:upper-chain` | `Tests.Short.upper_chain_of_end_items_all`, `Tests.Short.nested_intervals_of_margins`, `Tests.upper_chain_of_weak_heads` |
| §10 Prop 10.1 | The crossing solve against the initial reference and subtraction for the two actual windows. The actual positioned slab equations and placement inputs are not all derived. | ⚠️ Partial | `prop:closing-column` | `ClosingInternal.actual_windows_of_mixed_confine`, `ClosingColumn.column_consecutive` |
| §15 Prop 15.1 | Stopped periods; assembled on the inputs of the two inductions, several of which are not proved | ❌ Missing | `prop:stopped-period` | `stopped_period`, `GridClassData.periodic` |
| §17 Prop 17.1 | Follows from three statements that are not proved, one of them the physical window | ❌ Missing | `prop:successive-periods` | `successive_periods` |
| §20 Thm 20.1 | The factorial count; matching by presentations and the power of two assume `thm:first-mark` | ⚠️ Partial | `thm:component-classes` | `Components.cellSchur_eq_iff_components`, `Closeout.cellSchur_eq_iff_matching_presentations`, `Closeout.ncard_mates` |
| §20 Cor 20.2 | Schur equality in all six conventions; the count and the last sentence assume `thm:first-mark` | ⚠️ Partial | `cor:generic-specialization` | `Closeout.cellSchur_eq_of_genericProportional`, `Closeout.ncard_genericMates_le`, `Closeout.isTranslate_or_rotate_of_genericProportional` |
| §21 Thm 21.1 | Schur equality, Specht modules and descent sets | ✅ Full | `thm:specht-descents` | `Components.cellSchur_eq_iff_lrCoeff`, `Components.cellSchur_eq_iff_descentCount`, `Components.cellSchur_eq_iff_spechtMod_equiv`, `Components.cellSchur_eq_iff_spechtChar` |
| §21 Prop 21.3 | Descent probes at partitions | ✅ Full | `prop:partition-probes` | `Components.cellSchur_eq_of_descentCount_partitions`, `Components.hall_ribbon`, `Components.card_partition_le_of_separating`, `Components.descentCount_eq_finrank_hom` |
| §21 Prop 21.4 | Equal support | ✅ Full | `prop:equal-support` | `Components.equal_support` |
| §21 Cor 21.5 | Transpose criteria | ✅ Full | `cor:sign-criteria` | `Components.cellSchur_transpose_eq_iff_count`, `Components.cellSchur_transpose_eq_iff_descentCount`, `Components.cellSchur_transpose_eq_iff_twist`, `Components.cellSchur_transpose_eq_iff_char` |
| App. C Prop C.1 | Grid recovery after undoing the forward or turned sort, including an unmatched zero receiver. The padding and minimality proof must still produce the sorted chart and retain the lag. | ⚠️ Partial | `prop:exact-grid` | `PhaseCoords.SortForm.sorted_pair_gridded_on_horizons`, `Grids.coeff_ratio_span_eq_zero` |
| App. C Cor C.5 | Assumes `prop:exact-grid` | ⚠️ Partial | `cor:no-split` | `Grids.no_split` |
| App. D Prop D.1 | Restoring labels: assumes `thm:first-mark` at the span | ⚠️ Partial | `prop:restore-labels` | `exists_chart_of_firstMarkAt` |
| App. E Prop E.1 | High protected fitted charges and the mixed reference level are derived on measured cycles and prepared windows. The all-argument terminal periods still need the low-post and remainder-two tests; the assembled history is restricted to positive displacement. Physical end calibration remains partial: cuts of a positive leaf must be intrinsic, not cuts inside its ambient item. | ⚠️ Partial | `prop:short-history` | `History.shortHistory_of`, `History.high_choice_window_prepared`, `History.short_older_all_window`, `History.intrinsic_calibrated_leaf_of_high_comparison` |

### The induction on the span

In the case rows \(m,n\) are the totals of the two first nonzero diagonals, \(N\) is the span,
\(D\) the lag of the first reading, \(Q\) the larger support minimum and \(q_0\) the gcd of the
support of the second diagonal.  The case assemblers feed `thm:oriented`, `thm:first-mark` and `thm:connected`.
A case marked Partial has a proved reduction or branch, not a proof of the case.

| Where | Result | Status | Paper | Lean |
| --- | --- | --- | --- | --- |
| §7 | The regular induction on a coequal pair | ✅ Full | `sec:top` | `Coequal.regular_induction_all`, `Coequal.signal_of_rows` |
| §7 | The choice of mate at equal totals | ✅ Full | `sec:top` | `Coequal.top_equal_totals_all` |
| §7 | The full period of the lists, and the stable step of the next comparison, with its matrix half; the placements and the stationarity of the labels are not formalized, so the theorem of the section is not proved | ⚠️ Partial | `sec:top` | `FullDiagonal.full_period_of_not_caseA`, `FullDiagonal.full_period_anchor`, `FullDiagonal.stable_step`, `Coequal.physical_stable_step`, `FullDiagonal.exists_chart_of_stationary` |
| §19 | The strong induction: one reading carries the larger support minimum, and no case asks for more than `thm:first-mark` | ✅ Full | `sec:consequences` | `Induction.exists_entry`, `Induction.caseStatement_of_firstMark` |
| §19 | Case \(m=n=N\) | ✅ Full | `sec:consequences` | `Induction.full_wide` |
| §19 | Case \(n<m=N\) | ✅ Full | `sec:consequences` | `Induction.full_wide` |
| §19 | Case \(m<N=n\); reduced to an interior active pair of the second diagonal | ❌ Missing | `sec:consequences` | `Induction.FullOppositeStatement`, `Induction.fullOpposite_of`, `Induction.exists_interior_of_full_opposite` |
| §19 | Case \(n\le m<N\), \(D=Q\); the whole layer and the rows below the principal square are proved, and the reading that follows is not | ❌ Missing | `sec:consequences` | `OneShort.noDropRows`, `Induction.NoDropReadStatement` |
| §19 | Case \(n\le m<N\), \(D<Q\); the alternating layer is proved, and the case is reduced to the higher slices, which are not | ❌ Missing | `sec:consequences` | `Induction.ShorterDropStatement`, `Induction.shorterDropSlice_of`, `Signal2.alternating`, `Induction.HigherSliceStatement` |
| §19 | Case \(m<n<N\), \(q_0\le D\) | ❌ Missing | `sec:consequences` | `Induction.LaterGriddedStatement` |
| §19 | Case \(m<n<N\), \(D<q_0\) | ❌ Missing | `sec:consequences` | `Induction.LaterSmallLagStatement` |

## Structural coverage

This table records the principal supporting statements and comparisons. An unlisted display is not a separate claim of coverage.

| Where | Result | Status | Paper | Lean |
| --- | --- | --- | --- | --- |
| §2 Eq 2.1 | The port equations | ✅ Full | `eq:ports` | `SkewRestorationClock.Words.compose_ports_words`, `Induction.exists_ports` |
| §2 Lem 2.1 | At most two varying labeled residues give a proper chart | ✅ Full | `lem:two-positions` | `two_positions` |
| §2 Eq 2.2 | Outer heights | ✅ Full | `eq:heights` | `two_positions` |
| §2 Ex 2.2 | The four composites of \((2,1)\) with itself form a class of size four; the remarks on pitches and diagonal heights are not formalized | ⚠️ Partial | `ex:two-corners` | `SmallRes.ncard_corners` |
| §3 Eq 3.1 | The bordered inverse | ✅ Full | `eq:border` | `toep_mul_borderM`, `borderM_mul_toep` |
| §3 Lem 3.1 | The paired inputs of two coequal words | ✅ Full | `lem:paired-input` | `paired_input`, `paired_ratio`, `paired_second` |
| §3 Eq 3.2 | Paired inputs | ✅ Full | `eq:paired` | `paired_input`, `paired_ratio` |
| §3 Eq 3.3 | Twice the lag is below the span | ✅ Full | `eq:half` | `eq_half` |
| §3 Lem 3.2 | The first input difference of two connected words | ✅ Full | `lem:first-coefficient` | `Coefficient.first_coefficient`, `Coefficient.first_coefficient_spans`, `Coefficient.neutral_pair`, `Coefficient.item_neutral`, `Coefficient.class_change`, `Coefficient.same_class` |
| §3 Eq 3.4 | The input at an opening | ✅ Full | `eq:opening` | `uA_opening` |
| §4 Lem 4.2 | Coequal outers and \(R=S(z^b)\) through the terminal, with \(S\) the port quotient, from a common template | ✅ Full | `lem:port-quotient` | `Cited.portQuotientTemplate`, `Induction.port_quotient_through` |
| §4 Lem 4.3 | The template of largest pitch, both lags and the outers | ✅ Full | `lem:maximal` | `Cited.maximal`, `Cited.maximalPitch`, `Cited.maximalTemplate` |
| §4 Lem 4.4 | One chart on one member suffices | ✅ Full | `lem:orientation` | `Cited.orientation` |
| §4 Lem 4.5 | Two losses give the oriented conclusion under the paper’s smaller-span first-composition hypothesis. | ✅ Full | `lem:losses` | `Cited.losses` |
| §4 Eq 4.2 | The individual kernel | ✅ Full | `eq:individual` | `cM`, `cM_eq` |
| §4 Eq 4.3 | Rank flags | ✅ Full | `eq:flag-count` | `rectRank_weak_inverse` |
| §4 Lem 4.6 | Gains and losses are bounded by the completion rank of the visible triangle | ✅ Full | `lem:visible` | `gains_le_rank`, `losses_le_rank`, `even_sum_rankStep` |
| §4 Eq 4.4 | Minimum completion rank | ✅ Full | `eq:visible-rank` | `visibleRank_le_rank`, `exists_completion_rank_le` |
| §4 Eq 4.5 | The rank-two test | ✅ Full | `eq:dyad` | `exists_completion_rank_le_two_iff` |
| §4 Lem 4.7 | Ranks on the deficient ends | ✅ Full | `lem:head-rank` | `HeadRankData.head_rank`, `Coefficient.head_rank_units` |
| §5 Eq 5.1 | The polarized identity | ✅ Full | `eq:polarized` | `Coequal.polarized` |
| §5 Eq 5.2 | Log rows | ✅ Full | `eq:log-row` | `Coequal.log_row` |
| §5 Eq 5.3 | Derivatives of the proper inverse | ✅ Full | `eq:riccati` | `dM_lM`, `dM_qM`, `qM_mulVec_eVec` |
| §5 Eq 5.4 | The ordered derivative | ✅ Full | `eq:ordered` | `Coequal.ordered` |
| §5 Eq 5.5 | The visible pivot | ✅ Full | `eq:pivot` | `Coequal.pivot_unconditional` |
| §5 Eq 5.6 | The equation on the first diagonals | ✅ Full | `eq:lowest` | `Coequal.lowest_equation` |
| §5 Lem 5.2 | Ordering by support minima | ✅ Full | `lem:lowest` | `lowest_minima_ne`, `lowest_profile`, `Coequal.lowest_data` |
| §5 Eq 5.7 | Divisors of the first diagonals | ✅ Full | `eq:first-divisors` | `lowest_profile` |
| §5 Eq 5.8 | The extra blank | ✅ Full | `eq:extra-blank` | `lowest_profile` |
| §5 Eq 5.9 | The two exclusive alternatives for the disjoint-support lists are derived inside the profile proof. `EquationsEarly.mixed_rules` is a different derivative identity. | ✅ Full | `eq:mixed-rules` | `profile_of_disjoint` |
| §5 Eq 5.10 | The mixed equation and its age tests hold with both arguments at most the leading total, covering the full-carrier application. The wider fitted tail is not exported. | ⚠️ Partial | `eq:pure-mixed` | `Coefficient.PureData.pure_mixed`, `Coefficient.PureData.ages`, `Coefficient.PureData.levels` |
| §5 Lem 5.3 | Products of differences | ✅ Full | `lem:product` | `mul_diff_eq_zero` |
| §5 Lem 5.4 | Skew sums | ✅ Full | `lem:skew-sums` | `skew_sum_eq_zero` |
| §5 Lem 5.5 | The age recurrence | ✅ Full | `lem:age` | `age_eq_zero`, `age_eq_zero_of_skew` |
| §5 Eq 5.12 | The age recurrence | ✅ Full | `eq:full-ages` | `age_eq_zero` |
| §6 Eq 6.1 | The local block | ✅ Full | `eq:local-block` | `ItemOf.local_block` |
| §6 Eq 6.2 | The reach bound | ✅ Full | `eq:reach-bound` | `Coequal.reach_bound`, `Coequal.reach_eq` |
| §6 Lem 6.1 | The two borders of a positive item | ✅ Full | `lem:width` | `Coequal.width`, `Coequal.exists_item_of_diag`, `Coequal.width_dvd` |
| §6 Eq 6.3 | Upper ends | ✅ Full | `eq:upper-ends` | `Coequal.UpperEnds`, `Coequal.width` |
| §6 Eq 6.4 | Lower matching | ✅ Full | `eq:lower-match` | `Matched.lower_beta`, `Matched.lower_diag`, `Matched.lower_end` |
| §6 Eq 6.5 | Interior block identity for the ambient normalized entries. | ✅ Full | `eq:proper-block` | `EquationsLate.proper_block_X` |
| §6 Eq 6.6 | Interior period identity for the ambient normalized entries. | ✅ Full | `eq:proper-period` | `EquationsLate.proper_period_X` |
| §6 Eq 6.7 | The entry forced by a loss | ✅ Full | `eq:native-hole` | `Coequal.native_hole` |
| §6 Eq 6.8 | The cap row | ✅ Full | `eq:cap-row` | `ActiveFirst.cap_row` |
| §6 Lem 6.2 | The principal prefix, with the assumptions of the lemma as a structure | ✅ Full | `lem:principal-prefix` | `PrincipalSquare.principal_prefix`, `ActiveFirst.signal`, `ActiveFirst.post_word_above`, `PrincipalSquare.principal_prefix_losses`, `Flat.principal_prefix_consistent` |
| §6 Eq 6.9 | Principal powers | ✅ Full | `eq:principal-powers` | `principal_powers` |
| §6 Eq 6.10 | The first derivative | ✅ Full | `eq:first-derivative` | `ActiveFirst.signal_derivative`, `ActiveFirst.first_derivative` |
| §6 Lem 6.3 | Both assertions, also in substituted coordinates; no instance with \(d<b\) and a wide item is exhibited | ✅ Full | `lem:proper-alignment` | `LeadingCycle.proper_alignment_growth`, `Closeout.proper_alignment_substituted` |
| §6 Eq 6.11 | Short conjugation, on the raw rows and on the individual kernel | ✅ Full | `eq:short-conjugation` | `Matched.short_conjugation`, `Matched.kernel_conjugation` |
| §6 Eq 6.13 | Padded arms | ✅ Full | `eq:padded-arms` | `padded_arms` |
| §7 Eq 7.1 | The two lists of a coequal pair | ✅ Full | `eq:full-lists` | `Coequal.exists_topLists` |
| §7 Eq 7.2 | Their sum | ✅ Full | `eq:full-sum` | `Top.full_sum_lists` |
| §7 Eq 7.4 | The mixed equation | ✅ Full | `eq:full-mixed` | `Top.TopData.mixed` |
| §7 Eq 7.7 | The singular walk | ✅ Full | `eq:singular-walk` | `singular_walk` |
| §7 Eq 7.10 | Except \(q=p\) with \(p\le a\) and \(r>N-p-a\), which assumes periods of the lower lists, and the class \(j\equiv H-v\) | ⚠️ Partial | `eq:homogeneous-average` | `EquationsLate.homogeneous_average_zero`, `EquationsLate.homogeneous_average_later` |
| §8 Lem 8.1 | A proper chart of period \(b\), with items of any width, including nested leaves | ✅ Full | `lem:two-cuts` | `CutDomains.two_cuts_proved`, `CutDomains.leaf_slabs` |
| §8 Eq 8.6 | The two-box term | ✅ Full | `eq:two-box-term` | `EquationsEarly.two_box_term` |
| §8 Lem 8.3 | The extra strip, with the data of the lemma as a structure | ✅ Full | `lem:positive-excess` | `Layers.positive_excess`, `Layers.cyclicSeparation` |
| §8.6 | Empty charts from the long-item placement; the scalar placement is separate. | ⚠️ Partial | `subsec:empty-colors` | `CellComp.hasEmptyChart_of_long_item` |
| §8 Eq 8.15 | The force of a hole, at inputs and outputs | ✅ Full | `eq:hole-force` | `EquationsEarly.hole_force_input` |
| §8.7 | Regular and mixed periods from the actual counted divisor on fitted prefixes below the strict cutoff. | ⚠️ Partial | `subsec:pre-change` | `AfterChange.strict_open_counted_regular_period`, `AfterChange.strict_open_counted_mixed_period` |
| §8.8 | On the small square every summand off `l` vanishes, and at positive reach the counted legs transfer the periods: the measured divisor `l` exists and the positive period follows from the pulse component with `a ∣ N`, `h ∣ P` and the leading carrier on `a`, the older grid, axis, pre-change `P`-steps and arithmetic being supplied by `measured_of_pre_change` from the earlier setting under the gap `a+δ ≤ g`. The component and its carrier are not produced, no instance is constructed, and the zero-reach induction is missing. | ⚠️ Partial | `subsec:after-change` | `AfterChange.SmallSquareData.positive_period_measured`, `AfterChange.dvd_measured`, `AfterChange.small_square_of_box`, `AfterChange.measured_of_pre_change` |
| §8 Eq 8.17 | The post-change equation on three unexcluded sites, from the polarized identity on two words. | ✅ Full | `eq:post-term` | `AfterChange.post_term_of_words` |
| §8 Lem 8.4 | The rows vanish and the lag corner survives a common substitution | ✅ Full | `lem:lag-corner` | `LagMarker.lag_corner_subst`, `LagMarker.lag_corner_row` |
| §8 Lem 8.5 | Both items, the continuation of the unions past the head and the visible-grid tests | ✅ Full | `lem:lag-marker` | `LagMarker.lag_marker_vertical_subst`, `LagMarker.lag_marker_tests_subst`, `LagMarker.lag_marker_continuation`, `LagMarker.tests_of_grid` |
| §8 Eq 8.19 | The polynomial identity of the lag row | ✅ Full | `eq:lag-polynomial` | `LagMarker.lag_polynomial_union` |
| §8.10 | Fitted periods strictly before the pulse on all nonsimultaneous pairs; a completed odd profile cancels the homogeneous product at the pulse itself. The local regular and mixed equations at the pulse, and a regular equation beyond it under an assumed homogeneous cancellation, are proved; the regular period at the exact pulse follows; the mixed pulse table equation holds and the mixed period follows from the linked lists, which are not yet discharged; at positive overrun the homogeneous cancellation holds given fitted cyclic transports or weighted tests at every mixed site, the old-mean transport input follows from per-grade old and leading comparisons, produced at small grades; the leading mean follows from the true anchor `Q`-step on an admissible private orbit; the short mirrored positive-old mean follows at small grades; on a fixed regular class the positive-old mean also holds at grades `≥P` with two excluded residues; all positive old costs on a fixed private exterior class clear, mixed orientations included, and long mixed sites clear outside two exceptional classes; short sites, the simultaneous class, the cost-zero mean, multiplier witnesses and admissibility are open. | ⚠️ Partial | `subsec:reverse-clock` | `AfterChange.reverse_fitted_period_before_pulse`, `AfterChange.reverse_prefix_at_pulse`, `AfterChange.reverse_prefix_of_arrays`, `AfterChange.reverse_cutoff_mixed`, `AfterChange.reverse_tabC_regular_period_at_pulse`, `AfterChange.reverse_fitted_of_pair_period`, `AfterChange.overrun_all_placements_of_weighted_tests`, `AfterChange.overrun_leading_mean_of_anchor_steps`, `AfterChange.overrun_short_mirror_mean_from_measured_small`, `AfterChange.higher_partner_short_positive_private_mean` |
| §8 Lem 8.6 | Extension at a noncoincident grade in the current common variables, preserving earlier carrier costs, opposite costs through the lag, and regular pairs at the tested grade | ✅ Full | `lem:late-extension` | `Layers.late_extension_pair`, `Closeout.late_extension_instance` |
| §8 Eq 8.35 | The turned cap identity | ✅ Full | `eq:turn-cap` | `EquationsEarly.turn_cap` |
| §8 Lem 8.7 | The physical-window entrance at the first lag and the free-contact comparisons at grid part zero. The exterior and length inductions are not proved. | ⚠️ Partial | `lem:short-return` | `ShortReturn.window_at_pitch`, `ShortReturn.grid_part_zero_contact_at_pitch` |
| §9 Lem 9.1 | Equal slab squares and the chart from the covered placement family. In the cap application the last successor is obtained from the unit column and stopped continuation. Other physical placement and far-end comparisons are still inputs. | ⚠️ Partial | `lem:short-slab` | `Slab.Window.short_slab_of_windows`, `Slab.Window.short_slab_of_cap_windows` |
| §9 Lem 9.2 | The whole lemma, with agreement only on the two slab squares | ✅ Full | `lem:slab-corner` | `SmallRes.slab_corner_local` |
| §9 Eq 9.3 | The corner factor, through the unique varying corner | ✅ Full | `eq:corner-factor` | `Slab.slab_corner`, `corner_factor` |
| §9 Lem 9.3 | The positioned row, from the ordered subtractions of the lemma | ✅ Full | `lem:positioned-row` | `Slab.positioned_row` |
| §9 Lem 9.5 | Both assertions; no instance of the combined hypotheses is exhibited | ✅ Full | `lem:stopped-power` | `Closeout.stopped_power_lemma` |
| §9.8 | Positive-grade descent and the remaining grade-zero triple on true fitted placements. The small regular zeros and the least active split still need producers. | ⚠️ Partial | `subsec:equal-head` | `CyclicPass.physical_positive_descent_canonical`, `CyclicPass.final_grade_zero_triple` |
| §9.8 | The width-zero lag marker and the exceptional carrier zero at `i+n=D+t`: pivot, last column, `d ∣ D`, visible grid and vertical zeros are derived from strict and leading support, the true coequal lag, minimum weight and the grade-zero list period. The proper-opening quotient comparison follows on the same pair turned, with `p ∣ Q`, reach zero, leading reads and proper transfer derived; literal vanishing of the substituted opposite triangle, the positive opening, a nonzero carrier owner, measured `p`-steps, the odd `d`-cycle and the physical support, minimum and period hypotheses are inputs. | ⚠️ Partial | `subsec:equal-head` | `CyclicPass.small_regular_exceptional_zero`, `CyclicPass.small_regular_pivot_and_vertical`, `CyclicPass.small_opening_exceptional_zero`, `CyclicPass.small_reads_exceptional_zero` |
| §9.8 | The regular split at the final step: a private split with nonzero level sum and, for a least actual private carrier below `p` off `d` with shift off `d`, two genuine smaller carrier zeros and a contradiction through the grade-zero increment. The least moving regular carrier in the first period is excluded without assuming carrier zeros below it, and the mixed case `d ∣ r` contradicts given regular products paid at all fitting positions. From the initial private `d`-window profile the exclusion holds at every fitting start, which discharges the mixed premise. At tiny mixed width the offset closes when `d≤2n`, given the proper-opening comparison. For `2n<d` the endpoint is a coequal span-`d` cap quotient, which vanishes given half-turn, direct and turned template exclusions; these are not proved. The mate overrun closes when `n≤d` or the missing arc is at most `gcd(K,u)`; no zero-fit or a larger missing arc remains, and cycle examples show periods and geometry alone do not exclude either. At age zero the produced minimum reduces to positive overrun, a grade-zero short window or a mixed width below `d`, none of which is closed. The width and shift conditions, the ordinary-geometry zeros and the positive descent are missing. At a true stabilized minimum the branch with no zero fit is excluded and a remaining mover sits on the true lag, with one transverse coefficient still owed. | ⚠️ Partial | `subsec:equal-head` | `CyclicPass.final_regular_fitted_contradiction`, `CyclicPass.final_small_zeros_from_actual`, `CyclicPass.final_mixed_fitted_contradiction`, `CyclicPass.final_mixed_fitted_of_regular`, `CyclicPass.final_minimum_fitted_boundary_only`, `CyclicPass.final_tiny_high_offset_from_opening`, `CyclicPass.final_cap_zero_of_contact_exclusions`, `CyclicPass.final_frequency_minimum_fit_or_arc`, `CyclicPass.final_independent_zero_fit`, `CyclicPass.final_independent_actual_lag_transverse` |
| §9 Lem 9.6 | The last possible short item, all three items | ✅ Full | `lem:holder-price` | `Closeout.holder_item1_spacing`, `Closeout.holder_item2_spacing`, `Layers.holder_item3` |
| §11 Lem 11.1 | Retained-slab comparisons, long-item alignment, the high-reach transfer of moving arms near actual ends, and on the protected zero-offset non-grid branch the equality of the measured `u<b` moving sum between parent and canonical entries in one deepest derivative domain. Both weighted arms also transfer across two independent long matched derivative domains under fitted local rows and columns. On the grid column with `t≢c mod d`, the paired grade-zero contact also cancels on two long domains. For positive grades `u≡X mod d` the class sum of the lost ordered fiber cancels on two matched domains. With nonlost grades added, the whole positive-grade ordered mean vanishes on common domains under fitted and nonterminal conditions. For `T≥b` a nonwrapping fiber gives equality of the ambient canonical targets on two fixed domains. The same equality holds for every `c<T`, including `c<T<b`, under those placement premises. The mixed equality also holds on wrapping active fibers, whose existence is algebraic. Independently selected domains give the mixed equality for `T≥b` when both targets are nonzero; the zero-versus-nonzero orientations leave a terminal-border residual. Variable domains, `t≡c`, arbitrary domain selection, root-versus-item, the tail `u≥b`, on-grid columns, the low descent and the full chart remain open. | ⚠️ Partial | `lem:two-offsets` | `Offsets.natural_free_slab_corners`, `Offsets.long_interval_placements`, `Offsets.long_weighted_mixed_arms_of_higher`, `Offsets.long_protected_pair_sum`, `Offsets.long_cross_pair_sum`, `Offsets.long_grid_paired_contact`, `Offsets.long_grid_all_lost_ordered_mean`, `Offsets.long_grid_positive_ordered_mean`, `Offsets.long_grid_high_compared`, `Offsets.short_high_compared`, `Offsets.wrap_compared`, `Offsets.exists_long_test_ordered_pair`, `Offsets.zero_target_comparison_cases` |
| §11 Lem 11.2 | All assertions of the lemma, assuming the data of the lowest diagonals | ✅ Full | `lem:whole-layer` | `SmallRes.whole_layer_full`, `Coequal.lowest_equation` |
| §11 Eq 11.11 | Assuming the measured top lists, `d ∣ E ∣ p` with the projected `E`-period below `E`, for `Q ≥ 2p` and for `Q = p`. The caps, physical samples and chart of the case are not derived from this. | ✅ Full | `eq:projected-gcd` | `Induction.noDrop_projected_period`, `Induction.noDrop_projected_firstSite` |
| §11.8 | Both tied phase branches run through the full high grade range on the actual commonly changed tables, with the lower normalizations and post fields produced from the raw tied inputs and without requiring the two periods to agree. On the complete-grid branch of the restart the strict old grid, the pivot at `t=d` and the age bounds are derived. The restart failure branches and the raw physical entrance data remain; unequal-total entrances are separate. | ⚠️ Partial | `subsec:first-grid` | `FirstGrid.tied_physical_all_grades`, `FirstGrid.tied_selected_to_all_grades`, `FirstGrid.tied_distinct_selected_to_all_grades`, `FirstGrid.tied_selected_grid_to_all_grades` |
| §11 Lem 11.3 | From the measured cycles, the lag, post rows and grids, and, according to the case, the paired lag error or the reflected landing, which are not all derived from two words | ⚠️ Partial | `lem:lag-slice` | `Offsets.Arrays.lag_slice` |
| §11 Lem 11.4 | Both end pieces, with the union, intersection and reversal of the heads | ✅ Full | `lem:cap-input` | `Layers.cap_input_words`, `Caps.heads_union_inter`, `Caps.heads_reverse` |
| §11 Lem 11.5 | Stated in full, not proved. Interior and opening identities and the class-summed mean; on a matched width-`b+c` leaf both gauges are one through `c`, from `CapLists`, parent bounded reach, `d ∣ A`, parent span `t+c` and `b ∣ t`. At the crossing placement `x+s<t≤x+T` the moving arms clip to zero and the ordered fixed-arm identity follows from an actual cap pair, a natural head and ambient reach. In the branch `x+s<t`, `x+T≥t+c` the fixed arms clip too and the ordered derivative is zero. In the contact range `J+s+v=t+c` the grade reduces to its fixed terms. Fixed entries at terminal contact clip or compare on the same cap from parent reach. Arms of two caps at stops differing by a multiple of `b` compare up to two specific fixed entries. The continuation gives the ambient derivative equation, and at grade zero both fixed entries agree. Far weighted terms agree at every terminal contact grade, conditional on the common profile and a stop. With common cap profiles both derivatives vanish and the quadratic terms agree on a fitted continuation. From a `CapSetting` seed the used profiles and reach are inherited and positive terminal contact needs no stop or initial witness. The opposite exterior gives the actual ambient ordered equation and turned fixed arm, older arms removed only at negative grades. At positive width exterior quadratics agree from two cap seeds, and the exact-cut ordered sums agree without units or cutoff; at `J<t` four short stops pay the heat cutoff; they are built for a swapped seed with common or maximal closings; the opposite-cap seed carries the negated profile and its signed comparison is open. Ambient reach, full older support, longer or noncrossing landings, the opening multiplier, those fixed entries and the derivative and quadratic comparison, other comparisons between placements, other landing positions, the exterior placement, other leaf positions and the ordered template are missing. | ⚠️ Partial | `lem:two-caps` | `Placements.TwoCapsStatement`, `Placements.TwoCapsGauge.interior`, `Placements.TwoCapsLeafMean.physical_leaf_regular`, `Placements.TwoCapsLeafMean.physical_leaf_exceptional`, `Placements.TwoCapsLeafGauge.one_sided_measured`, `Placements.TwoCapsTurnedGauge.both_end_parent_gauges`, `Placements.TwoCapsEndTests.actual_cap_boundary_test`, `Placements.TwoCapsFixedArms.crossing_zero`, `Placements.TwoCapsContact.actual_terminal_contact`, `Placements.TwoCapsContactCompare.terminal_contact_dichotomy`, `Placements.TwoCapsTranslatedContact.paired_terminal_contact`, `Placements.TwoCapsFarClosing.zero_grade_stopped_contact`, `Placements.TwoCapsFarPositive.positive_stopped_contact`, `Placements.TwoCapsContactDerivative.terminal_ordered_comparison`, `Placements.TwoCapsContactProfiles.seed_terminal_ordered`, `Placements.TwoCapsOppositeExterior.actual_opposite_exterior`, `Placements.TwoCapsExteriorLowUnits.paired_exact_cut_ordered` |
| §12 Lem 12.1 | Reach of the older rows | ❌ Missing | `lem:older-reach` | — |
| §13 Lem 13.1 | The period at a displaced boundary | ✅ Full | `lem:cap-period` | `Clocks.StripRows.cap_period_strip` |
| §14 Eq 14.7 | The fitted landing and terminal skew correction; the last-square identity from the physical square and the leading-walk residue; one concrete tied far site (values 96, 24, 6) from a previously paid first active step. In the symbolic `H=0` tied case with no positive earlier age, the fitted leading walk and the last square follow from a family of landing bridges, which is assumed and is stronger than anything the paper states. The stronger single-square bridge is replaced by coverage through a chain of safe squares, which reaches the anchor and closes the concrete case; uniform reachability for every active shift is assumed. For the tie with no positive earlier age, reachability and the last square are proved uniformly when the leading grid `h` has `h∣t∣p` and `h∤r`. The case `t∤p` is also covered with `h∣t`, `h∣p`, under an `X`-grade gap on `(m,m+r)` whose supply from the paper is not established. The gap is replaced by first-pulse and `h`-grid inputs, whose word-level producer is missing. The data are carried to one actual changed carrier; normalization restarts end with a complete grid, a failure at `h∣s` (private with a proper `p`-step; inactive mixed terms follow from actual cycle reads; the first-divisible regular class mean is proved off the companion residue `r≡R mod h`, whose companion pairing reduces to an unpaid weighted scalar obstruction), or an off-`h` failure where the tied square holds. That producer and the actual-layer premises remain open. | ⚠️ Partial | `eq:nonpositive-square` | `ChangeWords.fitted_grid_landing`, `ChangeWords.last_square_from_physical_sum`, `Induction.Guard.tied_far_from_original_probe`, `Induction.Guard.tied_last_square_of_bridges`, `Induction.Guard.tied_last_square_of_safe_reach`, `Induction.Guard.tied_four_phase_last_square`, `Induction.Guard.tied_uniform_last_square`, `Induction.Guard.tied_wrap_last_square`, `Induction.Guard.tied_last_square_of_first_pulse_grid`, `Induction.Carrier.tied_restart`, `Induction.Carrier.tied_inactive_regular_mean_of_whole_layer` |
| §16 Lem 16.1 | The empty-width, zero-displacement auxiliary chart and the zero-displacement chart when the least period equals the tested pitch are proved. The other placement inputs remain open. | ⚠️ Partial | `lem:center-reading` | `CellComp.aux_empty_chart`, `CellComp.center_bounds_total` |
| §17 Lem 17.2 | In the single-period natural-head case, the first two strips and the stationary transition on all four headings. The other physical placements remain open. | ⚠️ Partial | `lem:physical-window` | `natural_window`, `natural_window_of_copies` |
| §17 Lem 17.3 | The full conclusion, assuming the measured profiles, restricted growth, both forms of the center reading, `thm:first-mark` at smaller spans and the cap-input data | ⚠️ Partial | `lem:narrow-reference` | `CellComp.narrow_reference`, `CellComp.private_row_shift` |
| §18 Eq 18.5 | Both support lines hold on the reached physical word tables in the signed case `H<t`, from the cycle and site data, the generation of the older column, the proper pulse profile off simultaneous pairs, the zero-grade band and grade data, and the true lag of the two words. Post rows and a period at the lag are not assumed. The other orders still require their physical inputs. | ⚠️ Partial | `eq:projected-band` | `TermWindows.Cycle.projected_band_through_overrun_words`, `TermWindows.LagSetting.bandAt_lag`, `TermWindows.projected_band_pure_words`, `TermWindows.Cycle.projected_band_words_of_signed_profile` |
| §18 Lem 18.1 | The actual selected positive primary and least period supply the original stop, with the same selected cycle, the leading gcd q₀, both grids, the fitted period and its two true blanks, and with the exact first attaining date and first stop on the same tables. | ✅ Full | `lem:original-stop` | `OriginalStop.select_actual_primary_stop`, `OriginalStop.selected_primary_original_stop_with_dates` |
| §20 | Matching by component functions and the general finite component-count product, without the connected power-of-two formula. | ✅ Full | `sec:components` | `Components.cellSchur_eq_iff_components`, `Components.ncard_mates` |
| §20 Eq 20.1 | The number of mates | ⚠️ Partial | `eq:component-count` | `Components.ncard_mates`, `Components.ncard_mates_two_pow` |
| §21 Lem 21.2 | Invariants of a color tableau representation | ✅ Full | `lem:color-rank` | `Components.finrank_invariants_spechtRep` |
| §21 Eq 21.1 | Multiplicities of straight shapes | ✅ Full | `eq:integer-multiplicities` | `Components.spechtMod_equiv_sum_straight` |
| §21 Eq 21.2 | Kostka numbers and descents | ✅ Full | `eq:descent-content` | `Components.kostka_eq_sum_descentCount` |
| §21 Eq 21.3 | The descent probes are proved by subset induction; the explicit signed subset identity and general ribbon coarsening expansion are not formalized. | ❌ Missing | `eq:cut-inversion` | — |
| App. A Eq A.1 | The four edited words | ✅ Full | `eq:four-edits` | `Induction.closedWord_four_edits'` |
| App. A Eq A.2 | The loss product | ✅ Full | `eq:loss-product` | `Induction.loss_product` |
| App. A Eq A.3 | The overlap of the edits | ✅ Full | `eq:edit-overlap` | `Induction.support_eq_overlap` |
| App. B Lem B.1 | Addition of colors on a finite nontrivial cyclic group. | ✅ Full | `lem:colors` | `colors` |
| App. B Lem B.2 | Addition of mixed colors | ✅ Full | `lem:mixed-colors` | `mixed_colors` |
| App. B Lem B.3 | Separation of two cyclic lists | ✅ Full | `lem:cyclic-separation` | `cyclic_separation` |
| App. C Eq C.1 | Inclusive occupied-label counts are transported on the actual residue classes through the span. | ✅ Full | `eq:slot-ranks` | `Grids.slot_counts` |
| App. C Lem C.2 | The exact divisor on shorter nonrotations | ✅ Full | `lem:smaller-grid` | `Cited.smallerGridProved` |
| App. C Lem C.3 | Connectivity and the increment assertion, turns included | ✅ Full | `lem:primitive-graph` | `Cited.primitiveGraphProved`, `Cited.primitiveIncrementProved` |
| App. C Eq C.6 | The inverse of a strict sort | ✅ Full | `eq:inverse-sort` | `PhaseCoords.SortForm.inverse_sort` |
| App. C Lem C.4 | The rectangular turn | ✅ Full | `lem:rectangular-turn` | `Grids.rectangular_turn`, `Grids.turnHankel_surjective` |
| App. D Eq D.2 | Motion through the true terminal on the rational space of `eq:first-insertion`: a solution exists for every rational list and depends linearly and injectively on it. | ✅ Full | `eq:motion` | `exists_motion`, `exists_rationalMotion`, `exists_rationalMotion_linear` |
| App. D Lem D.2 | The space has a rational basis of nonzero signed indicators with disjoint supports, and both sign comparisons hold. | ✅ Full | `lem:sign-installations` | `exists_signed_basis_of_firstInsertion`, `sign_opposite_installed`, `sign_direct_installed`, `Closeout.sign_direct_installed_common`, `exists_rational_signed_basis_of_firstInsertion` |
| App. D Eq D.3 | The opposite sign identity | ✅ Full | `eq:sign-opposite` | `sign_opposite_of_firstInsertion` |
| App. D Eq D.4 | The direct sign identity | ✅ Full | `eq:sign-direct` | `sign_direct` |
| App. D Eq D.7 | For two coequal color installations on a symmetric pure erasure, both difference lists are odd with disjoint supports, have motions, and satisfy the mixed insertion, with nonvanishing for nonliteral and nonturned colors. `eq:positioned-signs` is not included. | ✅ Full | `eq:mixed-insertion` | `SmallRes.mixed_entrance` |
| App. D Lem D.3 | Both assertions, reading a symmetric pure double as a pitch and a phase that carries both sites, off which the supports and the list are constant | ⚠️ Partial | `lem:complementary-sites` | `complementaryTest`, `complementary_double` |
| App. E Lem E.2 | Strict end-strip copies on both words and their turns for a short owner, and for a calibrated long item with the nested-width bound. The descent and chart are not derived. | ⚠️ Partial | `lem:wrapped-copy` | `Wrapped.wrapped_leaf_end_copies`, `Wrapped.strict_end_copies_of_long` |
| App. F Lem F.1 | The prior period at fitted placements on the lists of a facing comparison, with the kernel reading derived from the period of `Y` below `b` and the windows only included. That period at positive reach, the window inclusions on both words, the losses at `e<l<i` (or the mask data `LossPaid`, produced only on one diagram from one level `a=z` with `p≤Q+1` and, on the turned word, giving `p=R+n+v`; a true-date `p=n+v` consumer holds given the full turned post row at date `n`, which is not produced; a later turned row transports to early columns `l≥R`, and low factors leave only `l<min(R,δ)`; the original chain kills the leading coefficient needed for `R>0`; a two-level head gives `p=n+v` for `0<v<R`, and is produced from selected rows only in the branch `b=col`, which holds iff the source divides `c`; more than two levels leave a third row, the exactly-two divisible branch pays `p=n+v` directly, any finite chain with spaced rows given every upper Ending, and the first overlapping pair given a suffix zero row, leaving `l<min(R,δ)`; a longer suffix zero row restricts, but the old post blocks reusing the two-row chain, and at `v=R` a measured continuation equality pays the suffix row, from a real word match or a witnessed companion discrepancy, itself produced by a turned two-row `Ending` with a second column allowing only corner exceptions, under stop, translation and inclusion hypotheses) and the column inputs are assumed; the joint hypotheses are unwitnessed. | ⚠️ Partial | `lem:force-stop` | `DescLoad.prior_period_of_facing`, `DescLoad.readsFacing_columnProfile`, `DescLoad.prior_period_of_placed_low`, `DescLoad.prior_period_of_zero_rows` |
| App. F Eq F.8 | The descending load | ✅ Full | `eq:descending-load` | `DescLoad.descending_load`, `descending_load_mem`, `gap_common_prefix` |
| App. F Lem F.2 | For two gap windows of one length on one connected word, under the cut, short-item and low-coefficient assumptions, the row difference lies in the stated span, the rows agree up to multiples when the low load vanishes, and both ending thresholds hold. Unequal whole stops still need padding to a common window. | ⚠️ Partial | `lem:stopped-suffix` | `Forces.stopped_rows_agree`, `Forces.rows_diff_mem_span`, `Forces.rows_eq_of_multiples`, `Forces.rows_vanish_of_eq`, `Forces.rows_end_or_eq`, `Forces.bottom_row_eq` |
| App. F Lem F.3 | The row of a short window, assuming leading alignment, the word shape and the other facts that come from the column data | ⚠️ Partial | `lem:short-window-row` | `LagMarker.short_window_row` |
| App. F Eq F.20 | The post row and its force | ✅ Full | `eq:post-row` | `postRow`, `postForce` |
| App. F Eq F.23 | The zero-coefficient comparison is proved for fitted rows and placed windows. The affine comparison at nonzero coefficient needs a physical continuation proof. | ⚠️ Partial | `eq:post-functional` | `DescLoad.entry_eq_of_rows`, `DescLoad.entry_eq_of_window` |
| App. F Lem F.4 | Fitted zero-prefix cases and the measured ending-line continuation are formalized. The paper permits nonzero low-letter prefix coefficients; the generic Lean assembly still asks that they vanish. The wide low-coefficient comparison and the actual placement inputs remain open. | ⚠️ Partial | `lem:whole-force` | `Forces.closeSetting_of_placed_endings`, `Forces.whole_force_close`, `LastColumn.WholeForceStatement` |

## Differences from the paper

- In the largest-pitch lemma the outer of the mate is read from the mate's words on the slots of the
  chart of the first word, and the independence of the port values is obtained from transcendence
  degree.
- The second inclusion of the direct sign identity is obtained at a regular value of the parameter,
  with no change of source coordinates and no limit.
- The test for complementary sites is carried from the outer to the double through the determinant
  identity, by a route shorter than the paper's.
- In the smaller grid, the two-slot bound for the restored masks comes from a companion lemma, not from
  the template count of the strips.

## Dependencies

This development imports shared modules outside the paper’s `lean/` directory.

| Component | Used by | Description |
| --- | --- | --- |
| `Shields.Algebra.BigOperators.Finset` | Transitive via `Shields.Combinatorics.Young.LGVInvolution` | An involution defined only off a subpredicate |
| `Shields.Combinatorics.Young.ElementarySymmetric` | `GluingCore.DualEvaluation`, `SkewCornerDescent.ElementaryAlphabetBridge`, `SkewGluing.DualEvaluation` | The elementary symmetric function as a sum over subsets |
| `Shields.Combinatorics.Young.JacobiTrudi` | `SkewRestorationClock.Domino.RowCount`, `SkewRestorationClock.Domino.SkewCount` | The Jacobi–Trudi determinant, and the minors of a Toeplitz matrix |
| `Shields.Combinatorics.Young.LGVInvolution` | Transitive via `Shields.Combinatorics.Young.LGVMixed`, `Shields.Combinatorics.Young.LGVOddResidue`, `Shields.Combinatorics.Young.LGVTableau` | The Lindström–Gessel–Viennot involution at every number of rows |
| `Shields.Combinatorics.Young.LGVMixed` | Transitive via `Shields.Combinatorics.Young.LGVOddTableau` | The cancellation for the mixed crossing predicate |
| `Shields.Combinatorics.Young.LGVOddPaths` | Transitive via `Shields.Combinatorics.Young.LGVOddResidue` | Lindström–Gessel–Viennot paths over an odd alphabet |
| `Shields.Combinatorics.Young.LGVOddResidue` | Transitive via `Shields.Combinatorics.Young.LGVMixed` | The branching sum at `m` mixed paths |
| `Shields.Combinatorics.Young.LGVOddTableau` | `GluingCore.DualEvaluation`, `SkewCornerDescent.UniversalOmegaSchur`, `SkewGluing.DualEvaluation` | The mixed alphabet at `m` rows |
| `Shields.Combinatorics.Young.LGVPaths` | Transitive via `Shields.Combinatorics.Young.LGVInvolution`, `Shields.Combinatorics.Young.LGVOddPaths` | Lindström–Gessel–Viennot: paths, words, and the cancellation at two paths |
| `Shields.Combinatorics.Young.LGVSelection` | Transitive via `Shields.Combinatorics.Young.LGVInvolution` | Selecting the first crossing of a family of paths |
| `Shields.Combinatorics.Young.LGVTableau` | `CornerGluing.SchurBridge`, `GluingCore.SchurBridge`, `SkewGluing.SchurBridge`, `SkewRestorationClock.Domino.RowCount`, `SkewRestorationClock.Domino.SkewCount`, `SkewRibbonCoarsenings.RibbonSchur` | Lindström–Gessel–Viennot at every number of rows: families of paths and skew tableaux |
| `Shields.Combinatorics.Young.SchurPolynomial` | Transitive via `Shields.Combinatorics.Young.SkewSchurPolynomial.Basic` | Schur polynomials from semistandard Young tableaux |
| `Shields.Combinatorics.Young.SkewCells` | Transitive via `Shields.Combinatorics.Young.LGVOddTableau`, `Shields.Combinatorics.Young.LGVTableau` | The cells of a skew shape, and its rows and columns as words |
| `Shields.Combinatorics.Young.SkewSchurPolynomial` | `GluingCore.Transpose`, `SkewGluing.Transpose` | Skew Schur polynomials and the supersymmetric hook criterion |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Basic` | Transitive via `Shields.Combinatorics.Young.SkewSchurPolynomial`, `Shields.Combinatorics.Young.SkewSchurPolynomial.Super` | Skew Young diagrams, skew tableaux, and the skew Schur polynomial |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Index` | Transitive via `Shields.Combinatorics.Young.SkewSchurPolynomial` | The index dictionary: the hook criterion as a packing rule on a row set |
| `Shields.Combinatorics.Young.SkewSchurPolynomial.Super` | Transitive via `Shields.Combinatorics.Young.SkewSchurPolynomial`, `Shields.Combinatorics.Young.SkewSchurPolynomial.Index` | Super skew Schur functions and the supersymmetric hook criterion |
| `Shields.LinearAlgebra.Matrix.BlockMono` | Transitive via `Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor` | Permutations that split `Fin N` into a monotone block and its complement |
| `Shields.LinearAlgebra.Matrix.CauchyBinet` | `SkewJacobiNegative.Overlaps.ShiftedDeterminant` | The Cauchy–Binet formula and the discrete Andréief identity |
| `Shields.LinearAlgebra.Matrix.DesnanotJacobi` | `CornerGluing.Irreducibility`, `GluingCore.Irreducibility`, `SkewCofactorIndependence.CornerMinors`, `SkewCoframeRigidity.CapRecognition.Basic`, `SkewCoframeRigidity.RowCap.Exchange`, `SkewCornerDescent.Matrix.HessenbergBoundaryCondensation`, `SkewCornerDescent.Matrix.SharedCore`, `SkewGluing.Irreducibility`, `SkewJacobiNegative.CornerMinors`, `SkewRibbonPeriod.Aligned.Conormal.ChainStep`, `SkewRibbonRecognition.Completion.LineDodgson` | Desnanot–Jacobi condensation |
| `Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor` | `SkewRibbonRecognition.Completion.JacobiFinset` | Jacobi's complementary-minor identity |
| `Shields.LinearAlgebra.Matrix.ToeplitzLower` | `SkewRestorationClock.PhysicalPoleTensor` | Lower-triangular Toeplitz matrices |
| `Shields.LinearAlgebra.Matrix.TotallyNonneg.Basic` | Transitive via `Shields.Combinatorics.Young.LGVInvolution`, `Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor`, `Shields.LinearAlgebra.Matrix.ToeplitzLower` | Matrices all of whose minors are nonnegative |
| `Shields.LinearAlgebra.Matrix.TotallyNonneg.Reciprocal` | `SkewRestorationClock.PhysicalRawShift` | The reciprocal of a totally nonnegative power series |
| `Vendor.AlgebraicCombinatorics.DeterminantsBasic` | `SkewBoundaryReconstruction.MongeMinors`, `SkewCofactorIndependence.Base.MongeMinors`, `SkewCofactorIndependence.WeightedReadings`, `SkewJacobiNegative.Base.MongeMinors`, `SkewJacobiNegative.WeightedReadings` | Determinants: Basic Properties; [AlgebraicCombinatorics](https://github.com/facebookresearch/algebraic-combinatorics) at `b6022318` |
| `Vendor.AlgebraicCombinatorics.FPS.ExpLog` | Transitive via `Vendor.AlgebraicCombinatorics.FPS.NonIntegerPowers` | Exponentials and Logarithms of Formal Power Series; [AlgebraicCombinatorics](https://github.com/facebookresearch/algebraic-combinatorics) at `b6022318` |
| `Vendor.AlgebraicCombinatorics.FPS.InfiniteProducts` | Transitive via `Vendor.AlgebraicCombinatorics.FPS.ExpLog` | Infinite Products of Formal Power Series; [AlgebraicCombinatorics](https://github.com/facebookresearch/algebraic-combinatorics) at `b6022318` |
| `Vendor.AlgebraicCombinatorics.FPS.Limits` | Transitive via `Vendor.AlgebraicCombinatorics.FPS.InfiniteProducts` | Limits of Formal Power Series; [AlgebraicCombinatorics](https://github.com/facebookresearch/algebraic-combinatorics) at `b6022318` |
| `Vendor.AlgebraicCombinatorics.FPS.NonIntegerPowers` | `SkewCornerDescent.Matrix.FormalLogProduct` | Non-integer Powers of Formal Power Series; [AlgebraicCombinatorics](https://github.com/facebookresearch/algebraic-combinatorics) at `b6022318` |
| `Vendor.AlgebraicCombinatorics.FPS.XnEquivalence` | Transitive via `Vendor.AlgebraicCombinatorics.FPS.Limits` | x^n-Equivalence of Formal Power Series; [AlgebraicCombinatorics](https://github.com/facebookresearch/algebraic-combinatorics) at `b6022318` |
| `Vendor.AlgebraicCombinatorics.Permutations.Basics` | Transitive via `Vendor.AlgebraicCombinatorics.SymmetricFunctions.Definitions` | Basic definitions, transpositions, cycles and involutions; [AlgebraicCombinatorics](https://github.com/facebookresearch/algebraic-combinatorics) at `b6022318` |
| `Vendor.AlgebraicCombinatorics.SymmetricFunctions.Definitions` | `CornerGluing.AlphabetSeparation`, `GluingCore.DualEvaluation`, `SkewGluing.DualEvaluation` | Definitions and Examples of Symmetric Polynomials; [AlgebraicCombinatorics](https://github.com/facebookresearch/algebraic-combinatorics) at `b6022318` |

## License

Code is made available under the MIT license (see `LICENSE.txt`), or as otherwise noted in the
comments of the file.  The vendored modules under `_lean_shared/Vendor` are the latter: each keeps
its upstream header.

This directory is also subject to the patent and trademark terms in the LICENSE.txt at the root of
the repository.

## References

1. J. Shields, *Marked compositions of Schur-equivalent skew diagrams at a given pitch*, preprint,
   2026. [doi:10.5281/zenodo.25154773](https://doi.org/10.5281/zenodo.25154773)
2. J. Shields, *Common divisors and restoration at a given pitch for skew Schur functions*, preprint,
   2026. [doi:10.5281/zenodo.25297319](https://doi.org/10.5281/zenodo.25297319)

Refer to the paper for references.
