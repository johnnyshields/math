-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/AxiomCheckB.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Reduction.Arithmetic
import SkewRibbonPeriod.Reduction.IntegerExit
import SkewRibbonPeriod.Reduction.Defs
import SkewRibbonPeriod.Reduction.Reduction
import SkewRibbonPeriod.Reduction.NonlineExit
import SkewRibbonPeriod.Reduction.RegroupIdentity
import SkewRibbonPeriod.Reduction.RegroupLower
import SkewRibbonPeriod.Reduction.RowLayer
import SkewRibbonPeriod.Reduction.ColumnProfile
import SkewRibbonPeriod.Reduction.RowLayerColumn
import SkewRibbonPeriod.Reduction.RibbonNatives
import SkewRibbonPeriod.Reduction.RibbonPhases
import SkewRibbonPeriod.Reduction.RibbonComposite
import SkewRibbonPeriod.Reduction.RibbonClassification
import SkewRibbonPeriod.Reduction.CoreChartCases
import SkewRibbonPeriod.Reduction.RowAxis
import SkewRibbonPeriod.Reduction.LineEntry
import SkewRibbonPeriod.Reduction.ColumnToRow
import SkewRibbonPeriod.Reduction.LineEntryI
import SkewRibbonPeriod.Reduction.RibbonProfile
import SkewRibbonPeriod.Reduction.RibbonRows
import SkewRibbonPeriod.Reduction.RibbonDecomp
import SkewRibbonPeriod.Reduction.LineEntryIII
import SkewRibbonPeriod.Reduction.CoreChartCasesB
import SkewRibbonPeriod.Reduction.RegroupRow
import SkewRibbonPeriod.Reduction.NonlineExitCaseA
import SkewRibbonPeriod.Reduction.CoprimeExit
import SkewRibbonPeriod.Reduction.FreshDescent.Statement
import SkewRibbonPeriod.Reduction.FreshDescent.FreshDivides
import SkewRibbonPeriod.Reduction.FreshDescent.QuotientEq
import SkewRibbonPeriod.Reduction.FreshDescent.Strip
import SkewRibbonPeriod.Reduction.FreshDescent.Transfer
import SkewRibbonPeriod.Reduction.FreshDescent.Step
import SkewRibbonPeriod.Reduction.FreshDescent.Descent
import SkewRibbonPeriod.Reduction.FreshDescent.LineShape
import SkewRibbonPeriod.Reduction.FreshDescent.OneLine
import SkewRibbonPeriod.Reduction.OuterIndependentMin
import SkewRibbonPeriod.Reduction.RibbonMixed
import SkewRibbonPeriod.Reduction.CoreChartAll
import SkewRibbonPeriod.Reduction.ExitsAll
import SkewRibbonPeriod.Reduction.CoincidentExits
import SkewRibbonPeriod.Reduction.MixedCore
import SkewRibbonPeriod.Reduction.MixedRegroupWire
import SkewRibbonPeriod.Geometry.Arithmetic
import SkewRibbonPeriod.Geometry.Propagation
import SkewRibbonPeriod.Geometry.PropagationStep
import SkewRibbonPeriod.Geometry.CompositeCoding
import SkewRibbonPeriod.Reduction.CoincidentParts
import SkewRibbonPeriod.Reduction.FreshDescent.Chain
import SkewRibbonPeriod.Reduction.FreshDescent.ChainDefs
import SkewRibbonPeriod.Reduction.ZeroOffsetDescent
import SkewRibbonPeriod.Reduction.CoincidentCoreChain
import SkewRibbonPeriod.Reduction.CoincidentClock
import SkewRibbonPeriod.Reduction.BandComponents
import SkewRibbonPeriod.Reduction.CounterpartCorner
import SkewRibbonPeriod.Reduction.ReductionLift
import SkewRibbonPeriod.Reduction.BandSingle
import SkewRibbonPeriod.Reduction.ReductionEmpty
import SkewRibbonPeriod.Reduction.PortLocalize
import SkewRibbonPeriod.Reduction.IndicatorAxis
import SkewRibbonPeriod.Reduction.StairSeam
import SkewRibbonPeriod.Reduction.CoprimeCuts
import SkewRibbonPeriod.Reduction.IndicatorCuts
import SkewRibbonPeriod.Reduction.ReductionSeam
import SkewRibbonPeriod.Reduction.PortClass

/-!
# Axiom guards for the reduction and geometry modules

Pins the axiom footprint of every theorem of the `SkewRibbonPeriod.Reduction` and
`SkewRibbonPeriod.Geometry` modules.

Sorry-free.
-/

open SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.aligned_reference_span' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.aligned_reference_span

/-- info: 'SkewRibbonPeriod.aligned_reference_outer_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.aligned_reference_outer_ge

/-- info: 'SkewRibbonPeriod.aligned_outer_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.aligned_outer_count

/-- info: 'SkewRibbonPeriod.integer_exit_score_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.integer_exit_score_lt

/-- info: 'SkewRibbonPeriod.row_length_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.row_length_dvd

/-- info: 'SkewRibbonPeriod.col_period_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.col_period_dvd

/-- info: 'SkewRibbonPeriod.col_period_not_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.col_period_not_dvd

/-- info: 'SkewRibbonPeriod.coprime_row_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coprime_row_dvd

/-- info: 'SkewRibbonPeriod.regroup_period' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroup_period

/-- info: 'SkewRibbonPeriod.regroup_weight' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroup_weight

/-- info: 'SkewRibbonPeriod.nonline_exit_span_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.nonline_exit_span_ge

/-- info: 'SkewRibbonPeriod.width_div_period' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.width_div_period

/-- info: 'SkewRibbonPeriod.marks_exhaust' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.marks_exhaust

/-- info: 'SkewRibbonPeriod.hard_domain_of_gcd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hard_domain_of_gcd

/-- info: 'SkewRibbonPeriod.lower_full_jlower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lower_full_jlower

/-- info: 'SkewRibbonPeriod.integer_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.integer_exit

/-- info: 'SkewRibbonPeriod.Comparison.q_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Comparison.q_pos

/-- info: 'SkewRibbonPeriod.Comparison.q_lt_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Comparison.q_lt_p

/-- info: 'SkewRibbonPeriod.reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction

/-- info: 'SkewRibbonPeriod.key_period_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.key_period_eq

/-- info: 'SkewRibbonPeriod.connected_of_isChartOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.connected_of_isChartOf

/-- info: 'SkewRibbonPeriod.nonline_outer_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.nonline_outer_exit

/-- info: 'SkewRibbonPeriod.regroup_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroup_compose

/-- info: 'SkewRibbonPeriod.content_mem_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.content_mem_E

/-- info: 'SkewRibbonPeriod.mem_compose_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_compose_row

/-- info: 'SkewRibbonPeriod.lower_copy_regroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lower_copy_regroup

/-- info: 'SkewRibbonPeriod.narrow_regroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.narrow_regroup

/-- info: 'SkewRibbonPeriod.rowLayer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowLayer_eq

/-- info: 'SkewRibbonPeriod.SameUpToAT.toFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.SameUpToAT.toFn

/-- info: 'SkewRibbonPeriod.SameFnUpToAT.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.SameFnUpToAT.trans

/-- info: 'SkewRibbonPeriod.SameFnUpToAT.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.SameFnUpToAT.refl

/-- info: 'SkewRibbonPeriod.period_toNat_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_toNat_pos

/-- info: 'SkewRibbonPeriod.fresh_period_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fresh_period_dvd

/-- info: 'SkewRibbonPeriod.cellSchur_compose_or_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellSchur_compose_or_rotate

/-- info: 'SkewRibbonPeriod.quotient_functions_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.quotient_functions_eq

/-- info: 'SkewRibbonPeriod.span_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.span_gamma

/-- info: 'SkewRibbonPeriod.reassociation_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reassociation_period

/-- info: 'SkewRibbonPeriod.strip_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.strip_fresh

/-- info: 'SkewRibbonPeriod.key_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.key_period

/-- info: 'SkewRibbonPeriod.fresh_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fresh_transport

/-- info: 'SkewRibbonPeriod.connected_of_chart_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.connected_of_chart_parent

/-- info: 'SkewRibbonPeriod.period_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_ge_two

/-- info: 'SkewRibbonPeriod.SameUpToAT.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.SameUpToAT.trans

/-- info: 'SkewRibbonPeriod.dvd_iff_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.dvd_iff_toNat

/-- info: 'SkewRibbonPeriod.FullFiberClass.of_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.FullFiberClass.of_lower

/-- info: 'SkewRibbonPeriod.descent_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.descent_step

/-- info: 'SkewRibbonPeriod.card_eq_of_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_eq_of_schur

/-- info: 'SkewRibbonPeriod.fresh_descent_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fresh_descent_aux

/-- info: 'SkewRibbonPeriod.fresh_descent_of_oneLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fresh_descent_of_oneLine

/-- info: 'SkewRibbonPeriod.line_mark_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.line_mark_shape

/-- info: 'SkewRibbonPeriod.lat_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lat_fst

/-- info: 'SkewRibbonPeriod.lat_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lat_snd

/-- info: 'SkewRibbonPeriod.cell_mem_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cell_mem_compose

/-- info: 'SkewRibbonPeriod.not_mixed_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.not_mixed_of_line

/-- info: 'SkewRibbonPeriod.exists_two_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_two_cells

/-- info: 'SkewRibbonPeriod.quotient_native_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.quotient_native_line

/-- info: 'SkewRibbonPeriod.isRow_of_translate_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isRow_of_translate_subset

/-- info: 'SkewRibbonPeriod.isCol_of_translate_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isCol_of_translate_subset

/-- info: 'SkewRibbonPeriod.translate_origin_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.translate_origin_subset

/-- info: 'SkewRibbonPeriod.inner_line_of_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.inner_line_of_composite

/-- info: 'SkewRibbonPeriod.natAbs_eq_toNat'' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.natAbs_eq_toNat'

/-- info: 'SkewRibbonPeriod.int_gcd_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.int_gcd_eq

/-- info: 'SkewRibbonPeriod.card_quotient_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_quotient_lt

/-- info: 'SkewRibbonPeriod.oneLine_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.oneLine_left

/-- info: 'SkewRibbonPeriod.TerminalLine.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.TerminalLine.symm

/-- info: 'SkewRibbonPeriod.freshDescentOneLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.freshDescentOneLine

/-- info: 'SkewRibbonPeriod.fresh_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fresh_descent

/-- info: 'SkewRibbonPeriod.horizon_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.horizon_bounds

/-- info: 'SkewRibbonPeriod.shortened_span' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.shortened_span

/-- info: 'SkewRibbonPeriod.private_comparison_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.private_comparison_range

/-- info: 'SkewRibbonPeriod.spliceUpper_subset_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.spliceUpper_subset_range

/-- info: 'SkewRibbonPeriod.spliceLower_subset_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.spliceLower_subset_range

/-- info: 'SkewRibbonPeriod.mem_spliceUpper_u' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_spliceUpper_u

/-- info: 'SkewRibbonPeriod.mem_spliceLower_u' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_spliceLower_u

/-- info: 'SkewRibbonPeriod.card_spliceUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_spliceUpper

/-- info: 'SkewRibbonPeriod.card_spliceLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_spliceLower

/-- info: 'SkewRibbonPeriod.splice_span_sminus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.splice_span_sminus

/-- info: 'SkewRibbonPeriod.splice_span_splus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.splice_span_splus

/-- info: 'SkewRibbonPeriod.periodic_iterate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.periodic_iterate

/-- info: 'SkewRibbonPeriod.Periodic.group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Periodic.group

/-- info: 'SkewRibbonPeriod.isSingletonAt_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isSingletonAt_rotate

/-- info: 'SkewRibbonPeriod.hasT_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hasT_rotate

/-- info: 'SkewRibbonPeriod.hasT_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hasT_group

/-- info: 'SkewRibbonPeriod.diagLo_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.diagLo_antitranspose

/-- info: 'SkewRibbonPeriod.diagHi_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.diagHi_antitranspose

/-- info: 'SkewRibbonPeriod.wordA_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wordA_antitranspose

/-- info: 'SkewRibbonPeriod.wordB_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wordB_antitranspose

/-- info: 'SkewRibbonPeriod.isSingletonAt_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isSingletonAt_antitranspose

/-- info: 'SkewRibbonPeriod.hasT_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hasT_antitranspose

/-- info: 'SkewRibbonPeriod.hasT_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hasT_compose

/-- info: 'SkewRibbonPeriod.natPos_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.natPos_block

/-- info: 'SkewRibbonPeriod.hasPhases_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hasPhases_bounds

/-- info: 'SkewRibbonPeriod.holesA_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.holesA_bounds

/-- info: 'SkewRibbonPeriod.holesB_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.holesB_bounds

/-- info: 'SkewRibbonPeriod.compose_nonhole_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compose_nonhole_A

/-- info: 'SkewRibbonPeriod.compose_nonhole_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compose_nonhole_B

/-- info: 'SkewRibbonPeriod.compose_holes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compose_holes

/-- info: 'SkewRibbonPeriod.compose_slotFormula_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compose_slotFormula_A

/-- info: 'SkewRibbonPeriod.compose_slotFormula_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compose_slotFormula_B

/-- info: 'SkewRibbonPeriod.compose_const_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compose_const_A

/-- info: 'SkewRibbonPeriod.compose_const_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compose_const_B

/-- info: 'SkewRibbonPeriod.isSingletonAt_iff_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isSingletonAt_iff_height

/-- info: 'SkewRibbonPeriod.compose_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compose_singleton

/-- info: 'SkewRibbonPeriod.exists_hasPhases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_hasPhases

/-- info: 'SkewRibbonPeriod.hasT_propagation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hasT_propagation

/-- info: 'SkewRibbonPeriod.column_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.column_profile

/-- info: 'SkewRibbonPeriod.row_layer_column_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.row_layer_column_dvd

/-- info: 'SkewRibbonPeriod.CoreChartPairR2.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.CoreChartPairR2.terminal

/-- info: 'SkewRibbonPeriod.CoreChartPairR2.coprime_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.CoreChartPairR2.coprime_axis

/-- info: 'SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span

/-- info: 'SkewRibbonPeriod.card_eq_span_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_eq_span_of_line

/-- info: 'SkewRibbonPeriod.native_ribbon_of_core_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.native_ribbon_of_core_line

/-- info: 'SkewRibbonPeriod.coprime_natives_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coprime_natives_ribbon

/-- info: 'SkewRibbonPeriod.diag_singleton_of_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.diag_singleton_of_ribbon

/-- info: 'SkewRibbonPeriod.phases_of_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.phases_of_ribbon

/-- info: 'SkewRibbonPeriod.markKind_ne_coincident_of_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.markKind_ne_coincident_of_ribbon

/-- info: 'SkewRibbonPeriod.diag_singleton_of_ribbon'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.diag_singleton_of_ribbon'

/-- info: 'SkewRibbonPeriod.interior_eq_empty_of_classRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.interior_eq_empty_of_classRows

/-- info: 'SkewRibbonPeriod.ribbon_compose_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_compose_empty

/-- info: 'SkewRibbonPeriod.ribbon_compose_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_compose_row

/-- info: 'SkewRibbonPeriod.interior_translate_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.interior_translate_eq_empty

/-- info: 'SkewRibbonPeriod.comparison_false_of_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.comparison_false_of_ribbon

/-- info: 'SkewRibbonPeriod.comparison_false_empty_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.comparison_false_empty_mark

/-- info: 'SkewRibbonPeriod.comparison_false_row_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.comparison_false_row_outer

/-- info: 'SkewRibbonPeriod.ribbonPeriodAgreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbonPeriodAgreement

/-- info: 'SkewRibbonPeriod.coreDiagram_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreDiagram_translate

/-- info: 'SkewRibbonPeriod.core_chart_of_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_of_a

/-- info: 'SkewRibbonPeriod.coreChartPair_of_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreChartPair_of_a

/-- info: 'SkewRibbonPeriod.ribbon_compose_row_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_compose_row_ord

/-- info: 'SkewRibbonPeriod.profile_rows_zero_iff_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.profile_rows_zero_iff_row

/-- info: 'SkewRibbonPeriod.exists_rowMark_of_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_rowMark_of_row

/-- info: 'SkewRibbonPeriod.chart_schur_of_isChartOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chart_schur_of_isChartOf

/-- info: 'SkewRibbonPeriod.terminal_row_outer_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.terminal_row_outer_row

/-- info: 'SkewRibbonPeriod.terminal_row_outer_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.terminal_row_outer_column

/-- info: 'SkewRibbonPeriod.isLine_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isLine_translate

/-- info: 'SkewRibbonPeriod.isLine_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isLine_antitranspose

/-- info: 'SkewRibbonPeriod.isLine_of_sameFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isLine_of_sameFn

/-- info: 'SkewRibbonPeriod.SameFnUpToAT.symm'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.SameFnUpToAT.symm'

/-- info: 'SkewRibbonPeriod.line_entry_i_terminal_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.line_entry_i_terminal_row

/-- info: 'SkewRibbonPeriod.column_to_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.column_to_row

/-- info: 'SkewRibbonPeriod.sameFn_line_of_sameUpToAT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.sameFn_line_of_sameUpToAT

/-- info: 'SkewRibbonPeriod.JointBelow.toJLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.JointBelow.toJLower

/-- info: 'SkewRibbonPeriod.phase_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.phase_eq

/-- info: 'SkewRibbonPeriod.core_chart_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_distinct

/-- info: 'SkewRibbonPeriod.core_chart_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_collapse

/-- info: 'SkewRibbonPeriod.coreChartPair_distinct_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreChartPair_distinct_collapse

/-- info: 'SkewRibbonPeriod.coreChartPair_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreChartPair_distinct

/-- info: 'SkewRibbonPeriod.line_entry_core_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.line_entry_core_line

/-- info: 'SkewRibbonPeriod.line_entry_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.line_entry_i

/-- info: 'SkewRibbonPeriod.interior_empty_of_core_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.interior_empty_of_core_line

/-- info: 'SkewRibbonPeriod.line_entry_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.line_entry_ii

/-- info: 'SkewRibbonPeriod.Comparison.not_dvd_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Comparison.not_dvd_int

/-- info: 'SkewRibbonPeriod.lineEntry_caseA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lineEntry_caseA

/-- info: 'SkewRibbonPeriod.lineEntryII_caseA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lineEntryII_caseA

/-- info: 'SkewRibbonPeriod.profile_xi_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.profile_xi_zero_eq

/-- info: 'SkewRibbonPeriod.ribbon_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_profile

/-- info: 'SkewRibbonPeriod.dvd_of_period_ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.dvd_of_period_ratio

/-- info: 'SkewRibbonPeriod.terminal_ribbon_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.terminal_ribbon_rows

/-- info: 'SkewRibbonPeriod.interior_empty_of_gaps_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.interior_empty_of_gaps_zero

/-- info: 'SkewRibbonPeriod.interior_empty_of_profile_gaps_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.interior_empty_of_profile_gaps_zero

/-- info: 'SkewRibbonPeriod.ribbon_row_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_row_decomp

/-- info: 'SkewRibbonPeriod.interior_antitranspose_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.interior_antitranspose_eq_empty

/-- info: 'SkewRibbonPeriod.ribbon_col_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_col_decomp

/-- info: 'SkewRibbonPeriod.rows_dvd_of_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rows_dvd_of_schur_eq

/-- info: 'SkewRibbonPeriod.ribbon_of_sameFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_of_sameFn

/-- info: 'SkewRibbonPeriod.decomp_of_sameFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.decomp_of_sameFn

/-- info: 'SkewRibbonPeriod.line_entry_iii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.line_entry_iii

/-- info: 'SkewRibbonPeriod.gcd_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.gcd_data

/-- info: 'SkewRibbonPeriod.nonline_outer_exit_caseA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.nonline_outer_exit_caseA

/-- info: 'SkewRibbonPeriod.vH_rowCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.vH_rowCells

/-- info: 'SkewRibbonPeriod.regroupInst_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroupInst_row

/-- info: 'SkewRibbonPeriod.markKind_distinct_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.markKind_distinct_W

/-- info: 'SkewRibbonPeriod.at_case_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.at_case_a

/-- info: 'SkewRibbonPeriod.W_nonempty_of_case_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.W_nonempty_of_case_b

/-- info: 'SkewRibbonPeriod.core_chart_distinct_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_distinct_ord

/-- info: 'SkewRibbonPeriod.core_chart_collapse_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_collapse_ord

/-- info: 'SkewRibbonPeriod.coreChartPair_distinct_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreChartPair_distinct_ord

/-- info: 'SkewRibbonPeriod.coreChartPair_distinct_collapse_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreChartPair_distinct_collapse_ord

/-- info: 'SkewRibbonPeriod.exit_of_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exit_of_decomp

/-- info: 'SkewRibbonPeriod.parent_row_of_outer_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.parent_row_of_outer_row

/-- info: 'SkewRibbonPeriod.coprime_exit_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coprime_exit_distinct

/-- info: 'SkewRibbonPeriod.W_eq_empty_of_markKind_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.W_eq_empty_of_markKind_empty

/-- info: 'SkewRibbonPeriod.markKind_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.markKind_cases

/-- info: 'SkewRibbonPeriod.coprime_exit_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coprime_exit_ord

/-- info: 'SkewRibbonPeriod.outerIndependentMinimality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.outerIndependentMinimality

/-- info: 'SkewRibbonPeriod.interior_rotate_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.interior_rotate_eq_empty

/-- info: 'SkewRibbonPeriod.isRowDiagram_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isRowDiagram_rotate

/-- info: 'SkewRibbonPeriod.ribbon_compose_row_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_compose_row_d

/-- info: 'SkewRibbonPeriod.ribbon_compose_row_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_compose_row_mixed

/-- info: 'SkewRibbonPeriod.ribbon_compose_row_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_compose_row_any

/-- info: 'SkewRibbonPeriod.comparison_false_row_outer_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.comparison_false_row_outer_any

/-- info: 'SkewRibbonPeriod.W_nonempty_of_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.W_nonempty_of_mixed

/-- info: 'SkewRibbonPeriod.markKind_distinct_of_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.markKind_distinct_of_mixed

/-- info: 'SkewRibbonPeriod.not_mixed_of_ne_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.not_mixed_of_ne_distinct

/-- info: 'SkewRibbonPeriod.core_chart_distinct_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_distinct_all

/-- info: 'SkewRibbonPeriod.coreChartPair_distinct_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreChartPair_distinct_all

/-- info: 'SkewRibbonPeriod.coreChartPair_distinct_collapse_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreChartPair_distinct_collapse_all

/-- info: 'SkewRibbonPeriod.coreChartPair_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreChartPair_all

/-- info: 'SkewRibbonPeriod.regroupAt_of_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroupAt_of_ord

/-- info: 'SkewRibbonPeriod.regroupAt_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroupAt_of_pos

/-- info: 'SkewRibbonPeriod.lineEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lineEntry

/-- info: 'SkewRibbonPeriod.nonlineOuterExit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.nonlineOuterExit

/-- info: 'SkewRibbonPeriod.coprimeExit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coprimeExit

/-- info: 'SkewRibbonPeriod.reduction_of_exits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_exits

/-- info: 'SkewRibbonPeriod.nonline_outer_exit_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.nonline_outer_exit_any

/-- info: 'SkewRibbonPeriod.line_entry_ii_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.line_entry_ii_all

/-- info: 'SkewRibbonPeriod.not_mixed_of_coincident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.not_mixed_of_coincident

/-- info: 'SkewRibbonPeriod.W_nonempty_of_coincident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.W_nonempty_of_coincident

/-- info: 'SkewRibbonPeriod.two_coincident_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.two_coincident_exit

/-- info: 'SkewRibbonPeriod.two_coincident_exit_of_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.two_coincident_exit_of_sync

/-- info: 'SkewRibbonPeriod.coincidentEntry_of_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincidentEntry_of_ribbon

/-- info: 'SkewRibbonPeriod.mixedCoreChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mixedCoreChart

/-- info: 'SkewRibbonPeriod.reduction_of_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_entries

/-- info: 'SkewRibbonPeriod.regroupMixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroupMixed

/-- info: 'SkewRibbonPeriod.reduction_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_inputs

/-- info: 'SkewRibbonPeriod.hasP_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hasP_compose

/-- info: 'SkewRibbonPeriod.height_compose_coin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.height_compose_coin

/-- info: 'SkewRibbonPeriod.height_compose_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.height_compose_empty

/-- info: 'SkewRibbonPeriod.hasP_propagation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hasP_propagation

/-- info: 'SkewRibbonPeriod.compose_row_words_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compose_row_words_periodic

/-- info: 'SkewRibbonPeriod.ReaderFrame.span_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ReaderFrame.span_eq

/-- info: 'SkewRibbonPeriod.ReaderFrame.words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ReaderFrame.words

/-- info: 'SkewRibbonPeriod.ReaderFrame.toReaderData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ReaderFrame.toReaderData

/-- info: 'SkewRibbonPeriod.hasPHeights_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hasPHeights_of_core

/-- info: 'SkewRibbonPeriod.HasPHeights.rotate_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.HasPHeights.rotate_of

/-- info: 'SkewRibbonPeriod.HasPHeights.antitranspose_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.HasPHeights.antitranspose_of

/-- info: 'SkewRibbonPeriod.hasPHeights_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hasPHeights_of_chain

/-- info: 'SkewRibbonPeriod.hasPHeights_of_core_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hasPHeights_of_core_chain

/-- info: 'SkewRibbonPeriod.lowCorner_of_hasPHeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lowCorner_of_hasPHeights

/-- info: 'SkewRibbonPeriod.coincident_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincident_heights

/-- info: 'SkewRibbonPeriod.readerData_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.readerData_of_source

/-- info: 'SkewRibbonPeriod.coincidentEntryOfRibbon_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincidentEntryOfRibbon_of_parts

/-- info: 'SkewRibbonPeriod.twoCoincidentEntry_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.twoCoincidentEntry_of_parts

/-- info: 'SkewRibbonPeriod.reduction_of_coincident_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_coincident_parts

/-- info: 'SkewRibbonPeriod.HasPHeights.group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.HasPHeights.group

/-- info: 'SkewRibbonPeriod.descent_step_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.descent_step_data

/-- info: 'SkewRibbonPeriod.fresh_descent_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fresh_descent_chain

/-- info: 'SkewRibbonPeriod.fresh_descent'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fresh_descent'

/-- info: 'SkewRibbonPeriod.TerminalAt.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.TerminalAt.symm

/-- info: 'SkewRibbonPeriod.DescentStep.period_eq'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.DescentStep.period_eq'

/-- info: 'SkewRibbonPeriod.DescentStep.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.DescentStep.symm

/-- info: 'SkewRibbonPeriod.DescentChain.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.DescentChain.symm

/-- info: 'SkewRibbonPeriod.DescentChain.one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.DescentChain.one_le

/-- info: 'SkewRibbonPeriod.DescentChain.dvd_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.DescentChain.dvd_period

/-- info: 'SkewRibbonPeriod.oneLine_left_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.oneLine_left_chain

/-- info: 'SkewRibbonPeriod.freshDescentOneLine_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.freshDescentOneLine_chain

/-- info: 'SkewRibbonPeriod.reassociation_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reassociation_key

/-- info: 'SkewRibbonPeriod.reassociation_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reassociation_width

/-- info: 'SkewRibbonPeriod.strip_fresh_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.strip_fresh_width

/-- info: 'SkewRibbonPeriod.DescentStep.width_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.DescentStep.width_zero

/-- info: 'SkewRibbonPeriod.fullNormalizer_killed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fullNormalizer_killed

/-- info: 'SkewRibbonPeriod.derivation_mul_of_killed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.derivation_mul_of_killed

/-- info: 'SkewRibbonPeriod.toNat_period_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.toNat_period_mul

/-- info: 'SkewRibbonPeriod.xi_eq_zero_of_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.xi_eq_zero_of_mixed

/-- info: 'SkewRibbonPeriod.readoutOuter_derivs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.readoutOuter_derivs

/-- info: 'SkewRibbonPeriod.composite_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.composite_covariance

/-- info: 'SkewRibbonPeriod.composite_offset_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.composite_offset_zero

/-- info: 'SkewRibbonPeriod.zeroOffsetOrd_of_readoutOffset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeroOffsetOrd_of_readoutOffset

/-- info: 'SkewRibbonPeriod.isRow_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isRow_antitranspose

/-- info: 'SkewRibbonPeriod.isColumn_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isColumn_antitranspose

/-- info: 'SkewRibbonPeriod.IsLine.of_sameUpToAT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.IsLine.of_sameUpToAT

/-- info: 'SkewRibbonPeriod.le_of_wDeriv_hPos_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.le_of_wDeriv_hPos_eq_zero

/-- info: 'SkewRibbonPeriod.cellSchur_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellSchur_line

/-- info: 'SkewRibbonPeriod.width_eq_zero_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.width_eq_zero_of_line

/-- info: 'SkewRibbonPeriod.W_eq_empty_of_width_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.W_eq_empty_of_width_zero

/-- info: 'SkewRibbonPeriod.interior_parent_empty_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.interior_parent_empty_line

/-- info: 'SkewRibbonPeriod.ZeroOffsetChain.translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ZeroOffsetChain.translate

/-- info: 'SkewRibbonPeriod.zeroOffsetChain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeroOffsetChain_base

/-- info: 'SkewRibbonPeriod.zeroOffsetChain_of_descentChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeroOffsetChain_of_descentChain

/-- info: 'SkewRibbonPeriod.interior_empty_of_sameUpToAT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.interior_empty_of_sameUpToAT

/-- info: 'SkewGluing.OrdinaryFold.SlotWords.exists_root_outer_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewGluing.OrdinaryFold.SlotWords.exists_root_outer_phases

/-- info: 'SkewRibbonPeriod.core_chart_coin_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_coin_phases

/-- info: 'SkewRibbonPeriod.coreDiagram_of_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreDiagram_of_transport

/-- info: 'SkewRibbonPeriod.interior_coreDiagram_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.interior_coreDiagram_eq_empty

/-- info: 'SkewRibbonPeriod.not_dvd_of_coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.not_dvd_of_coprime

/-- info: 'SkewRibbonPeriod.coreChain_of_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreChain_of_frame

/-- info: 'SkewRibbonPeriod.coincidentCoreChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincidentCoreChain

/-- info: 'SkewRibbonPeriod.reduction_of_coincident_parts_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_coincident_parts_chain

/-- info: 'SkewRibbonPeriod.hallDer_eq_pDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hallDer_eq_pDeriv

/-- info: 'SkewRibbonPeriod.readoutMap_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.readoutMap_C

/-- info: 'SkewRibbonPeriod.schurInvolution_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.schurInvolution_C

/-- info: 'SkewRibbonPeriod.clockDer_schurInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clockDer_schurInvolution

/-- info: 'SkewRibbonPeriod.clock_of_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clock_of_readout

/-- info: 'SkewRibbonPeriod.line_chart_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.line_chart_clock

/-- info: 'SkewRibbonPeriod.clock_of_lineCharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clock_of_lineCharge

/-- info: 'SkewRibbonPeriod.cellSchur_of_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellSchur_of_transport

/-- info: 'SkewRibbonPeriod.span_of_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.span_of_transport

/-- info: 'SkewRibbonPeriod.ClockEquation.of_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ClockEquation.of_function

/-- info: 'SkewRibbonPeriod.clockEquation_of_counterpart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clockEquation_of_counterpart

/-- info: 'SkewRibbonPeriod.coincidentClock_of_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincidentClock_of_charge

/-- info: 'SkewRibbonPeriod.reduction_of_coincident_parts_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_coincident_parts_charge

/-- info: 'SkewRibbonPeriod.DescentStep.width_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.DescentStep.width_le

/-- info: 'SkewRibbonPeriod.offset_eq_of_cellSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.offset_eq_of_cellSchur

/-- info: 'SkewRibbonPeriod.isOrdinary_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isOrdinary_rotate

/-- info: 'SkewRibbonPeriod.readoutOffset_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.readoutOffset_rotate

/-- info: 'SkewRibbonPeriod.isOrdinary_of_xi_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isOrdinary_of_xi_ne_zero

/-- info: 'SkewRibbonPeriod.schurInvolution_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.schurInvolution_ne_zero

/-- info: 'SkewRibbonPeriod.abs_offset_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.abs_offset_of_line

/-- info: 'SkewRibbonPeriod.readoutMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.readoutMap_injective

/-- info: 'SkewRibbonPeriod.xi_eq_zero_of_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.xi_eq_zero_of_compose

/-- info: 'SkewRibbonPeriod.descent_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.descent_charge

/-- info: 'SkewRibbonPeriod.readoutOffset_case_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.readoutOffset_case_a

/-- info: 'SkewRibbonPeriod.readoutOffset_case_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.readoutOffset_case_b

/-- info: 'SkewRibbonPeriod.core_chart_a_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_a_offset

/-- info: 'SkewRibbonPeriod.core_chart_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_offset

/-- info: 'SkewRibbonPeriod.frame_core_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.frame_core_chart

/-- info: 'SkewRibbonPeriod.counterpart_unsigned_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpart_unsigned_charge

/-- info: 'SkewRibbonPeriod.readoutOuter_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.readoutOuter_line

/-- info: 'SkewRibbonPeriod.lineCharge_of_unsigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lineCharge_of_unsigned

/-- info: 'SkewRibbonPeriod.readoutOffset_eq_zero_of_coincident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.readoutOffset_eq_zero_of_coincident

/-- info: 'SkewRibbonPeriod.sign_of_offset_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.sign_of_offset_zero

/-- info: 'SkewRibbonPeriod.coincidentCounterpartCharge_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincidentCounterpartCharge_of

/-- info: 'SkewRibbonPeriod.coincidentClock_of_line_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincidentClock_of_line_sign

/-- info: 'SkewRibbonPeriod.reduction_of_counterpart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_counterpart

/-- info: 'SkewRibbonPeriod.frame_height_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.frame_height_two

/-- info: 'SkewRibbonPeriod.height_band_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.height_band_eq

/-- info: 'SkewRibbonPeriod.exists_interior_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_interior_of_height

/-- info: 'SkewRibbonPeriod.bandComponents_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.bandComponents_nonempty

/-- info: 'SkewRibbonPeriod.coincident_bands_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincident_bands_nonempty

/-- info: 'SkewRibbonPeriod.coincidentMarkedClass_of_bandClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincidentMarkedClass_of_bandClass

/-- info: 'SkewRibbonPeriod.reduction_of_band_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_band_class

/-- info: 'SkewRibbonPeriod.exists_component_span_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_component_span_of_dvd

/-- info: 'SkewRibbonPeriod.not_lowCorner_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.not_lowCorner_of_dvd

/-- info: 'SkewRibbonPeriod.component_dvd_cellSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.component_dvd_cellSchur

/-- info: 'SkewRibbonPeriod.lowCorner_of_cellSchur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lowCorner_of_cellSchur_eq

/-- info: 'SkewRibbonPeriod.corner_transport_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.corner_transport_skew

/-- info: 'SkewRibbonPeriod.wide_outer_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wide_outer_row

/-- info: 'SkewRibbonPeriod.wide_phase_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wide_phase_lt

/-- info: 'SkewRibbonPeriod.cellSchur_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellSchur_row
