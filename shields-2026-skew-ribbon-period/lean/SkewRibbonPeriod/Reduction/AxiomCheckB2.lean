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
import SkewRibbonPeriod.Reduction.ReductionFrame
import SkewRibbonPeriod.Reduction.ClassPorts
import SkewRibbonPeriod.Reduction.ClassTopSeam

/-!
# Axiom guards for the reduction modules, continued

Pins the axiom footprint of the theorems of the `SkewRibbonPeriod.Reduction` modules not pinned
in `AxiomCheckB`.

Sorry-free.
-/

open SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.lineCharge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lineCharge_one

/-- info: 'SkewRibbonPeriod.counterpart_lowCorners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpart_lowCorners

/-- info: 'SkewRibbonPeriod.counterpart_width_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpart_width_dvd

/-- info: 'SkewRibbonPeriod.distinct_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.distinct_data

/-- info: 'SkewRibbonPeriod.counterpartCharge_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpartCharge_side

/-- info: 'SkewRibbonPeriod.coincidentCounterpartCharge_of_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincidentCounterpartCharge_of_two

/-- info: 'SkewRibbonPeriod.reduction_of_line_outer_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_line_outer_two

/-- info: 'SkewRibbonPeriod.outer_ribbon_of_lowCorner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.outer_ribbon_of_lowCorner

/-- info: 'SkewRibbonPeriod.counterpart_outer_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpart_outer_ribbon

/-- info: 'SkewRibbonPeriod.counterpartLineOuterTwo_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpartLineOuterTwo_of

/-- info: 'SkewRibbonPeriod.reduction_of_ribbon_line_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_ribbon_line_two

/-- info: 'SkewRibbonPeriod.reduction_of_lift_ribbon_line_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_lift_ribbon_line_two

/-- info: 'SkewRibbonPeriod.det_bandMatV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_bandMatV

/-- info: 'SkewRibbonPeriod.ySol_vecMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ySol_vecMul

/-- info: 'SkewRibbonPeriod.det_borderMatV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_borderMatV

/-- info: 'SkewRibbonPeriod.seamSum_last_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seamSum_last_cut

/-- info: 'SkewRibbonPeriod.seamSum_scale_ports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seamSum_scale_ports

/-- info: 'SkewRibbonPeriod.seam_class_specialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seam_class_specialize

/-- info: 'SkewRibbonPeriod.seamSum_indicator_eq_ribQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seamSum_indicator_eq_ribQ

/-- info: 'SkewRibbonPeriod.cellSchur_ribbon_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellSchur_ribbon_seam

/-- info: 'SkewRibbonPeriod.coincidentBandClass_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincidentBandClass_of_parts

/-- info: 'SkewRibbonPeriod.reduction_of_lift_band_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_lift_band_parts

/-- info: 'SkewRibbonPeriod.lo_lt_hi_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lo_lt_hi_of_tail

/-- info: 'SkewRibbonPeriod.frame_height_two_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.frame_height_two_at

/-- info: 'SkewRibbonPeriod.band_height_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.band_height_two

/-- info: 'SkewRibbonPeriod.reach_of_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reach_of_contents

/-- info: 'SkewRibbonPeriod.band_component_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.band_component_unique

/-- info: 'SkewRibbonPeriod.bandSingleComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.bandSingleComponent

/-- info: 'SkewRibbonPeriod.reduction_of_lift_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_lift_indicator

/-- info: 'SkewRibbonPeriod.reduction_of_lift_ribbon_line_two_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_lift_ribbon_line_two_empty

/-- info: 'SkewRibbonPeriod.reduction_of_lift_indicator_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_lift_indicator_empty

/-- info: 'SkewRibbonPeriod.seam_side_reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seam_side_reduce

/-- info: 'SkewRibbonPeriod.seam_indicator_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seam_indicator_eq

/-- info: 'SkewRibbonPeriod.localization_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.localization_quotient

/-- info: 'SkewRibbonPeriod.periodic_ribbons_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.periodic_ribbons_axis

/-- info: 'SkewRibbonPeriod.stairBorder_eq_borderMatV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.stairBorder_eq_borderMatV

/-- info: 'SkewRibbonPeriod.det_chartMatP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_chartMatP

/-- info: 'SkewRibbonPeriod.ribQ_coprime_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribQ_coprime_periodic

/-- info: 'SkewRibbonPeriod.homogeneousComponent_two_ribQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.homogeneousComponent_two_ribQ

/-- info: 'SkewRibbonPeriod.const_of_two_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.const_of_two_periods

/-- info: 'SkewRibbonPeriod.component_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.component_shift

/-- info: 'SkewRibbonPeriod.source_shift_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.source_shift_mem

/-- info: 'SkewRibbonPeriod.classCuts_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.classCuts_periodic

/-- info: 'SkewRibbonPeriod.indicatorWhole_of_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.indicatorWhole_of_seam

/-- info: 'SkewRibbonPeriod.reduction_of_lift_seam_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_lift_seam_empty

/-- info: 'SkewRibbonPeriod.class_seam_localize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.class_seam_localize

/-- info: 'SkewRibbonPeriod.indicatorSeamEquality_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.indicatorSeamEquality_of

/-- info: 'SkewRibbonPeriod.indicatorWhole_of_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.indicatorWhole_of_halves

/-- info: 'SkewRibbonPeriod.chart_shift_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chart_shift_mem

/-- info: 'SkewRibbonPeriod.reduction_of_lift_seam_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_lift_seam_frame

/-- info: 'SkewRibbonPeriod.not_dvd_pderiv_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.not_dvd_pderiv_span

/-- info: 'SkewRibbonPeriod.cellSchur_eq_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellSchur_eq_of_dvd

/-- info: 'SkewRibbonPeriod.ribQ_of_indic_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribQ_of_indic_seam

/-- info: 'SkewRibbonPeriod.ribQ_classCuts_eq_of_ports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribQ_classCuts_eq_of_ports

/-- info: 'SkewRibbonPeriod.source_band_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.source_band_single

/-- info: 'SkewRibbonPeriod.counterpartOf_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpartOf_skew

/-- info: 'SkewRibbonPeriod.classSeamEquality_of_ports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.classSeamEquality_of_ports

/-- info: 'SkewRibbonPeriod.seamSum_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seamSum_delta

/-- info: 'SkewRibbonPeriod.portC_mul_seamSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.portC_mul_seamSum

/-- info: 'SkewRibbonPeriod.seamSum_eq_of_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seamSum_eq_of_forms

/-- info: 'SkewRibbonPeriod.cellSchur_counterpart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellSchur_counterpart

/-- info: 'SkewRibbonPeriod.classSeamPorts_of_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.classSeamPorts_of_top

/-- info: 'SkewRibbonPeriod.classSeamEquality_of_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.classSeamEquality_of_top

/-- info: 'SkewRibbonPeriod.indicatorSeamEquality_of_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.indicatorSeamEquality_of_top

/-- info: 'SkewRibbonPeriod.counterpartClassPeriodic_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpartClassPeriodic_of_shift

/-- info: 'SkewRibbonPeriod.indicatorSeamEquality_of_top_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.indicatorSeamEquality_of_top_shift
