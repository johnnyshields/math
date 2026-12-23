/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationTensor.ActualContinuationMasks
import SkewRestorationTensor.CanonicalContinuation
import SkewRestorationTensor.CanonicalMismatch
import SkewRestorationTensor.CanonicalPairedReadouts
import SkewRestorationTensor.CanonicalPhysicalStrips
import SkewRestorationTensor.CanonicalPropagation
import SkewRestorationTensor.CanonicalPropagationMeasurements
import SkewRestorationTensor.CanonicalReflection
import SkewRestorationTensor.CanonicalRiseReadout
import SkewRestorationTensor.CanonicalUnionMasks
import SkewRestorationTensor.CellAdmissionExit
import SkewRestorationTensor.CellAdmissionObs
import SkewRestorationTensor.CellBorderCofactor
import SkewRestorationTensor.CellFreeRun
import SkewRestorationTensor.CellHeadLowField
import SkewRestorationTensor.CellRunEdges
import SkewRestorationTensor.CellRunRegister
import SkewRestorationTensor.CellRunStop
import SkewRestorationTensor.CellStartAdmission
import SkewRestorationTensor.CellTraceAdmission
import SkewRestorationTensor.CellWideGapCopy
import SkewRestorationTensor.CellWideGapEnd
import SkewRestorationTensor.CellWideGapEnds
import SkewRestorationTensor.CellWideGapFirst
import SkewRestorationTensor.ChartDescent
import SkewRestorationTensor.ClosedPath
import SkewRestorationTensor.ColumnRestoration
import SkewRestorationTensor.CompensatedHall
import SkewRestorationTensor.CorFiberFull
import SkewRestorationTensor.CornerComparison
import SkewRestorationTensor.CutIntervalFlags
import SkewRestorationTensor.CutTransfer
import SkewRestorationTensor.CyclicConvolution
import SkewRestorationTensor.CyclicHorizon
import SkewRestorationTensor.CyclicMeasurement
import SkewRestorationTensor.CyclicSeparation
import SkewRestorationTensor.CyclicSigns
import SkewRestorationTensor.DegenerateDivisorTest
import SkewRestorationTensor.DegenerateEndWindows
import SkewRestorationTensor.DirectFreeHeads
import SkewRestorationTensor.DiscreteSelectors
import SkewRestorationTensor.DivisorBounds
import SkewRestorationTensor.DivisorComparison
import SkewRestorationTensor.DivisorDescent
import SkewRestorationTensor.DivisorHeadline
import SkewRestorationTensor.DominoApplication
import SkewRestorationTensor.DominoChartStrips
import SkewRestorationTensor.DominoPeriodCriterion
import SkewRestorationTensor.DominoRiseReduction
import SkewRestorationTensor.EdgeLocalization
import SkewRestorationTensor.EmptyRowRestoration
import SkewRestorationTensor.EndWindowRank
import SkewRestorationTensor.ExceptionalHeadObservations
import SkewRestorationTensor.FiberClassAssembly
import SkewRestorationTensor.FieldReality
import SkewRestorationTensor.FiniteNeutralStrip
import SkewRestorationTensor.FirstMotion
import SkewRestorationTensor.FittedLiftIndependence
import SkewRestorationTensor.FreeHeads
import SkewRestorationTensor.FreeHeadsProved
import SkewRestorationTensor.GaugedHeadFlags
import SkewRestorationTensor.HeadAdmission
import SkewRestorationTensor.HeadInclusion
import SkewRestorationTensor.IncidentLowField
import SkewRestorationTensor.IncidentWindows
import SkewRestorationTensor.InnerRecovery
import SkewRestorationTensor.LargeIntervalGrid
import SkewRestorationTensor.LastPartner
import SkewRestorationTensor.LeadingSeparation
import SkewRestorationTensor.LemCellProved
import SkewRestorationTensor.LemCellWitness
import SkewRestorationTensor.LineFiber
import SkewRestorationTensor.MixedExceptionalDrives
import SkewRestorationTensor.MixedShortHeads
import SkewRestorationTensor.NeutralContinuation
import SkewRestorationTensor.NeutralRankReadout
import SkewRestorationTensor.NonribbonChain
import SkewRestorationTensor.NonribbonChainStep
import SkewRestorationTensor.NonribbonNativeSlots
import SkewRestorationTensor.NonribbonPrivateWords
import SkewRestorationTensor.NonspanningShortRibbon
import SkewRestorationTensor.PairedObservations
import SkewRestorationTensor.PairedProper
import SkewRestorationTensor.PairedShifts
import SkewRestorationTensor.PairedShiftsContract
import SkewRestorationTensor.PeriodPromotion
import SkewRestorationTensor.PeriodRankBlocks
import SkewRestorationTensor.PermanentRises
import SkewRestorationTensor.PlacedAssembly
import SkewRestorationTensor.PlacedEuler
import SkewRestorationTensor.PlacedLogReadout
import SkewRestorationTensor.PlacedPaired
import SkewRestorationTensor.PlacedSupport
import SkewRestorationTensor.PrefixSeatDimensions
import SkewRestorationTensor.PrimePitch
import SkewRestorationTensor.PrivateExtrema
import SkewRestorationTensor.PrivateLiftIndependence
import SkewRestorationTensor.ProjectionFlags
import SkewRestorationTensor.PropagationJoin
import SkewRestorationTensor.ProperGradient
import SkewRestorationTensor.ProperSquare
import SkewRestorationTensor.RepeatedUnion
import SkewRestorationTensor.RestorationAssembly
import SkewRestorationTensor.RestorationAssemblyN1
import SkewRestorationTensor.RestorationAssemblyR2
import SkewRestorationTensor.RestorationAssemblyR2Cell
import SkewRestorationTensor.RestorationAssemblyWitness
import SkewRestorationTensor.RestorationBundleWitness
import SkewRestorationTensor.RestorationProved
import SkewRestorationTensor.RibbonBlockBridge
import SkewRestorationTensor.RibbonEnergyJoin
import SkewRestorationTensor.RibbonHeadAdjoint
import SkewRestorationTensor.RibbonMateHeads
import SkewRestorationTensor.RibbonNonspanningWitness
import SkewRestorationTensor.RibbonObservations
import SkewRestorationTensor.RibbonPairedEdge
import SkewRestorationTensor.RibbonPairedSelf
import SkewRestorationTensor.RibbonPairedTrace
import SkewRestorationTensor.RibbonPositive
import SkewRestorationTensor.RibbonPrivateCount
import SkewRestorationTensor.RibbonPrivateFit
import SkewRestorationTensor.RibbonPrivateLength
import SkewRestorationTensor.RibbonReferences
import SkewRestorationTensor.RibbonRestoration
import SkewRestorationTensor.RibbonRestorationAll
import SkewRestorationTensor.RibbonSpanDichotomy
import SkewRestorationTensor.RibbonSpanningHeads
import SkewRestorationTensor.RiseJoin
import SkewRestorationTensor.RowVariation
import SkewRestorationTensor.SchurClass
import SkewRestorationTensor.ShiftContraction
import SkewRestorationTensor.ShortRibbonHeads
import SkewRestorationTensor.ShortRibbonRestoration
import SkewRestorationTensor.SourceHeadStationary
import SkewRestorationTensor.TopReachFit
import SkewRestorationTensor.WeightedActivity
import SkewRestorationTensor.WindowFlags
import SkewRestorationTensor.WindowWords

/-!
# Axiom regression checks

Pin the kernel axiom footprint of the tensor and descent results.
-/

/-- info: 'SkewRestorationTensor.signed_induction_join' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.signed_induction_join

/-- info: 'SkewRestorationTensor.mixed_subtract_of_mixed_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.mixed_subtract_of_mixed_add

/-- info: 'SkewRestorationTensor.comparable_closures_of_mixed_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.comparable_closures_of_mixed_add

/-- info: 'SkewRestorationTensor.exists_divisor_free_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.exists_divisor_free_chart

/-- info: 'SkewRestorationTensor.exists_common_divisor_free_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.exists_common_divisor_free_inner

/-- info: 'SkewRestorationTensor.prefix_finrank_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.prefix_finrank_add

/-- info: 'SkewRestorationTensor.fixed_row_elimination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.fixed_row_elimination

/-- info: 'SkewRestorationTensor.symmetric_ordered_elimination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.symmetric_ordered_elimination

/-- info: 'SkewRestorationTensor.mixed_shift_of_paired_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.mixed_shift_of_paired_response

/-- info: 'SkewRestorationTensor.midpoint_motion_of_paired_motion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.midpoint_motion_of_paired_motion

/-- info: 'SkewRestorationTensor.gauged_projection_idempotent' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.gauged_projection_idempotent

/-- info: 'SkewRestorationTensor.gauged_projection_motion' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.gauged_projection_motion

/-- info: 'SkewRestorationTensor.row_mem_priorRows_of_ungauged_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.row_mem_priorRows_of_ungauged_zero

/-- info: 'SkewRestorationTensor.row_not_mem_priorRows_of_fixed_column' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.row_not_mem_priorRows_of_fixed_column

/-- info: 'SkewRestorationTensor.row_not_mem_priorRows_iff_seat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.row_not_mem_priorRows_iff_seat

/-- info: 'SkewRestorationTensor.ClosedPath.closed_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ClosedPath.closed_path

/-- info: 'SkewRestorationTensor.ClosedPath.projected_entrance_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ClosedPath.projected_entrance_counterexample

/-- info: 'SkewRestorationTensor.ClosedPath.reflected_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ClosedPath.reflected_edge

/-- info: 'SkewRestorationTensor.ClosedPath.full_driver_exit_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ClosedPath.full_driver_exit_zero

/-- info: 'SkewRestorationTensor.ClosedPath.restricted_exit_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ClosedPath.restricted_exit_zero

/-- info: 'SkewRestorationTensor.ClosedPath.terminal_trace_of_entrance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ClosedPath.terminal_trace_of_entrance

/-- info: 'SkewRestorationTensor.two_slots_recognition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.two_slots_recognition

/-- info: 'SkewRestorationTensor.two_slots_chart_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.two_slots_chart_exit

/-- info: 'SkewRestorationTensor.chart_of_divisor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.chart_of_divisor_bounds

/-- info: 'SkewRestorationTensor.one_copy_chart_of_divisor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.one_copy_chart_of_divisor_bounds

/-- info: 'SkewRestorationTensor.translate_of_two_readings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.translate_of_two_readings

/-- info: 'SkewRestorationTensor.divisor_chart_inners_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.divisor_chart_inners_translate

/-- info: 'SkewRestorationTensor.restore_of_at_most_two_slots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.restore_of_at_most_two_slots

/-- info: 'SkewRestorationTensor.normalize_compose_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.normalize_compose_eq_iff

/-- info: 'SkewRestorationTensor.rotated_branches_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.rotated_branches_ne

/-- info: 'SkewRestorationTensor.rotate_mark_of_self_turned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.rotate_mark_of_self_turned

/-- info: 'SkewRestorationTensor.normalizedSchurClass_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.normalizedSchurClass_finite

/-- info: 'SkewRestorationTensor.normalized_marked_fiber_ncard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.normalized_marked_fiber_ncard

/-- info: 'SkewRestorationTensor.row_mark_fiber_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.row_mark_fiber_eq

/-- info: 'SkewRestorationTensor.restore_of_empty_row_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.restore_of_empty_row_inner

/-- info: 'SkewRestorationTensor.ribbon_diagonal_stationary_of_head_reflection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ribbon_diagonal_stationary_of_head_reflection

/-- info: 'SkewRestorationTensor.ribbon_two_slots_of_private_repeat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ribbon_two_slots_of_private_repeat

/-- info: 'SkewRestorationTensor.normalChart_divisorTransfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.normalChart_divisorTransfer

/-- info: 'SkewRestorationTensor.normal_common_divisor_free_inner_of_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.normal_common_divisor_free_inner_of_step

/-- info: 'SkewRestorationTensor.inner_divisor_free_of_score_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.inner_divisor_free_of_score_minimal

/-- info: 'SkewRestorationTensor.restore_of_column_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.restore_of_column_inner

/-- info: 'SkewRestorationTensor.proper_cut_interval_words_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.proper_cut_interval_words_eq

/-- info: 'SkewRestorationTensor.restore_empty_overlap_ribbon_of_private_triangles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.restore_empty_overlap_ribbon_of_private_triangles

/-- info: 'SkewRestorationTensor.paired_cut_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.paired_cut_transfer

/-- info: 'SkewRestorationTensor.ribbon_band_cut_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ribbon_band_cut_transfer

/-- info: 'SkewRestorationTensor.CyclicSigns.cyclic_translation_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.CyclicSigns.cyclic_translation_separation

/-- info: 'SkewRestorationTensor.legal_divisor_test_words' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.legal_divisor_test_words

/-- info: 'SkewRestorationTensor.legal_divisor_charts_of_actual_block_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.legal_divisor_charts_of_actual_block_test

/-- info: 'SkewRestorationTensor.legal_chart_windows_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.legal_chart_windows_test

/-- info: 'SkewRestorationTensor.legal_chart_projection_first_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.legal_chart_projection_first_window

/-- info: 'SkewRestorationTensor.legal_chart_projection_turned_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.legal_chart_projection_turned_window

/-- info: 'SkewRestorationTensor.mixed_discrete_row_probe_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.mixed_discrete_row_probe_eq

/-- info: 'SkewRestorationTensor.mixed_discrete_column_probe_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.mixed_discrete_column_probe_eq

/-- info: 'SkewRestorationTensor.mixed_discrete_domino_probe_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.mixed_discrete_domino_probe_pair

/-- info: 'SkewRestorationTensor.canonical_strips_of_chart_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.canonical_strips_of_chart_pair

/-- info: 'SkewRestorationTensor.proper_edge_motion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.proper_edge_motion

/-- info: 'SkewRestorationTensor.proper_edge_motion_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.proper_edge_motion_positive

/-- info: 'SkewRestorationTensor.fiber_class_eq_of_divisor_free_and_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.fiber_class_eq_of_divisor_free_and_step

/-- info: 'SkewRestorationTensor.normalized_class_ncard_of_fiber_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.normalized_class_ncard_of_fiber_eq

/-- info: 'SkewRestorationTensor.complete_letter_field_formally_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.complete_letter_field_formally_real

/-- info: 'SkewRestorationTensor.ordinary_chart_inner_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ordinary_chart_inner_schur_eq

/-- info: 'SkewRestorationTensor.discrete_chart_inner_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.discrete_chart_inner_recovery

/-- info: 'SkewRestorationTensor.chart_inner_schur_eq_of_mixed_corner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.chart_inner_schur_eq_of_mixed_corner

/-- info: 'SkewRestorationTensor.cyclic_exceptional_leading_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.cyclic_exceptional_leading_data

/-- info: 'SkewRestorationTensor.NeutralContinuation.continuation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.NeutralContinuation.continuation

/-- info: 'SkewRestorationTensor.NeutralContinuation.neutral_projection_motion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.NeutralContinuation.neutral_projection_motion

/-- info: 'SkewRestorationTensor.schur_eq_actual_paired_proper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.schur_eq_actual_paired_proper

/-- info: 'SkewRestorationTensor.PeriodPromotion.common_promoted_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.PeriodPromotion.common_promoted_period

/-- info: 'SkewRestorationTensor.divisor_charts_of_proper_upper_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.divisor_charts_of_proper_upper_test

/-- info: 'SkewRestorationTensor.divisor_charts_of_promoted_period' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.divisor_charts_of_promoted_period

/-- info: 'SkewRestorationTensor.DriftWalk.card_permanentRisesIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.DriftWalk.card_permanentRisesIn

/-- info: 'SkewRestorationTensor.proper_projection_prefixSeatDimensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.proper_projection_prefixSeatDimensions

/-- info: 'SkewRestorationTensor.proper_projection_word_flags' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.proper_projection_word_flags

/-- info: 'SkewRestorationTensor.proper_weight_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.proper_weight_top

/-- info: 'SkewRestorationTensor.proper_weight_hall_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.proper_weight_hall_coeff

/-- info: 'SkewRestorationTensor.proper_paired_gradient_readout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.proper_paired_gradient_readout

/-- info: 'SkewRestorationTensor.proper_motion_of_positive_direction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.proper_motion_of_positive_direction

/-- info: 'SkewRestorationTensor.restore_of_row_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.restore_of_row_inner

/-- info: 'SkewRestorationTensor.ShiftContraction.product_by_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ShiftContraction.product_by_cost

/-- info: 'SkewRestorationTensor.ShiftContraction.nested_by_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ShiftContraction.nested_by_cost

/-- info: 'SkewRestorationTensor.discrete_weighted_activity_real_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.discrete_weighted_activity_real_coeff

/-- info: 'SkewRestorationTensor.discrete_weighted_selector_activity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.discrete_weighted_selector_activity

/-- info: 'SkewRestorationTensor.FirstMotion.first_motion_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.FirstMotion.first_motion_vanishing

/-- info: 'SkewRestorationTensor.promotedPeriodInputOfCanonicalReading' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.promotedPeriodInputOfCanonicalReading

/-- info: 'SkewRestorationTensor.ordinary_discrete_readout_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ordinary_discrete_readout_two

/-- info: 'SkewRestorationTensor.ordinary_discrete_domino_probe_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ordinary_discrete_domino_probe_pair

/-- info: 'SkewRestorationTensor.discrete_chart_selectors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.discrete_chart_selectors

/-- info: 'SkewRestorationTensor.compare_chart_pair_of_corner_and_domino' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.compare_chart_pair_of_corner_and_domino

/-- info: 'SkewRestorationTensor.equal_corner_companion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.equal_corner_companion

/-- info: 'SkewRestorationTensor.corner_comparison_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.corner_comparison_step

/-- info: 'SkewRestorationTensor.chart_inner_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.chart_inner_schur_eq

/-- info: 'SkewRestorationTensor.compare_chart_pair_of_domino' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.compare_chart_pair_of_domino

/-- info: 'SkewRestorationTensor.line_inner_class_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.line_inner_class_eq

/-- info: 'SkewRestorationTensor.proper_cut_blocks_eq_of_words' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.proper_cut_blocks_eq_of_words

/-- info: 'SkewRestorationTensor.chart_empty_private_words' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.chart_empty_private_words

/-- info: 'SkewRestorationTensor.paired_proper_derivative_blocks_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.paired_proper_derivative_blocks_eq

/-- info: 'SkewRestorationTensor.canonicalPrefixScalarGeometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.canonicalPrefixScalarGeometry

/-- info: 'SkewRestorationTensor.upper_uncompensate_of_readout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.upper_uncompensate_of_readout

/-- info: 'SkewRestorationTensor.ribbon_source_turned_private_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ribbon_source_turned_private_blocks

/-- info: 'SkewRestorationTensor.ribbon_mate_positive_edge_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ribbon_mate_positive_edge_energy

/-- info: 'SkewRestorationTensor.ribbon_mate_head_contrast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ribbon_mate_head_contrast

/-- info: 'SkewRestorationTensor.proper_interval_self_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.proper_interval_self_trace

/-- info: 'SkewRestorationTensor.restore_empty_overlap_ribbon_of_maximal_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.restore_empty_overlap_ribbon_of_maximal_energy

/-- info: 'SkewRestorationTensor.normal_common_divisor_alternative_of_domino' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.normal_common_divisor_alternative_of_domino

/-- info: 'SkewRestorationTensor.fiber_class_eq_of_divisor_free_and_domino' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.fiber_class_eq_of_divisor_free_and_domino

/-- info: 'SkewRestorationTensor.canonical_strips_of_domino_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.canonical_strips_of_domino_mismatch

/-- info: 'SkewRestorationTensor.proper_block_self_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.proper_block_self_trace

/-- info: 'SkewRestorationTensor.ribbon_mate_polarized_pair_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ribbon_mate_polarized_pair_zero

/-- info: 'SkewRestorationTensor.ribbon_mate_diagonal_energy_of_pair_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.ribbon_mate_diagonal_energy_of_pair_zero

/-- info: 'SkewRestorationTensor.restore_empty_overlap_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.restore_empty_overlap_ribbon

/-- info: 'SkewRestorationTensor.empty_overlap_ribbon_class_eq_of_domino' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.empty_overlap_ribbon_class_eq_of_domino

/-- info: 'SkewRestorationTensor.permanent_rises_of_covered_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.permanent_rises_of_covered_word

/-- info: 'SkewRestorationTensor.DriftWalk.rise_interval_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.DriftWalk.rise_interval_weak

/-- info: 'SkewRestorationTensor.repeated_union_rise_has_two_labels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.repeated_union_rise_has_two_labels

/-- info: 'SkewRestorationTensor.unrollPhaseMatrix_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.unrollPhaseMatrix_mul

/-- info: 'SkewRestorationTensor.canonicalFiniteReading' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.canonicalFiniteReading

/-- info: 'SkewRestorationTensor.canonicalFiniteReading_compensated_eq_unroll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.canonicalFiniteReading_compensated_eq_unroll

/-- info: 'SkewRestorationTensor.divisor_charts_of_actual_cyclic_periods' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.divisor_charts_of_actual_cyclic_periods

/-- info: 'SkewRestorationTensor.domino_comparison_of_canonical_promotion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.domino_comparison_of_canonical_promotion

/-- info: 'SkewRestorationTensor.actual_cyclic_period_of_promotion_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.actual_cyclic_period_of_promotion_data

/-- info: 'SkewRestorationTensor.domino_comparison_of_cyclic_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRestorationTensor.domino_comparison_of_cyclic_data

/-- info: 'SkewRestorationTensor.chart_canonicalReading_lastMaskExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.chart_canonicalReading_lastMaskExtension

/-- info: 'SkewRestorationTensor.chart_canonical_lastColumnReadout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.chart_canonical_lastColumnReadout

/-- info: 'SkewRestorationTensor.chart_canonical_continuation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.chart_canonical_continuation

/-- info: 'SkewRestorationTensor.canonical_weights_eq_of_chart_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.canonical_weights_eq_of_chart_pair

/-- info: 'SkewRestorationTensor.canonical_paired_readouts_of_chart_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.canonical_paired_readouts_of_chart_pair

/-- info: 'SkewRestorationTensor.canonical_bilateral_pair_sameThrough' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.canonical_bilateral_pair_sameThrough

/-- info: 'SkewRestorationTensor.domino_comparison_of_signed_cyclic_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.domino_comparison_of_signed_cyclic_data

/-- info: 'SkewRestorationTensor.terminal_masks_subset_of_projected_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.terminal_masks_subset_of_projected_admission

/-- info: 'SkewRestorationTensor.projected_eq_zero_of_symmetric_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.projected_eq_zero_of_symmetric_quadratic

/-- info: 'SkewRestorationTensor.proper_cut_head_support_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.proper_cut_head_support_le

/-- info: 'SkewRestorationTensor.ribbon_source_private_blocks_any_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_source_private_blocks_any_width

/-- info: 'SkewRestorationTensor.ribbon_mate_two_slots_of_band_readouts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_two_slots_of_band_readouts

/-- info: 'SkewRestorationTensor.PrivateLiftIndependence.first_family_lift_independence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.PrivateLiftIndependence.first_family_lift_independence

/-- info: 'SkewRestorationTensor.PrivateLiftIndependence.second_family_lift_independence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.PrivateLiftIndependence.second_family_lift_independence

/-- info: 'SkewRestorationTensor.chart_canonical_positive_head' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.chart_canonical_positive_head

/-- info: 'SkewRestorationTensor.measured_cyclic_of_mixedAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.measured_cyclic_of_mixedAt

/-- info: 'SkewRestorationTensor.FittedLiftIndependence.FittedGrid.combination_eq_of_lifts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.FittedLiftIndependence.FittedGrid.combination_eq_of_lifts

/-- info: 'SkewRestorationTensor.FittedLiftIndependence.FittedGrid.fitted_partner_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.FittedLiftIndependence.FittedGrid.fitted_partner_period

/-- info: 'SkewRestorationTensor.inner_translate_of_canonical_upper_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.inner_translate_of_canonical_upper_agreement

/-- info: 'SkewRestorationTensor.canonical_mismatch_nonempty_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.canonical_mismatch_nonempty_upper

/-- info: 'SkewRestorationTensor.canonical_finite_compensated_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.canonical_finite_compensated_turn

/-- info: 'SkewRestorationTensor.canonical_comparison_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.canonical_comparison_signs

/-- info: 'SkewRestorationTensor.canonical_physical_front' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.canonical_physical_front

/-- info: 'SkewRestorationTensor.Reading.compensated_pulse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.Reading.compensated_pulse

/-- info: 'SkewRestorationTensor.PropagationJoin.signed_descent_of_mixedAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.PropagationJoin.signed_descent_of_mixedAt

/-- info: 'SkewRestorationTensor.PropagationJoin.propagationLaw_of_readouts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.PropagationJoin.propagationLaw_of_readouts

/-- info: 'SkewRestorationTensor.ribbon_mate_internal_corner_unordered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_internal_corner_unordered

/-- info: 'SkewRestorationTensor.ribbon_mate_short_private_repeat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_short_private_repeat

/-- info: 'SkewRestorationTensor.RiseJoin.rise_of_covered_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.RiseJoin.rise_of_covered_word

/-- info: 'SkewRestorationTensor.RiseJoin.suppressed_weak_square_jt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.RiseJoin.suppressed_weak_square_jt

/-- info: 'SkewRestorationTensor.exceptional_leading_of_mixedAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.exceptional_leading_of_mixedAt

/-- info: 'SkewRestorationTensor.CanonicalUnionMasks.chart_canonical_union_walk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CanonicalUnionMasks.chart_canonical_union_walk

/-- info: 'SkewRestorationTensor.CanonicalUnionMasks.obeys_canonical_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CanonicalUnionMasks.obeys_canonical_union

/-- info: 'SkewRestorationTensor.canonical_exceptional_leading' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.canonical_exceptional_leading

/-- info: 'SkewRestorationTensor.CanonicalPropagationMeasurements.canonical_pulseReadouts_of_chart_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  SkewRestorationTensor.CanonicalPropagationMeasurements.canonical_pulseReadouts_of_chart_pair

/-- info: 'SkewRestorationTensor.CanonicalPropagationMeasurements.PulseReadouts.propagate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CanonicalPropagationMeasurements.PulseReadouts.propagate

/-- info: 'SkewRestorationTensor.exists_minimal_divisor_common_mark' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.exists_minimal_divisor_common_mark

/-- info: 'SkewRestorationTensor.positive_band_of_maximal_window_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.positive_band_of_maximal_window_entry

/-- info: 'SkewRestorationTensor.canonical_private_extreme_phase_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.canonical_private_extreme_phase_zero

/-- info: 'SkewRestorationTensor.extra_pulse_forces_private_opening' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.extra_pulse_forces_private_opening

/-- info: 'SkewRestorationTensor.canonical_greatest_reach_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.canonical_greatest_reach_bound

/-- info: 'SkewRestorationTensor.CanonicalPropagationMeasurements.PulseReadouts.midpoint_top_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CanonicalPropagationMeasurements.PulseReadouts.midpoint_top_fit

/-- info: 'SkewRestorationTensor.canonical_propagation_of_leading' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.canonical_propagation_of_leading

/-- info: 'SkewRestorationTensor.domino_comparison_of_rise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.domino_comparison_of_rise

/-- info: 'SkewRestorationTensor.normal_common_divisor_alternative_of_rise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.normal_common_divisor_alternative_of_rise

/-- info: 'SkewRestorationTensor.fiber_class_eq_of_divisor_free_and_rise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.fiber_class_eq_of_divisor_free_and_rise

/-- info: 'SkewRestorationTensor.PlacedSupport.input_seat_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.PlacedSupport.input_seat_response

/-- info: 'SkewRestorationTensor.PlacedSupport.output_seat_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.PlacedSupport.output_seat_response

/-- info: 'SkewRestorationTensor.CanonicalPlacedReadouts.riseUpgrade' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CanonicalPlacedReadouts.riseUpgrade

/-- info: 'SkewRestorationTensor.canonical_rise_of_placed_readouts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.canonical_rise_of_placed_readouts

/-- info: 'SkewRestorationTensor.PlacedSupport.placedIncrement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.PlacedSupport.placedIncrement

/-- info: 'SkewRestorationTensor.PlacedSupport.projection_eq_rightMul_compensated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.PlacedSupport.projection_eq_rightMul_compensated

/-- info: 'SkewRestorationTensor.short_ribbon_mate_spanning_head' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_mate_spanning_head

/-- info: 'SkewRestorationTensor.prime_pitch_inner_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.prime_pitch_inner_agreement

/-- info: 'SkewRestorationTensor.prime_pitch_fiber_class_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.prime_pitch_fiber_class_eq

/-- info: 'SkewRestorationTensor.prime_empty_overlap_ribbon_class_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.prime_empty_overlap_ribbon_class_eq

/-- info: 'SkewRestorationTensor.short_ribbon_source_diagonal_stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_source_diagonal_stationary

/-- info: 'SkewRestorationTensor.short_ribbon_mate_pair_spanning_stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_mate_pair_spanning_stationary

/-- info: 'SkewRestorationTensor.canonical_negativeReflection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.canonical_negativeReflection

/-- info: 'SkewRestorationTensor.canonicalStrips_turn_mate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.canonicalStrips_turn_mate

/-- info: 'SkewRestorationTensor.PlacedLogReadout.rotated_square_of_rise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.PlacedLogReadout.rotated_square_of_rise

/-- info: 'SkewRestorationTensor.PlacedLogReadout.placed_log_on_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.PlacedLogReadout.placed_log_on_cut

/-- info: 'SkewRestorationTensor.PlacedLogReadout.private_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.PlacedLogReadout.private_zero

/-- info: 'SkewRestorationTensor.PlacedLogReadout.doubledActualCutSectors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.PlacedLogReadout.doubledActualCutSectors

/-- info: 'SkewRestorationTensor.PlacedPaired.placed_paired' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.PlacedPaired.placed_paired

/-- info: 'SkewRestorationTensor.PlacedPaired.placedProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.PlacedPaired.placedProjection

/-- info: 'SkewRestorationTensor.PlacedLogReadout.RotatedSquare.euler' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.PlacedLogReadout.RotatedSquare.euler

/-- info: 'SkewRestorationTensor.canonicalPlacedReadouts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.canonicalPlacedReadouts

/-- info: 'SkewRestorationTensor.domino_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.domino_comparison

/-- info: 'SkewRestorationTensor.normal_common_divisor_alternative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.normal_common_divisor_alternative

/-- info: 'SkewRestorationTensor.fiber_class_eq_of_divisor_free_and_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.fiber_class_eq_of_divisor_free_and_variation

/-- info: 'SkewRestorationTensor.empty_overlap_ribbon_class_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.empty_overlap_ribbon_class_eq

/-- info: 'SkewRestorationTensor.normalized_class_ncard_of_divisor_free_and_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.normalized_class_ncard_of_divisor_free_and_variation

/-- info: 'SkewRestorationTensor.nonspanning_short_ribbon_diagonals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.nonspanning_short_ribbon_diagonals

/-- info: 'SkewRestorationTensor.restore_nonspanning_short_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.restore_nonspanning_short_ribbon

/-- info: 'SkewRestorationTensor.nonspanning_short_ribbon_fiber_class_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.nonspanning_short_ribbon_fiber_class_eq

/-- info: 'SkewRestorationTensor.restore_short_spanning_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.restore_short_spanning_ribbon

/-- info: 'SkewRestorationTensor.short_spanning_ribbon_fiber_class_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_spanning_ribbon_fiber_class_eq

/-- info: 'SkewRestorationTensor.incident_inputs_of_common_products' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.incident_inputs_of_common_products

/-- info: 'SkewRestorationTensor.literal_short_inner_of_unitU_windows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.literal_short_inner_of_unitU_windows

/-- info: 'SkewRestorationTensor.proper_det_eq_of_profile_schur_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.proper_det_eq_of_profile_schur_eq

/-- info: 'SkewRestorationTensor.profile_border_pitch_grid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.profile_border_pitch_grid

/-- info: 'SkewRestorationTensor.matched_incident_products_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.matched_incident_products_small

/-- info: 'SkewRestorationTensor.incident_products_eq_of_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.incident_products_eq_of_small

/-- info: 'SkewRestorationTensor.incident_input_low_of_cut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.incident_input_low_of_cut

/-- info: 'SkewRestorationTensor.incident_products_eq_of_low_inputs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.incident_products_eq_of_low_inputs

/-- info: 'SkewRestorationTensor.short_ribbon_nonspanning_edge_exchange_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_nonspanning_edge_exchange_obstruction

/-- info: 'SkewRestorationTensor.short_ribbon_run_to_spanning_stop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_run_to_spanning_stop

/-- info: 'SkewRestorationTensor.ribbon_mate_private_words_zero_of_source_words' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_private_words_zero_of_source_words

/-- info: 'SkewRestorationTensor.chart_children_match_mate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.chart_children_match_mate

/-- info: 'SkewRestorationTensor.component_full_inverse_window' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.component_full_inverse_window

/-- info: 'SkewRestorationTensor.chart_mate_large_diagram_grid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.chart_mate_large_diagram_grid

/-- info: 'SkewRestorationTensor.chart_mate_large_incident_products' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.chart_mate_large_incident_products

/-- info: 'SkewRestorationTensor.CellAdmission.matched_border_head_actions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellAdmission.matched_border_head_actions

/-- info: 'SkewRestorationTensor.CellAdmission.free_first_of_interior_cofactor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellAdmission.free_first_of_interior_cofactor

/-- info: 'SkewRestorationTensor.CellAdmission.free_first_of_end_cofactor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellAdmission.free_first_of_end_cofactor

/-- info: 'SkewRestorationTensor.CellAdmission.cell_normal_denominators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellAdmission.cell_normal_denominators

/-- info: 'SkewRestorationTensor.CellAdmission.regular_cell_cofactor_of_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellAdmission.regular_cell_cofactor_of_small

/-- info: 'SkewRestorationTensor.CellAdmission.free_first_of_interior_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellAdmission.free_first_of_interior_small

/-- info: 'SkewRestorationTensor.CellAdmission.cell_weight_low_of_cuts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellAdmission.cell_weight_low_of_cuts

/-- info: 'SkewRestorationTensor.cell_mate_cuts_of_source_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.cell_mate_cuts_of_source_mark

/-- info: 'SkewRestorationTensor.CellWideGap.adjoint_eq_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.adjoint_eq_adj

/-- info: 'SkewRestorationTensor.CellWideGap.antiT_cast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.antiT_cast

/-- info: 'SkewRestorationTensor.CellWideGap.bal_of_height_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.bal_of_height_one

/-- info: 'SkewRestorationTensor.CellWideGap.border_inputs_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.border_inputs_cases

/-- info: 'SkewRestorationTensor.CellWideGap.cell_component_compose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.cell_component_compose

/-- info: 'SkewRestorationTensor.CellWideGap.cell_head_letterFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.cell_head_letterFree

/-- info: 'SkewRestorationTensor.CellWideGap.cell_turn_adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.cell_turn_adjoint

/-- info: 'SkewRestorationTensor.CellWideGap.child_board_eq_proper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.child_board_eq_proper

/-- info: 'SkewRestorationTensor.CellWideGap.child_forward_input_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.child_forward_input_eq

/-- info: 'SkewRestorationTensor.CellWideGap.child_turned_input_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.child_turned_input_eq

/-- info: 'SkewRestorationTensor.CellWideGap.children_eq_of_words' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.children_eq_of_words

/-- info: 'SkewRestorationTensor.CellWideGap.col_window_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.col_window_iff

/-- info: 'SkewRestorationTensor.CellWideGap.comp_schur_eq_of_occ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.comp_schur_eq_of_occ

/-- info: 'SkewRestorationTensor.CellWideGap.first_border_inputs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.first_border_inputs

/-- info: 'SkewRestorationTensor.CellWideGap.free_first_of_interior_cuts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.free_first_of_interior_cuts

/-- info: 'SkewRestorationTensor.CellWideGap.gOf_cast'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.gOf_cast'

/-- info: 'SkewRestorationTensor.CellWideGap.head_block_cast'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.head_block_cast'

/-- info: 'SkewRestorationTensor.CellWideGap.head_letterFree_of_cuts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.head_letterFree_of_cuts

/-- info: 'SkewRestorationTensor.CellWideGap.head_rotate_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.head_rotate_eq

/-- info: 'SkewRestorationTensor.CellWideGap.head_turn_adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.head_turn_adjoint

/-- info: 'SkewRestorationTensor.CellWideGap.interior_source_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.interior_source_product

/-- info: 'SkewRestorationTensor.CellWideGap.isCut_antiT_of_rotate_bal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.isCut_antiT_of_rotate_bal

/-- info: 'SkewRestorationTensor.CellWideGap.isCut_of_bal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.isCut_of_bal

/-- info: 'SkewRestorationTensor.CellWideGap.isCut_of_span_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.isCut_of_span_lt

/-- info: 'SkewRestorationTensor.CellWideGap.isPaddedInverse_cast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.isPaddedInverse_cast

/-- info: 'SkewRestorationTensor.CellWideGap.letterFree_padded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.letterFree_padded

/-- info: 'SkewRestorationTensor.CellWideGap.lf_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.lf_add

/-- info: 'SkewRestorationTensor.CellWideGap.lf_coeff_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.lf_coeff_inv

/-- info: 'SkewRestorationTensor.CellWideGap.lf_coeff_jt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.lf_coeff_jt

/-- info: 'SkewRestorationTensor.CellWideGap.lf_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.lf_inv

/-- info: 'SkewRestorationTensor.CellWideGap.lf_matmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.lf_matmul

/-- info: 'SkewRestorationTensor.CellWideGap.lf_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.lf_mul

/-- info: 'SkewRestorationTensor.CellWideGap.lf_mulMat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.lf_mulMat

/-- info: 'SkewRestorationTensor.CellWideGap.lf_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.lf_neg

/-- info: 'SkewRestorationTensor.CellWideGap.lf_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.lf_one

/-- info: 'SkewRestorationTensor.CellWideGap.lf_solution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.lf_solution

/-- info: 'SkewRestorationTensor.CellWideGap.lf_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.lf_sub

/-- info: 'SkewRestorationTensor.CellWideGap.lf_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.lf_sum

/-- info: 'SkewRestorationTensor.CellWideGap.lf_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.lf_zero

/-- info: 'SkewRestorationTensor.CellWideGap.mate_cut_after_first_head' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.mate_cut_after_first_head

/-- info: 'SkewRestorationTensor.CellWideGap.mate_cut_before_p' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.mate_cut_before_p

/-- info: 'SkewRestorationTensor.CellWideGap.mem_profCols_iff_word' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.mem_profCols_iff_word

/-- info: 'SkewRestorationTensor.CellWideGap.mem_profRows_iff_word' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.mem_profRows_iff_word

/-- info: 'SkewRestorationTensor.CellWideGap.occurrence_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.occurrence_component

/-- info: 'SkewRestorationTensor.CellWideGap.qc_window_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.qc_window_iff

/-- info: 'SkewRestorationTensor.CellWideGap.qr_window_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.qr_window_iff

/-- info: 'SkewRestorationTensor.CellWideGap.row_window_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.row_window_iff

/-- info: 'SkewRestorationTensor.CellWideGap.source_children_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.source_children_eq

/-- info: 'SkewRestorationTensor.CellWideGap.source_occurrence_words' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.source_occurrence_words

/-- info: 'SkewRestorationTensor.CellWideGap.unitU_antiT_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.unitU_antiT_const

/-- info: 'SkewRestorationTensor.CellWideGap.unitU_cast'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.unitU_cast'

/-- info: 'SkewRestorationTensor.CellWideGap.wide_gap_cell_free_first' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.wide_gap_cell_free_first

/-- info: 'SkewRestorationTensor.CellWideGap.wide_gap_cell_free_first_of_heights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.wide_gap_cell_free_first_of_heights

/-- info: 'SkewRestorationTensor.CellWideGap.wide_gap_first_border' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.wide_gap_first_border

/-- info: 'SkewRestorationTensor.CellWideGap.wide_gap_interior_free_first' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.wide_gap_interior_free_first

/-- info: 'SkewRestorationTensor.CellWideGap.wide_gap_interior_free_first_of_heights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellWideGap.wide_gap_interior_free_first_of_heights

/-- info: 'SkewRestorationTensor.adjoint_add'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.adjoint_add'

/-- info: 'SkewRestorationTensor.adjoint_gauge_reflect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.adjoint_gauge_reflect

/-- info: 'SkewRestorationTensor.adjoint_scalarOutput'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.adjoint_scalarOutput'

/-- info: 'SkewRestorationTensor.adjoint_smul'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.adjoint_smul'

/-- info: 'SkewRestorationTensor.adjoint_sub'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.adjoint_sub'

/-- info: 'SkewRestorationTensor.blk_cast' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.blk_cast

/-- info: 'SkewRestorationTensor.blk_mulMat_toep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.blk_mulMat_toep

/-- info: 'SkewRestorationTensor.ext_inverse_crossing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ext_inverse_crossing

/-- info: 'SkewRestorationTensor.gram_eq_rev_toep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.gram_eq_rev_toep

/-- info: 'SkewRestorationTensor.gram_isUnit_det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.gram_isUnit_det

/-- info: 'SkewRestorationTensor.headWeight_eq_of_schur' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.headWeight_eq_of_schur

/-- info: 'SkewRestorationTensor.headWeight_last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.headWeight_last

/-- info: 'SkewRestorationTensor.headWeight_rotate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.headWeight_rotate

/-- info: 'SkewRestorationTensor.head_gauge_relations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.head_gauge_relations

/-- info: 'SkewRestorationTensor.isCut_of_height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.isCut_of_height

/-- info: 'SkewRestorationTensor.private_repeat_of_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.private_repeat_of_stationary

/-- info: 'SkewRestorationTensor.proper_cut_corner_entry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.proper_cut_corner_entry

/-- info: 'SkewRestorationTensor.proper_cut_corner_reflect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.proper_cut_corner_reflect

/-- info: 'SkewRestorationTensor.proper_cut_window_corner_entry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.proper_cut_window_corner_entry

/-- info: 'SkewRestorationTensor.proper_cut_window_corner_reflect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.proper_cut_window_corner_reflect

/-- info: 'SkewRestorationTensor.proper_cut_window_gauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.proper_cut_window_gauge

/-- info: 'SkewRestorationTensor.proper_window_inverse_reflect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.proper_window_inverse_reflect

/-- info: 'SkewRestorationTensor.restore_short_ribbon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.restore_short_ribbon

/-- info: 'SkewRestorationTensor.ribbon_end_cuts_window' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_end_cuts_window

/-- info: 'SkewRestorationTensor.ribbon_mate_corner_reflect_at' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_corner_reflect_at

/-- info: 'SkewRestorationTensor.ribbon_mate_corner_reflect_window' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_corner_reflect_window

/-- info: 'SkewRestorationTensor.ribbon_mate_edge_window' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_edge_window

/-- info: 'SkewRestorationTensor.ribbon_mate_head_reflection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_head_reflection

/-- info: 'SkewRestorationTensor.ribbon_mate_paired_edge_window' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_paired_edge_window

/-- info: 'SkewRestorationTensor.ribbon_mate_paired_self_window' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_paired_self_window

/-- info: 'SkewRestorationTensor.ribbon_mate_private_blocks_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_private_blocks_stationary

/-- info: 'SkewRestorationTensor.ribbon_mate_private_blocks_stationary_plus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_private_blocks_stationary_plus

/-- info: 'SkewRestorationTensor.ribbon_mate_private_repeat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_private_repeat

/-- info: 'SkewRestorationTensor.ribbon_mate_private_words_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_private_words_stationary

/-- info: 'SkewRestorationTensor.ribbon_mate_private_words_stationary_of_rows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_private_words_stationary_of_rows

/-- info: 'SkewRestorationTensor.ribbon_mate_self_window' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_self_window

/-- info: 'SkewRestorationTensor.ribbon_mate_two_axis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_two_axis

/-- info: 'SkewRestorationTensor.ribbon_mate_two_slots_of_head_inclusions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_two_slots_of_head_inclusions

/-- info: 'SkewRestorationTensor.ribbon_source_head_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_source_head_sub

/-- info: 'SkewRestorationTensor.ribbon_source_head_sub_rotate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_source_head_sub_rotate

/-- info: 'SkewRestorationTensor.short_actual_edge_pivot_full' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_actual_edge_pivot_full

/-- info: 'SkewRestorationTensor.short_binary_sum_cancel' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_binary_sum_cancel

/-- info: 'SkewRestorationTensor.short_binary_transition' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_binary_transition

/-- info: 'SkewRestorationTensor.short_cut_of_corner_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_cut_of_corner_zero

/-- info: 'SkewRestorationTensor.short_drive_one_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_drive_one_coeff

/-- info: 'SkewRestorationTensor.short_drive_pivot_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_drive_pivot_coeff

/-- info: 'SkewRestorationTensor.short_mixed_binary_chain_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_mixed_binary_chain_stationary

/-- info: 'SkewRestorationTensor.short_paired_pulse_read' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_paired_pulse_read

/-- info: 'SkewRestorationTensor.short_pivot_edge_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_pivot_edge_diagonal

/-- info: 'SkewRestorationTensor.short_ribbon_end_cuts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_end_cuts

/-- info: 'SkewRestorationTensor.short_ribbon_fiber_class_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_fiber_class_eq

/-- info: 'SkewRestorationTensor.short_ribbon_mate_corner_reflect_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_mate_corner_reflect_one

/-- info: 'SkewRestorationTensor.short_ribbon_mate_corner_reflect_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_mate_corner_reflect_two

/-- info: 'SkewRestorationTensor.short_ribbon_mate_diag_reflect_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_mate_diag_reflect_one

/-- info: 'SkewRestorationTensor.short_ribbon_mate_diag_reflect_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_mate_diag_reflect_two

/-- info: 'SkewRestorationTensor.short_ribbon_mate_diagonals_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_mate_diagonals_stationary

/-- info: 'SkewRestorationTensor.short_ribbon_mate_edge_pivot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_mate_edge_pivot

/-- info: 'SkewRestorationTensor.short_ribbon_mate_edge_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_mate_edge_unit

/-- info: 'SkewRestorationTensor.short_ribbon_mate_pivot_identity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_mate_pivot_identity

/-- info: 'SkewRestorationTensor.short_ribbon_mate_unit_edge_equal_corner' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_mate_unit_edge_equal_corner

/-- info: 'SkewRestorationTensor.short_ribbon_rotate_data' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.short_ribbon_rotate_data

/-- info: 'SkewRestorationTensor.source_head_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.source_head_sub

/-- info: 'SkewRestorationTensor.source_head_sub_any' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.source_head_sub_any

/-- info: 'SkewRestorationTensor.toep.eq_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.toep.eq_1

/-- info: 'SkewRestorationTensor.toep_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.toep_mul

/-- info: 'SkewRestorationTensor.toep_transpose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.toep_transpose

/-- info: 'SkewRestorationTensor.unitU_antiT_eq_rotate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.unitU_antiT_eq_rotate

/-- info: 'SkewRestorationTensor.window_actual_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.window_actual_edge

/-- info: 'SkewRestorationTensor.window_actual_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.window_actual_self

/-- info: 'SkewRestorationTensor.window_drive_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.window_drive_coeff

/-- info: 'SkewRestorationTensor.window_paired_pulse_read' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.window_paired_pulse_read

/-- info: 'SkewRestorationTensor.words_chain_of_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.words_chain_of_stationary

/-- info: 'SkewRestorationTensor.words_zero_of_single_row' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.words_zero_of_single_row

/-- info: 'SkewRestorationTensor.ribbonSpanningHeadInclusions_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbonSpanningHeadInclusions_proved

/-- info: 'SkewRestorationTensor.restore_ribbon_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.restore_ribbon_all

/-- info: 'SkewRestorationTensor.restoration_of_ribbon_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.restoration_of_ribbon_proved

/-- info: 'SkewRestorationTensor.variation_of_ribbon_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.variation_of_ribbon_proved

/-- info: 'SkewRestorationTensor.fiber_class_eq_of_ribbon_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.fiber_class_eq_of_ribbon_proved

/-- info: 'SkewRestorationTensor.restoration_of_cell_inputs_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.restoration_of_cell_inputs_proved

/-- info: 'SkewRestorationTensor.nonribbonMarkedInner_of_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.nonribbonMarkedInner_of_cell

/-- info: 'SkewRestorationTensor.nonribbonPrivate_of_cell_and_return' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.nonribbonPrivate_of_cell_and_return

/-- info: 'SkewRestorationTensor.restoration_of_cell_inputs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.restoration_of_cell_inputs

/-- info: 'SkewRestorationTensor.ribbonSelInclSpanning_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbonSelInclSpanning_proved

/-- info: 'SkewRestorationTensor.ribbon_spanning_head_inclusions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_spanning_head_inclusions

/-- info: 'SkewRestorationTensor.ribbon_mate_head_inclusions_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_head_inclusions_all

/-- info: 'SkewRestorationTensor.ribbon_mate_two_slots_of_spanning_case' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_two_slots_of_spanning_case

/-- info: 'SkewRestorationTensor.restore_ribbon_of_spanning_case' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.restore_ribbon_of_spanning_case

/-- info: 'SkewRestorationTensor.noSpanMate_iff_corners' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.noSpanMate_iff_corners

/-- info: 'SkewRestorationTensor.ribbon_mate_head_inclusions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ribbon_mate_head_inclusions

/-- info: 'SkewRestorationTensor.nonribbon_common_inner_of_charts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.nonribbon_common_inner_of_charts

/-- info: 'SkewRestorationTensor.nonribbon_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.nonribbon_step

/-- info: 'SkewRestorationTensor.nonribbon_step_nr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.nonribbon_step_nr

/-- info: 'SkewRestorationTensor.restoration_of_inputs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.restoration_of_inputs

/-- info: 'SkewRestorationTensor.restorationAt_of_below' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.restorationAt_of_below

/-- info: 'SkewRestorationTensor.varies_le_two_of_private_native' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.varies_le_two_of_private_native

/-- info: 'SkewRestorationTensor.nonribbonPrivate_of_marked_inner_return' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.nonribbonPrivate_of_marked_inner_return

/-- info: 'SkewRestorationTensor.fiber_inner_E_or_turn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.fiber_inner_E_or_turn

/-- info: 'SkewRestorationTensor.fiber_class_eq_of_variationBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.fiber_class_eq_of_variationBound

/-- info: 'SkewRestorationTensor.fiber_ncard_of_variationBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.fiber_ncard_of_variationBound

/-- info: 'SkewRestorationTensor.fiber_factor_areas' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.fiber_factor_areas

/-- info: 'SkewRestorationTensor.fiber_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.fiber_prime

/-- info: 'SkewRestorationTensor.fiber_source_minimal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.fiber_source_minimal

/-- info: 'SkewRestorationTensor.fiber_minimal_divisor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.fiber_minimal_divisor

/-- info: 'SkewRestorationTensor.fiber_class_eq_of_inputs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.fiber_class_eq_of_inputs

/-- info: 'SkewRestorationTensor.paired_shifts_of_chart_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.paired_shifts_of_chart_pair

/-- info: 'SkewRestorationTensor.canonical_paired_shifts_of_chart_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.canonical_paired_shifts_of_chart_pair

/-- info: 'SkewRestorationTensor.readings_paired_shifts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.readings_paired_shifts

/-- info: 'SkewRestorationTensor.mixed_identity_of_monomials' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.mixed_identity_of_monomials

/-- info: 'SkewRestorationTensor.midpoint_matrix_of_motions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.midpoint_matrix_of_motions

/-- info: 'SkewRestorationTensor.zeroChart_restoration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.zeroChart_restoration

/-- info: 'SkewRestorationTensor.restorationAt_instance' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.restorationAt_instance

/-- info: 'SkewRestorationTensor.nonspanning_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.nonspanning_witness

/-- info: 'SkewRestorationTensor.restorationConclusion_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.restorationConclusion_self

/-- info: 'SkewRestorationTensor.nativeSlots_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.nativeSlots_self

/-- info: 'SkewRestorationTensor.restoration_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.restoration_proved

/-- info: 'SkewRestorationTensor.restorationAt_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.restorationAt_proved

/-- info: 'SkewRestorationTensor.variationBound_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.variationBound_proved

/-- info: 'SkewRestorationTensor.fiber_class_eq_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.fiber_class_eq_proved

/-- info: 'SkewRestorationTensor.fiber_ncard_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.fiber_ncard_proved

/-- info: 'SkewRestorationTensor.fiber_prime_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.fiber_prime_proved

/-- info: 'SkewRestorationTensor.fiber_source_minimal_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.fiber_source_minimal_proved

/-- info: 'SkewRestorationTensor.fiber_minimal_divisor_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.fiber_minimal_divisor_proved

/-- info: 'SkewRestorationTensor.cor_fiber_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.cor_fiber_proved

/-- info: 'SkewRestorationTensor.free_heads_native_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.free_heads_native_proved

/-- info: 'SkewRestorationTensor.free_heads_native' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.free_heads_native

/-- info: 'SkewRestorationTensor.selected_trial_of_chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.selected_trial_of_chart

/-- info: 'SkewRestorationTensor.ratios_gridded_through_greatest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ratios_gridded_through_greatest

/-- info: 'SkewRestorationTensor.thmPitchAt_of_at_most_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.thmPitchAt_of_at_most_two

/-- info: 'SkewRestorationTensor.legalMarkOn_of_admits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.legalMarkOn_of_admits

/-- info: 'SkewRestorationTensor.lemCellMark_proved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.lemCellMark_proved

/-- info: 'SkewRestorationTensor.lemCellMark_q4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.lemCellMark_q4

/-- info: 'SkewRestorationTensor.lemCellMark_hyps_q4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.lemCellMark_hyps_q4

/-- info: 'SkewRestorationTensor.pitchAt_of_restorationAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.pitchAt_of_restorationAt

/-- info: 'SkewRestorationTensor.restorationAt_of_nonribbon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.restorationAt_of_nonribbon

/-- info: 'SkewRestorationTensor.nonribbon_private_return' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.nonribbon_private_return

/-- info: 'SkewRestorationTensor.nonribbon_native_slots' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.nonribbon_native_slots

/-- info: 'SkewRestorationTensor.free_native_of_marked_windows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.free_native_of_marked_windows

/-- info: 'SkewRestorationTensor.ClosedPath.free_run_upper_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ClosedPath.free_run_upper_zero

/-- info: 'SkewRestorationTensor.ClosedPath.exit_zero_of_scalar_sender' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ClosedPath.exit_zero_of_scalar_sender

/-- info: 'SkewRestorationTensor.window_actual_edge_positive_of_series' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.window_actual_edge_positive_of_series

/-- info: 'SkewRestorationTensor.padded_inverse_eq_of_gauged_upper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.padded_inverse_eq_of_gauged_upper

/-- info: 'SkewRestorationTensor.cell_free_first_observations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.cell_free_first_observations

/-- info: 'SkewRestorationTensor.cell_projected_admission_of_free_run' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.cell_projected_admission_of_free_run

/-- info: 'SkewRestorationTensor.cell_mark_of_mate_projected_admission' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.cell_mark_of_mate_projected_admission

/-- info: 'SkewRestorationTensor.CellAdmission.legal_mark_on_of_first_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.CellAdmission.legal_mark_on_of_first_start

/-- info: 'SkewRestorationTensor.q4_cell_mark_from_first_start' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.q4_cell_mark_from_first_start

/-- info: 'SkewRestorationTensor.ExceptionalHeadObservations.upper_zero_of_selected_trial_interval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open SkewRestorationTensor.ExceptionalHeadObservations in
#print axioms upper_zero_of_selected_trial_interval

/-- info: 'SkewRestorationTensor.free_head_is_native_from_trace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.free_head_is_native_from_trace

/-- info: 'SkewRestorationTensor.cell_admission_from_literal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.cell_admission_from_literal

/-- info: 'SkewRestorationTensor.ClosedPath.self_error_of_paired_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.ClosedPath.self_error_of_paired_observation

/-- info: 'SkewRestorationTensor.cell_observed_stop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.cell_observed_stop

/-- info: 'SkewRestorationTensor.cell_run_stationary_register' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.cell_run_stationary_register

/-- info: 'SkewRestorationTensor.CellRunEdges.observations_of_stationary_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open SkewRestorationTensor.CellRunEdges in
#print axioms observations_of_stationary_source

/-- info: 'SkewRestorationTensor.cell_mark_of_two_free_firsts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.cell_mark_of_two_free_firsts

/-- info: 'SkewRestorationTensor.b20_cell_mark_from_free_trace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationTensor.b20_cell_mark_from_free_trace
