/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Main.PeriodRigidity
import SkewRibbonPeriod.Main.PhaseConfinement
import SkewRibbonPeriod.Main.WholeParent
import SkewRibbonPeriod.Main.WholeLowCorner
import SkewRibbonPeriod.Main.ScalarWords
import SkewRibbonPeriod.Main.ScalarProfile
import SkewRibbonPeriod.Main.ScalarPrivate
import SkewRibbonPeriod.Main.RibbonLineTwo
import SkewRibbonPeriod.Main.IndicatorCapSigns
import SkewRibbonPeriod.Main.CapSigns
import SkewRibbonPeriod.Main.CapProfile
import SkewRibbonPeriod.Main.CapFilter
import SkewRibbonPeriod.Main.FrameWindows
import SkewRibbonPeriod.Main.SourceTruncation
import SkewRibbonPeriod.Main.WholeObserverZeros
import SkewRibbonPeriod.Main.LineSeam
import SkewRibbonPeriod.Aligned.AlignedAssembly
import SkewRibbonPeriod.CellCut.Saturation.Core.CutSignExponent
import SkewRibbonPeriod.Main.WholeStructure
import SkewRibbonPeriod.CoreClass.FactorReversal
import SkewRibbonPeriod.BetaHeights
import SkewRibbonPeriod.ChartScore
import SkewRibbonPeriod.OrdinaryDegree
import SkewRibbonPeriod.LowerFull
import SkewRibbonPeriod.LocalData
import SkewRibbonPeriod.LocalGluing
import SkewRibbonPeriod.OuterIndependent
import SkewRibbonPeriod.ChangeOuter
import SkewRibbonPeriod.StrictArea
import SkewRibbonPeriod.CoreComponent
import SkewRibbonPeriod.CoreClass
import SkewClassInflation.ErosionLowering
import SkewClassInflation.ZeroFreeTransport
import SkewClassInflation.InflateChart
import SkewRibbonPeriod.Aligned.AxiomCheckA2b
import SkewRibbonPeriod.Aligned.AxiomCheckE5c
import SkewRibbonPeriod.Aligned.Conormal.AxiomCheckA3c
import SkewRibbonPeriod.Aligned.RibbonImage.AxiomCheckA3r
import SkewRibbonPeriod.Response.AxiomCheckR9
import SkewRibbonPeriod.CellCut.AxiomCheckE
import SkewRibbonPeriod.CellCut.Saturation.AxiomCheckE2
import SkewRibbonPeriod.CellCut.Saturation.Contraction.AxiomCheckE4
import SkewRibbonPeriod.CellCut.Saturation.Core.AxiomCheckE3
import SkewRibbonPeriod.CellCut.Saturation.Transport.AxiomCheckE5
import SkewRibbonPeriod.Coincident.AxiomCheckF2
import SkewRibbonPeriod.Coincident.Chart.AxiomCheckF5
import SkewRibbonPeriod.Coincident.Hat.AxiomCheckF3
import SkewRibbonPeriod.Contacts.AxiomCheckF
import SkewRibbonPeriod.Contacts.Leading.AxiomCheckF4
import SkewRibbonPeriod.Core.AxiomCheckD2
import SkewRibbonPeriod.CoreClass.AxiomCheckA2
import SkewRibbonPeriod.Empty.AxiomCheckE5b
import SkewRibbonPeriod.Faithful.AxiomCheckA3
import SkewRibbonPeriod.Fold.AxiomCheckD
import SkewRibbonPeriod.Reduction.AxiomCheckB
import SkewRibbonPeriod.Reduction.AxiomCheckB2
import SkewRibbonPeriod.Reduction.AxiomCheckB3
import SkewRibbonPeriod.Reduction.RegroupAxiomCheck
import SkewRibbonPeriod.Response.AxiomCheckC
import SkewRibbonPeriod.Response.AxiomCheckR
import SkewRibbonPeriod.Response.AxiomCheckR3
import SkewRibbonPeriod.Response.AxiomCheckR4
import SkewRibbonPeriod.Response.AxiomCheckR5
import SkewRibbonPeriod.Response.AxiomCheckR6
import SkewRibbonPeriod.Response.AxiomCheckR7
import SkewRibbonPeriod.Response.AxiomCheckR8
import SkewRibbonPeriod.Response.Producers.AxiomCheckC2
import SkewRibbonPeriod.Aligned.Lift.AxiomCheckP1
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckP4g
import SkewRibbonPeriod.Coincident.Clock.AxiomCheckP2
import SkewRibbonPeriod.Coincident.Clock.AxiomCheckP2b
import SkewRibbonPeriod.Main.Filter.AxiomCheckP3
import SkewRibbonPeriod.Main.FilterMixed.AxiomCheckP2g
import SkewRibbonPeriod.Main.FilterWindows.AxiomCheckP5h
import SkewRibbonPeriod.Main.FilterWindows.AxiomCheckP5j
import SkewRibbonPeriod.Reduction.One.AxiomCheckP4
import SkewRibbonPeriod.Reduction.OneClauses.AxiomCheckP5g
import SkewRibbonPeriod.Reduction.Two.AxiomCheckP5
import SkewRibbonPeriod.Main.CoincidentSeam
import SkewRibbonPeriod.Aligned.AxiomCheckDistinctSpan
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckCoreLiteral
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckInduction
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckInnerEq
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckLiteralCore
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckLiteralCoreAgree
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckMarkDetermined
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckOrientationProfile
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckP2f
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckP2g
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckP2i
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckP2l
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckP2m
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckP2n
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckP2o
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckP2s
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckP2u
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckP2v
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckP4h
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckP6a
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckP7c
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPhaseClosure
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPhaseMatch
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPhaseUnique
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveBlock
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveCalib
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveCalibration
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveCaseB
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveChain
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveContact
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveDet
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveDichotomy
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveE2
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveFinal
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveGradient
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveHeight
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveInner
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveLists
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveMu
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveQuotient
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveRatio
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveResidual
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveResidue
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveRows
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveSection
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveSquare
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveTransport
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveUpper
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckPositiveWindows
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckResidue
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckSubstitute
import SkewRibbonPeriod.Aligned.LiftSection.AxiomCheckWindowOrient
import SkewRibbonPeriod.Main.AxiomCheckUnconditional
import SkewRibbonPeriod.Main.FilterColumn.AxiomCheckP1c
import SkewRibbonPeriod.Main.FilterMixed.AxiomCheckP1m
import SkewRibbonPeriod.Main.FilterMixed.AxiomCheckP1n
import SkewRibbonPeriod.Main.FilterMixed.AxiomCheckP1o
import SkewRibbonPeriod.Main.FilterWindows.AxiomCheckP3b
import SkewRibbonPeriod.Main.FilterWindows.AxiomCheckP4i
import SkewRibbonPeriod.Main.FilterWindows.AxiomCheckP4j
import SkewRibbonPeriod.Main.FilterWindows.AxiomCheckP4k
import SkewRibbonPeriod.Main.FilterWindows.AxiomCheckP4l
import SkewRibbonPeriod.Main.FilterWindows.AxiomCheckP4w
import SkewRibbonPeriod.Main.FilterWindows.AxiomCheckP4x
import SkewRibbonPeriod.Main.FilterWindows.AxiomCheckP4y
import SkewRibbonPeriod.Main.FilterWindows.AxiomCheckP4z
import SkewRibbonPeriod.Reduction.Classification.AxiomCheckP5c
import SkewRibbonPeriod.Main.AxiomCheckRibbonFiber
import SkewRibbonPeriod.Main.AxiomCheckWrappers
import SkewRibbonPeriod.Alternative.AxiomCheckMix10
import SkewRibbonPeriod.Alternative.AxiomCheckMix01
import SkewRibbonPeriod.Alternative.AxiomCheckConsequence
import SkewRibbonPeriod.Alternative.AxiomCheckFinal

/-!
# Exact axiom guards

Pins the axiom footprint of the headline results, beginning with `period_rigidity` (`thm:main`),
and of the base modules.  The per-area guards are imported, so building this module re-checks
every guard in the tree.  The root `SkewRibbonPeriod` does not import this module, and this module
does not import the root.
-/

/-- info: 'SkewRibbonPeriod.whole_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.whole_structure

/-- info: 'SkewRibbonPeriod.HasP.hasPHeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.HasP.hasPHeights

/-- info: 'SkewRibbonPeriod.kappa_mem_smallGens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.kappa_mem_smallGens

/-- info: 'SkewRibbonPeriod.period_rigidity_ribbon_line_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_ribbon_line_two

/-- info: 'SkewRibbonPeriod.period_rigidity_seam_capWindows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_seam_capWindows

/-- info: 'SkewRibbonPeriod.period_rigidity_entries_capWindows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_entries_capWindows

/-- info: 'SkewRibbonPeriod.period_rigidity_seam_frame_capWindows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_seam_frame_capWindows

/-- info: 'SkewRibbonPeriod.period_rigidity_frame_capWindows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_frame_capWindows

/-- info: 'SkewRibbonPeriod.period_rigidity_indicator_capWindows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_indicator_capWindows

/-- info: 'SkewRibbonPeriod.period_rigidity_capWindows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_capWindows

/-- info: 'SkewRibbonPeriod.capFilterStatement_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.capFilterStatement_of_windows

/-- info: 'SkewRibbonPeriod.capProfileStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.capProfileStatement

/-- info: 'SkewRibbonPeriod.capProfile_of_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.capProfile_of_template

/-- info: 'SkewRibbonPeriod.capProfile_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.capProfile_antitranspose

/-- info: 'SkewRibbonPeriod.srcHeight_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.srcHeight_cell

/-- info: 'SkewRibbonPeriod.period_rigidity_indicator_capFilter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_indicator_capFilter

/-- info: 'SkewRibbonPeriod.period_rigidity_capFilter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_capFilter

/-- info: 'SkewRibbonPeriod.capShiftSigns_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.capShiftSigns_of_profile

/-- info: 'SkewRibbonPeriod.rowsEvenCap_of_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowsEvenCap_of_filter

/-- info: 'SkewRibbonPeriod.colsEvenCap_of_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.colsEvenCap_of_filter

/-- info: 'SkewRibbonPeriod.shiftsWeightedCap_of_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.shiftsWeightedCap_of_filter

/-- info: 'SkewRibbonPeriod.scalarSynchronization_of_capSigns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.scalarSynchronization_of_capSigns

/-- info: 'SkewRibbonPeriod.period_rigidity_indicator_capSigns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_indicator_capSigns

/-- info: 'SkewRibbonPeriod.period_rigidity_capSigns_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_capSigns_empty

/-- info: 'SkewRibbonPeriod.period_rigidity_capSigns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_capSigns

/-- info: 'SkewRibbonPeriod.shiftSumSigns_of_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.shiftSumSigns_of_cap

/-- info: 'SkewRibbonPeriod.hall_zero_of_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hall_zero_of_mixed

/-- info: 'SkewRibbonPeriod.private_rows_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.private_rows_even

/-- info: 'SkewRibbonPeriod.private_cols_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.private_cols_even

/-- info: 'SkewRibbonPeriod.count_diff_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.count_diff_height

/-- info: 'SkewRibbonPeriod.period_rigidity_shiftSigns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_shiftSigns

/-- info: 'SkewRibbonPeriod.oneWordSynchronization_of_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.oneWordSynchronization_of_signs

/-- info: 'SkewRibbonPeriod.rows_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rows_inclusion

/-- info: 'SkewRibbonPeriod.cols_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cols_inclusion

/-- info: 'SkewRibbonPeriod.ordinary_rows_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ordinary_rows_inclusion

/-- info: 'SkewRibbonPeriod.row_hall_no_survivor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.row_hall_no_survivor

/-- info: 'SkewRibbonPeriod.col_hall_no_survivor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.col_hall_no_survivor

/-- info: 'SkewRibbonPeriod.ordinary_no_weighted_survivor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ordinary_no_weighted_survivor

/-- info: 'SkewRibbonPeriod.period_rigidity_oneWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_oneWord

/-- info: 'SkewRibbonPeriod.scalarSynchronization_of_oneWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.scalarSynchronization_of_oneWord

/-- info: 'SkewRibbonPeriod.increment_q_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.increment_q_periodic

/-- info: 'SkewRibbonPeriod.period_rigidity_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_lift

/-- info: 'SkewRibbonPeriod.period_rigidity_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_whole

/-- info: 'SkewRibbonPeriod.wholeParentP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wholeParentP

/-- info: 'SkewRibbonPeriod.hasT_of_descentChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hasT_of_descentChain

/-- info: 'SkewRibbonPeriod.terminal_parents_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.terminal_parents_line

/-- info: 'SkewRibbonPeriod.thm_cell_cut_full_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.thm_cell_cut_full_int

/-- info: 'SkewRibbonPeriod.thm_cell_cut_board_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.thm_cell_cut_board_int

/-- info: 'SkewRibbonPeriod.signed_live_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.signed_live_exponent

/-- info: 'SkewRibbonPeriod.signed_live_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.signed_live_count

/-- info: 'SkewRibbonPeriod.wholeParentP_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wholeParentP_both

/-- info: 'SkewRibbonPeriod.boardG_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardG_count

/-- info: 'SkewRibbonPeriod.period_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity

/-- info: 'SkewRibbonPeriod.period_rigidity_of_isRibbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_of_isRibbon

/-- info: 'SkewRibbonPeriod.period_rigidity_of_wholeParentP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_of_wholeParentP

/-- info: 'SkewRibbonPeriod.phaseConfinementWords_of_wholeParentP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.phaseConfinementWords_of_wholeParentP

/-- info: 'SkewRibbonPeriod.words_periodic_of_chart_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.words_periodic_of_chart_all

/-- info: 'SkewRibbonPeriod.hard_domain_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hard_domain_exit

/-- info: 'SkewRibbonPeriod.hard_domain_exit_of_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hard_domain_exit_of_words

/-- info: 'SkewRibbonPeriod.false_of_hasT_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.false_of_hasT_parent

/-- info: 'SkewRibbonPeriod.hasT_coreDiagram_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hasT_coreDiagram_iff

/-- info: 'SkewRibbonPeriod.height_coreDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.height_coreDiagram

/-- info: 'SkewRibbonPeriod.reduction_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_inputs

/-- info: 'SkewRibbonPeriod.reduction_of_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduction_of_entries

/-- info: 'SkewRibbonPeriod.source_minimal_period_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.source_minimal_period_contradiction

/-- info: 'SkewRibbonPeriod.fold_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fold_chart

/-- info: 'SkewRibbonPeriod.lower_full_with_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lower_full_with_exhaustion

/-- info: 'SkewRibbonPeriod.card_filter_le_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_filter_le_step

/-- info: 'SkewRibbonPeriod.height_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.height_step

/-- info: 'SkewRibbonPeriod.height_step_eq_of_indicators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.height_step_eq_of_indicators

/-- info: 'SkewRibbonPeriod.height_erase_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.height_erase_common

/-- info: 'SkewRibbonPeriod.composedSpan_one' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.composedSpan_one

/-- info: 'SkewRibbonPeriod.score_lt_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.score_lt_iff

/-- info: 'SkewRibbonPeriod.score_lt_iff_period_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.score_lt_iff_period_lt

/-- info: 'SkewRibbonPeriod.score_lt_of_span_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.score_lt_of_span_lt

/-- info: 'SkewRibbonPeriod.complete_isHomogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.complete_isHomogeneous

/-- info: 'SkewRibbonPeriod.term_isHomogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.term_isHomogeneous

/-- info: 'SkewRibbonPeriod.term_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.term_eq_zero

/-- info: 'SkewRibbonPeriod.term_degree_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.term_degree_ge

/-- info: 'SkewRibbonPeriod.least_degree_term_fixes_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.least_degree_term_fixes_common

/-- info: 'SkewRibbonPeriod.JointBelow.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.JointBelow.mono

/-- info: 'SkewRibbonPeriod.class_card_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.class_card_lt

/-- info: 'SkewRibbonPeriod.jointAt_of_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.jointAt_of_below

/-- info: 'SkewRibbonPeriod.lower_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lower_full

/-- info: 'SkewRibbonPeriod.local_data_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.local_data_mark

/-- info: 'SkewRibbonPeriod.local_data_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.local_data_windows

/-- info: 'SkewRibbonPeriod.local_data_reconstructs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.local_data_reconstructs

/-- info: 'SkewRibbonPeriod.local_data_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.local_data_words

/-- info: 'SkewRibbonPeriod.local_gluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.local_gluing

/-- info: 'SkewRibbonPeriod.local_gluing_domination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.local_gluing_domination

/-- info: 'SkewGluing.Chart.IsProperLegal.lift_inner_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewGluing.Chart.IsProperLegal.lift_inner_root

/-- info: 'SkewGluing.Chart.IsProperLegal.smaller_divisor_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewGluing.Chart.IsProperLegal.smaller_divisor_root

/-- info: 'SkewGluing.Chart.IsSourceMinimal.outer_period_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewGluing.Chart.IsSourceMinimal.outer_period_dvd

/-- info: 'SkewGluing.Chart.IsSourceMinimal.outer_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewGluing.Chart.IsSourceMinimal.outer_independent

/-- info: 'SkewRibbonPeriod.lineInner_of_translate_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lineInner_of_translate_subset

/-- info: 'SkewRibbonPeriod.exists_translate_subset_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_translate_subset_compose

/-- info: 'SkewRibbonPeriod.change_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.change_outer

/-- info: 'SkewRibbonPeriod.interior_ssubset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.interior_ssubset

/-- info: 'SkewRibbonPeriod.card_component_interior_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_component_interior_lt

/-- info: 'SkewRibbonPeriod.content_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.content_anchor

/-- info: 'SkewRibbonPeriod.anchor_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.anchor_injOn

/-- info: 'SkewRibbonPeriod.card_translate'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_translate'

/-- info: 'SkewRibbonPeriod.strict_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.strict_area

/-- info: 'SkewClassInflation.erosion_lowering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewClassInflation.erosion_lowering

/-- info: 'SkewClassInflation.mem_erodeCells_profileCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewClassInflation.mem_erodeCells_profileCells

/-- info: 'SkewClassInflation.card_erodeCells_profileCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewClassInflation.card_erodeCells_profileCells

/-- info: 'SkewClassInflation.erodedSchur_eq_of_profileSchur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewClassInflation.erodedSchur_eq_of_profileSchur_eq

/-- info: 'SkewClassInflation.zeroFree_class_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewClassInflation.zeroFree_class_transport

/-- info: 'SkewClassInflation.InflateChart.inflate_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewClassInflation.InflateChart.inflate_chart

/-- info: 'SkewRibbonPeriod.restoration_lowest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.restoration_lowest

/-- info: 'SkewRibbonPeriod.schur_add_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.schur_add_ne_zero

/-- info: 'SkewRibbonPeriod.lowest_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lowest_data

/-- info: 'SkewRibbonPeriod.core_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_class

/-- info: 'SkewRibbonPeriod.block_two_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.block_two_stage

/-- info: 'SkewRibbonPeriod.kernel_trivial_of_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.kernel_trivial_of_det

/-- info: 'SkewRibbonPeriod.srcU_two_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.srcU_two_stage

/-- info: 'SkewRibbonPeriod.srcR_coeff_truncation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.srcR_coeff_truncation

/-- info: 'SkewRibbonPeriod.srcV_two_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.srcV_two_stage

/-- info: 'SkewRibbonPeriod.srcL_coeff_truncation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.srcL_coeff_truncation

/-- info: 'SkewRibbonPeriod.der_srcF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.der_srcF

/-- info: 'SkewRibbonPeriod.der_srcF_eq_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.der_srcF_eq_read

/-- info: 'SkewRibbonPeriod.hall_srcF_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hall_srcF_read

/-- info: 'SkewRibbonPeriod.clock_srcF_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clock_srcF_read

/-- info: 'SkewRibbonPeriod.hall_read_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hall_read_eq_zero

/-- info: 'SkewRibbonPeriod.clock_read_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clock_read_eq_zero

/-- info: 'SkewRibbonPeriod.coeff_mul_truncation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coeff_mul_truncation

/-- info: 'SkewRibbonPeriod.srcRL_coeff_truncation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.srcRL_coeff_truncation

/-- info: 'SkewRibbonPeriod.period_rigidity_seam_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_seam_lines

/-- info: 'SkewRibbonPeriod.period_rigidity_two_coincident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_two_coincident

/-- info: 'SkewRibbonPeriod.period_rigidity_coincident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_coincident

/-- info: 'SkewRibbonPeriod.period_rigidity_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_rigidity_clock

/-- info: 'SkewRibbonPeriod.coincidentReader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincidentReader
