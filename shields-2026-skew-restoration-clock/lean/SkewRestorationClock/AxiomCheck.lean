/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.AdmCellAll
import SkewRestorationClock.Cell.AdmCellFree
import SkewRestorationClock.Cell.AdmCellN20bClosed
import SkewRestorationClock.Cell.AdmCellN20bFinal
import SkewRestorationClock.Cell.AdmissionLow
import SkewRestorationClock.Cell.AdmitW1
import SkewRestorationClock.Cell.AdmitW1Instances
import SkewRestorationClock.Cell.AdmitW2Instances
import SkewRestorationClock.Cell.B20StopBranch
import SkewRestorationClock.Cell.BothFreeHeights
import SkewRestorationClock.Cell.BothFreeParts
import SkewRestorationClock.Cell.CellSchurOfChart
import SkewRestorationClock.Cell.ClassifyAtSpanFalse
import SkewRestorationClock.Cell.CopyFreeEnd
import SkewRestorationClock.Cell.CopyRowStripEmpty
import SkewRestorationClock.Cell.CopySelLink
import SkewRestorationClock.Cell.CopySourceComp
import SkewRestorationClock.Cell.CopyTangent
import SkewRestorationClock.Cell.CopyTerminalWitness
import SkewRestorationClock.Cell.CopyTurned
import SkewRestorationClock.Cell.CrossSetting
import SkewRestorationClock.Cell.ExtNrCell
import SkewRestorationClock.Cell.ExtNrFree
import SkewRestorationClock.Cell.ExtensionCalibrationInd
import SkewRestorationClock.Cell.FreeStopB20Counts
import SkewRestorationClock.Cell.FreeStopEarlier
import SkewRestorationClock.Cell.FreeStopHoppInst
import SkewRestorationClock.Cell.FreeStopInst
import SkewRestorationClock.Cell.FreeStopP4Flip
import SkewRestorationClock.Cell.FreeStopPairedEnd
import SkewRestorationClock.Cell.FreeStopRowsRef
import SkewRestorationClock.Cell.FreeStopSpanInst
import SkewRestorationClock.Cell.FreeStopTwoStarts
import SkewRestorationClock.Cell.HsrcOffRow
import SkewRestorationClock.Cell.LemCellBlocksB20
import SkewRestorationClock.Cell.MateMarkChoiceOfInner
import SkewRestorationClock.Cell.N17FirstDirect
import SkewRestorationClock.Cell.N17NoOcc
import SkewRestorationClock.Cell.N17PaperWitness
import SkewRestorationClock.Cell.N17Sums
import SkewRestorationClock.Cell.OneStartExist
import SkewRestorationClock.Cell.P4CellPaired
import SkewRestorationClock.Cell.P4HeadComp
import SkewRestorationClock.Cell.PairCellComposite
import SkewRestorationClock.Cell.PairedChartSourceInst
import SkewRestorationClock.Cell.PoleExpJunk
import SkewRestorationClock.Cell.PropAdmissionOne
import SkewRestorationClock.Cell.SourceCellBlocksB20
import SkewRestorationClock.Cell.SourceCellComposite
import SkewRestorationClock.Cell.SourceComposite
import SkewRestorationClock.Cell.SourceHeadSumsB20
import SkewRestorationClock.Cell.SourceHeadSumsEndB20
import SkewRestorationClock.Cell.SourceNeutralChart
import SkewRestorationClock.Cell.StartsInstanceP4
import SkewRestorationClock.Cell.ThinInclRot
import SkewRestorationClock.Cell.TiedHend
import SkewRestorationClock.Cell.TiedNrFinal
import SkewRestorationClock.Cell.TiedStripFree
import SkewRestorationClock.Cell.TurnedWindow
import SkewRestorationClock.Cell.TwoStartsHoppInst
import SkewRestorationClock.Cell.TwoStartsPaperInst
import SkewRestorationClock.Cell.UniqCellCountsB20
import SkewRestorationClock.Cell.UniqCellCountsB20NoWords
import SkewRestorationClock.Cell.UniqCellIniPlain
import SkewRestorationClock.Cell.UniqCellIniTurned
import SkewRestorationClock.Cell.UniqTotalsOfCaps
import SkewRestorationClock.Cell.UnitGridGlue
import SkewRestorationClock.Cell.WitnessInstance
import SkewRestorationClock.Cell.WitnessNonzero
import SkewRestorationClock.Compensation.Comp2B20Admit
import SkewRestorationClock.Compensation.Comp2B20ThinDev
import SkewRestorationClock.Compensation.Comp2B20Witness
import SkewRestorationClock.Compensation.Comp2Chart215
import SkewRestorationClock.Compensation.Comp2ChildRows
import SkewRestorationClock.Compensation.Comp2CostFinal2
import SkewRestorationClock.Compensation.Comp2CostRow2
import SkewRestorationClock.Compensation.Comp2FixedNonvac
import SkewRestorationClock.Compensation.Comp2FreeSepN20
import SkewRestorationClock.Compensation.Comp2FreeSepT2
import SkewRestorationClock.Compensation.Comp2GammaG
import SkewRestorationClock.Compensation.Comp2HeadsFlagsWitness
import SkewRestorationClock.Compensation.Comp2JointDeltaNonzeroMid
import SkewRestorationClock.Compensation.Comp2KappaLow
import SkewRestorationClock.Compensation.Comp2L2Card
import SkewRestorationClock.Compensation.Comp2MarkCCuts
import SkewRestorationClock.Compensation.Comp2N17Witness
import SkewRestorationClock.Compensation.Comp2OccurrenceProduct
import SkewRestorationClock.Compensation.Comp2PairCellBlocks
import SkewRestorationClock.Compensation.Comp2PairChartIni
import SkewRestorationClock.Compensation.Comp2PairCoveredN20
import SkewRestorationClock.Compensation.Comp2PairNativeHead
import SkewRestorationClock.Compensation.Comp2PairNativeSum
import SkewRestorationClock.Compensation.Comp2PairWitnessN14
import SkewRestorationClock.Compensation.Comp2PairWitnessN20
import SkewRestorationClock.Compensation.Comp2PoleExpansion
import SkewRestorationClock.Compensation.Comp2PrimeLinear
import SkewRestorationClock.Compensation.Comp2PrivFold
import SkewRestorationClock.Compensation.Comp2QrMasks
import SkewRestorationClock.Compensation.Comp2QrWeight
import SkewRestorationClock.Compensation.Comp2SourceChildHead
import SkewRestorationClock.Compensation.Comp2SpanningDistinctN20
import SkewRestorationClock.Compensation.Comp2SpanningN20
import SkewRestorationClock.Compensation.Comp2TwoInputWitness
import SkewRestorationClock.Compensation.Comp2UnionPositive
import SkewRestorationClock.Compensation.FreeActionGrid
import SkewRestorationClock.Compensation.PrivatePeriod18
import SkewRestorationClock.ComposeWindowWords
import SkewRestorationClock.Cyclic.Depth
import SkewRestorationClock.Cyclic.UnitWalkExamples
import SkewRestorationClock.Domino.Bands
import SkewRestorationClock.Domino.CaseKind
import SkewRestorationClock.Domino.CeilBorder
import SkewRestorationClock.Domino.Collective
import SkewRestorationClock.Domino.CollectiveWitness
import SkewRestorationClock.Domino.CyclotomicField
import SkewRestorationClock.Domino.EndsAgree
import SkewRestorationClock.Domino.HeadLayoutInstances
import SkewRestorationClock.Domino.NativeB20
import SkewRestorationClock.Domino.OrderTwoPremises
import SkewRestorationClock.Domino.OrderedWitness
import SkewRestorationClock.Domino.Persistence
import SkewRestorationClock.Domino.PrivateEnd2
import SkewRestorationClock.Domino.SmallerInstance
import SkewRestorationClock.Domino.SmallerSource
import SkewRestorationClock.Domino.SpanHeadCuts
import SkewRestorationClock.Domino.ThinUnitRows
import SkewRestorationClock.Exit.CellsFreeHeads
import SkewRestorationClock.Exit.CellsWindowsRotate
import SkewRestorationClock.Exit.ComposeWindow
import SkewRestorationClock.Exit.HalfSpanRecognition
import SkewRestorationClock.Exit.MultipleCommonWindows
import SkewRestorationClock.Exit.MultipleMirror
import SkewRestorationClock.Exit.NativePairMinors
import SkewRestorationClock.Grid.CellAdmissionP4
import SkewRestorationClock.Grid.CellRoutesP4
import SkewRestorationClock.Grid.ChartSourceWitnessNoFree
import SkewRestorationClock.Grid.CoarseChildren
import SkewRestorationClock.Grid.CoarseInstances
import SkewRestorationClock.Grid.CoveredHeadGeneral
import SkewRestorationClock.Grid.DriverChild
import SkewRestorationClock.Grid.ExtendsFromStrip
import SkewRestorationClock.Grid.ExtensionChild
import SkewRestorationClock.Grid.ExtensionWitness
import SkewRestorationClock.Grid.FiberInputs
import SkewRestorationClock.Grid.FreeActionAllTurn
import SkewRestorationClock.Grid.FreeActionCellN20Rot
import SkewRestorationClock.Grid.FreeActionCellW0
import SkewRestorationClock.Grid.FreeActionInrLf
import SkewRestorationClock.Grid.FreeActionN20Layout
import SkewRestorationClock.Grid.FreeActionNativeEndT2
import SkewRestorationClock.Grid.FreeActionNativeN11
import SkewRestorationClock.Grid.FreeActionNativeN20
import SkewRestorationClock.Grid.FreeFirstSamplesHeld
import SkewRestorationClock.Grid.FreeHeadHeights
import SkewRestorationClock.Grid.L2Trial
import SkewRestorationClock.Grid.LargeOnGridClear
import SkewRestorationClock.Grid.LayoutCuts
import SkewRestorationClock.Grid.MateMarkExists
import SkewRestorationClock.Grid.N20RatioM
import SkewRestorationClock.Grid.NativeLineMark
import SkewRestorationClock.Grid.NativeSlotsInstances
import SkewRestorationClock.Grid.NativeThinInstances
import SkewRestorationClock.Grid.NonribbonThinUnitFalse
import SkewRestorationClock.Grid.OccCharts
import SkewRestorationClock.Grid.P4LineData
import SkewRestorationClock.Grid.PairLayoutReadings
import SkewRestorationClock.Grid.PairedBelowWitness
import SkewRestorationClock.Grid.PrivateBandsWitness
import SkewRestorationClock.Grid.PrivateBitsRibbonFull
import SkewRestorationClock.Grid.PrivateReturnChartP4
import SkewRestorationClock.Grid.PrivateReturnPairs
import SkewRestorationClock.Grid.PrivateReturnWitnessWp1
import SkewRestorationClock.Grid.ProfileOccWitness
import SkewRestorationClock.Grid.RibbonNonspanningFalse
import SkewRestorationClock.Grid.StrictInstance
import SkewRestorationClock.Grid.StripRows
import SkewRestorationClock.Grid.ThmPitchW0
import SkewRestorationClock.Grid.Witness4Layout
import SkewRestorationClock.GridSupport
import SkewRestorationClock.HeadlineProofs
import SkewRestorationClock.Operators.HeadsEdgeCommon
import SkewRestorationClock.Operators.HeadsInclSumStat
import SkewRestorationClock.Operators.HeadsSwapWitness
import SkewRestorationClock.Operators.HeadsXAllZero
import SkewRestorationClock.Operators.JacobiPadded
import SkewRestorationClock.Operators.SpanHeadCore
import SkewRestorationClock.Operators.SpanHeadResidueAbs
import SkewRestorationClock.Operators.SpanHeadResidueFinal
import SkewRestorationClock.Operators.Tied2AltRefute
import SkewRestorationClock.Operators.Tied2Closed
import SkewRestorationClock.Operators.Tied2DeltaRefl
import SkewRestorationClock.Operators.Tied2HeightsSig
import SkewRestorationClock.Operators.Tied2InstGen4More
import SkewRestorationClock.Operators.Tied2MateSums
import SkewRestorationClock.Operators.Tied2N17Source
import SkewRestorationClock.Operators.Tied2SelfMateInst
import SkewRestorationClock.Operators.Tied2SplitRest
import SkewRestorationClock.Operators.Tied2TiedRot
import SkewRestorationClock.Operators.Tied2TwoSelIncl3
import SkewRestorationClock.Operators.Tied2UniqueDiagWit
import SkewRestorationClock.Operators.Tied2UnitAll
import SkewRestorationClock.Operators.UniqueEndDiff
import SkewRestorationClock.Operators.UniqueEndUnitHeads
import SkewRestorationClock.Operators.Witness
import SkewRestorationClock.Probes.CompositeDataChartWitness
import SkewRestorationClock.Probes.CoveredWindowInstance
import SkewRestorationClock.Probes.CoveredWindowN6
import SkewRestorationClock.Probes.Fiber
import SkewRestorationClock.Probes.IntervalProjectionWitness
import SkewRestorationClock.Probes.LargeHeightsWitness
import SkewRestorationClock.Probes.MateEndBlocksTurnedWitness
import SkewRestorationClock.Probes.N20FFinal
import SkewRestorationClock.Probes.NongridCut
import SkewRestorationClock.Probes.P4FlipFinal
import SkewRestorationClock.Probes.ParentCutsRowsWitness
import SkewRestorationClock.Probes.PrincipalBlockConjWitness
import SkewRestorationClock.Probes.PrivateReturnFinal3
import SkewRestorationClock.Probes.ThinRunObstruction
import SkewRestorationClock.Probes.Witness5Reading
import SkewRestorationClock.Proper.LiftFourier
import SkewRestorationClock.Ribbon.AltCut
import SkewRestorationClock.Ribbon.EnergyDriver
import SkewRestorationClock.Ribbon.NonCancel
import SkewRestorationClock.Ribbon.SourceShapeSingle
import SkewRestorationClock.Ribbon.WindowMonic
import SkewRestorationClock.Strip.Witness
import SkewRestorationClock.Strip.WordsCalib
import SkewRestorationClock.Strip.WordsGridBaseCex
import SkewRestorationClock.Strip.WordsInstance
import SkewRestorationClock.Strip.WordsPairTranspose
import SkewRestorationClock.Strip.WordsPrivM6Actual
import SkewRestorationClock.Strip.WordsTerminalPairs
import SkewRestorationClock.UniformSharedHeads
import SkewRestorationClock.Windows.BorderProfileMonic
import SkewRestorationClock.Windows.BordersWinB20Shifted
import SkewRestorationClock.Windows.BordersWinChartEnds
import SkewRestorationClock.Windows.BordersWinClosingThin
import SkewRestorationClock.Windows.BordersWinEmptyPrivate
import SkewRestorationClock.Windows.BordersWinInnerChart
import SkewRestorationClock.Windows.BordersWinInnerOcc
import SkewRestorationClock.Windows.BordersWinLargePrivate
import SkewRestorationClock.Windows.BordersWinLayoutCutsWitness
import SkewRestorationClock.Windows.BordersWinRunEnds
import SkewRestorationClock.Windows.BordersWinThinSpan
import SkewRestorationClock.Windows.BordersWinTrailingChart
import SkewRestorationClock.Windows.BordersWinTrailingIff
import SkewRestorationClock.Windows.BordersWinWitness

/-!
# Axiom footprint of the headline results

Pins each headline result to its axiom footprint, so a `sorry` or an axiom entering a
dependency fails the build.  The imports are the modules no other module imports, so the
guarded declarations are all in scope.
-/

-- Cell.AdmissionCases
/-- info: 'SkewRestorationClock.Cell.admission_of_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admission_of_cases

-- Cell.AdmissionLow
/-- info: 'SkewRestorationClock.Cell.admission_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admission_of_cell

-- Cell.AdmissionStarts
/-- info: 'SkewRestorationClock.Cell.admission_of_start_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admission_of_start_cases

-- Cell.AdmitConverseMark
/-- info: 'SkewRestorationClock.Cell.admitsLegalMark_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admitsLegalMark_iff

/-- info: 'SkewRestorationClock.Cell.terminalInInitial_of_admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.terminalInInitial_of_admits

/-- info: 'SkewRestorationClock.Cell.terminalInInitial_of_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.terminalInInitial_of_legal

-- Cell.AdmitMate
/-- info: 'SkewRestorationClock.Cell.admitsLegalMark_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admitsLegalMark_of_cuts

/-- info: 'SkewRestorationClock.Cell.admitsLegalMark_of_mate_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admitsLegalMark_of_mate_operator

/-- info: 'SkewRestorationClock.Cell.p4Cell_admits_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4Cell_admits_of_cuts

/-- info: 'SkewRestorationClock.Cell.pairCell_admits_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.pairCell_admits_of_cuts

-- Cell.AdmitProfile
/-- info: 'SkewRestorationClock.Cell.admitsLegalMark_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admitsLegalMark_of_heights

/-- info: 'SkewRestorationClock.Cell.terminalInInitial_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.terminalInInitial_of_heights

/-- info: 'SkewRestorationClock.Cell.terminalInInitial_of_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.terminalInInitial_of_operator

-- Cell.AdmitW1
/-- info: 'SkewRestorationClock.Cell.admitsLegalMark_w1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admitsLegalMark_w1

/-- info: 'SkewRestorationClock.Cell.p4Cell_admits_w1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4Cell_admits_w1

-- Cell.AdmitW1Instances
/-- info: 'SkewRestorationClock.Cell.admits_w1_p3_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admits_w1_p3_c

/-- info: 'SkewRestorationClock.Cell.admits_w1_p5_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admits_w1_p5_c

-- Cell.AdmitW2Instances
/-- info: 'SkewRestorationClock.Cell.admits_w2_p3_yes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admits_w2_p3_yes

/-- info: 'SkewRestorationClock.Cell.no_candidate_w2_p3_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.no_candidate_w2_p3_no

/-- info: 'SkewRestorationClock.Cell.not_terminalInInitial_w2_p3_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.not_terminalInInitial_w2_p3_no

-- Cell.B20E
/-- info: 'SkewRestorationClock.Cell.b20_freeFirst_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_freeFirst_all

/-- info: 'SkewRestorationClock.Cell.b20_hfree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_hfree

/-- info: 'SkewRestorationClock.Cell.b20_hpaired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_hpaired

-- Cell.B20FreeStop
/-- info: 'SkewRestorationClock.Cell.b20Mate_free_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20Mate_free_stop

-- Cell.B20Pivot
/-- info: 'SkewRestorationClock.Cell.b20Mate_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20Mate_pivot

-- Cell.B20RotE
/-- info: 'SkewRestorationClock.Cell.b20R_freeFirst_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20R_freeFirst_all

/-- info: 'SkewRestorationClock.Cell.b20R_hpaired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20R_hpaired

-- Cell.B20RotHfree
/-- info: 'SkewRestorationClock.Cell.b20Mate_hfree_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20Mate_hfree_minus

-- Cell.B20Y
/-- info: 'SkewRestorationClock.Cell.b20Mate_Y_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20Mate_Y_zero

/-- info: 'SkewRestorationClock.Cell.b20Mate_hy1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20Mate_hy1

-- Cell.CaseInputs
/-- info: 'SkewRestorationClock.Cell.const_of_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.const_of_common

/-- info: 'SkewRestorationClock.Cell.edV_cell_eq_projExpr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.edV_cell_eq_projExpr

/-- info: 'SkewRestorationClock.Cell.sum_AQ_of_hopp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.sum_AQ_of_hopp

-- Cell.CellBlocksCross
/-- info: 'SkewRestorationClock.Cell.bVec_eq_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.bVec_eq_of_blocks

/-- info: 'SkewRestorationClock.Cell.cross_of_shapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cross_of_shapes

-- Cell.CellBlocksTwo
/-- info: 'SkewRestorationClock.Cell.cell_blocks_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cell_blocks_two

/-- info: 'SkewRestorationClock.Cell.dot_b_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.dot_b_two

/-- info: 'SkewRestorationClock.Cell.startVariation_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.startVariation_two

-- Cell.CellDot
/-- info: 'SkewRestorationClock.Cell.dot_b_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.dot_b_pair

-- Cell.CellShape
/-- info: 'SkewRestorationClock.Cell.cellRead_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cellRead_five

/-- info: 'SkewRestorationClock.Cell.cell_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cell_window

/-- info: 'SkewRestorationClock.Cell.unit_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.unit_prefix

-- Cell.CompDataGeneral
/-- info: 'SkewRestorationClock.Cell.compData_of_posComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.compData_of_posComp

-- Cell.CompUnitBlocks
/-- info: 'SkewRestorationClock.Cell.cellBlocksEq_of_board' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cellBlocksEq_of_board

-- Cell.CompUnitBlocksPair
/-- info: 'SkewRestorationClock.Cell.pairMate_cellBlocksEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.pairMate_cellBlocksEq

-- Cell.CompUnitCellRead
/-- info: 'SkewRestorationClock.Cell.cellRead_of_posComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cellRead_of_posComp

/-- info: 'SkewRestorationClock.Cell.cellRead_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cellRead_of_profile

-- Cell.CompositePaired
/-- info: 'SkewRestorationClock.Cell.paired_cell_of_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.paired_cell_of_composite

-- Cell.CopyBorderVec
/-- info: 'SkewRestorationClock.Cell.border_vec_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.border_vec_congr

-- Cell.CopyGlue
/-- info: 'SkewRestorationClock.Cell.freeFirst_vec_of_border_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirst_vec_of_border_data

-- Cell.CopyPair
/-- info: 'SkewRestorationClock.Cell.cell_blocks_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cell_blocks_pair

-- Cell.CopyWire
/-- info: 'SkewRestorationClock.Cell.freeFirstEq_of_small_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirstEq_of_small_gen

-- Cell.CountsGlue
/-- info: 'SkewRestorationClock.Cell.sum_drop_of_totalDrop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.sum_drop_of_totalDrop

-- Cell.CoveredHeadP
/-- info: 'SkewRestorationClock.Ribbon.b20Mate_coveredHeadAtP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.b20Mate_coveredHeadAtP

/-- info: 'SkewRestorationClock.Ribbon.cellSchur_pairMark_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.cellSchur_pairMark_E

/-- info: 'SkewRestorationClock.Ribbon.coveredHeadAtP_of_component_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.coveredHeadAtP_of_component_one

/-- info: 'SkewRestorationClock.Ribbon.pairMate_coveredHeadAtP_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.pairMate_coveredHeadAtP_two

-- Cell.EdgeSumPoly
/-- info: 'SkewRestorationClock.Cell.edge_sum_common_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.edge_sum_common_poly

-- Cell.FirstHeadAssembly
/-- info: 'SkewRestorationClock.Cell.firstHeadBetween_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstHeadBetween_single

-- Cell.FirstHeadDirectSweep
/-- info: 'SkewRestorationClock.Cell.fhb_b20Mate_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.fhb_b20Mate_3

/-- info: 'SkewRestorationClock.Cell.not_fhb_b20Mate_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.not_fhb_b20Mate_18

-- Cell.FirstHeadSingleOcc
/-- info: 'SkewRestorationClock.Cell.firstHeadBetween_single_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstHeadBetween_single_occ

-- Cell.FreeEdgeBoard
/-- info: 'SkewRestorationClock.Cell.free_edge_of_boards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.free_edge_of_boards

-- Cell.FreeFirstGenNone
/-- info: 'SkewRestorationClock.Cell.hfree_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hfree_of_windows

-- Cell.FreeFirstGenPair
/-- info: 'SkewRestorationClock.Cell.pair_freeFirst_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.pair_freeFirst_of_windows

-- Cell.FreeFirstGenPrime
/-- info: 'SkewRestorationClock.Cell.freeFirstBorderDataAt_of_windows'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirstBorderDataAt_of_windows'

/-- info: 'SkewRestorationClock.Cell.prime_data_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prime_data_of_cell

-- Cell.FreeStopAdmit
/-- info: 'SkewRestorationClock.Cell.admission_of_profiles_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admission_of_profiles_none

-- Cell.FreeStopAdmitInst
/-- info: 'SkewRestorationClock.Cell.b20Cell_admits_of_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20Cell_admits_of_enter

-- Cell.FreeStopAdmitLow
/-- info: 'SkewRestorationClock.Cell.admission_of_start_cases_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admission_of_start_cases_low

-- Cell.FreeStopB20Chart
/-- info: 'SkewRestorationClock.Cell.b20ChartP_not_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20ChartP_not_ribbon

/-- info: 'SkewRestorationClock.Cell.b20Mate_freeHeadCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20Mate_freeHeadCuts

/-- info: 'SkewRestorationClock.Cell.b20_chart_boardData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_chart_boardData

-- Cell.FreeStopB20Counts
/-- info: 'SkewRestorationClock.Cell.b20_uniqueEndDiag_of_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_uniqueEndDiag_of_counts

-- Cell.FreeStopB20Source
/-- info: 'SkewRestorationClock.Cell.b20_firstRowStop_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_firstRowStop_of_data

/-- info: 'SkewRestorationClock.Cell.b20_source_hne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_source_hne

/-- info: 'SkewRestorationClock.Cell.b20_source_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_source_inputs

-- Cell.FreeStopB20Stop
/-- info: 'SkewRestorationClock.Cell.b20_firstRowStop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_firstRowStop

/-- info: 'SkewRestorationClock.Cell.hrun_of_stop_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hrun_of_stop_one

-- Cell.FreeStopBoards
/-- info: 'SkewRestorationClock.Cell.admission_of_free_rows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admission_of_free_rows_eq

/-- info: 'SkewRestorationClock.Cell.incl_of_positive_rows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.incl_of_positive_rows_eq

/-- info: 'SkewRestorationClock.Cell.lem_free_stop_of_boards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_of_boards

-- Cell.FreeStopCaps
/-- info: 'SkewRestorationClock.Operators.caps_starts_of_capStarts_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.caps_starts_of_capStarts_single

-- Cell.FreeStopCapsLoc
/-- info: 'SkewRestorationClock.Operators.capStarts_of_chart_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.capStarts_of_chart_loc

/-- info: 'SkewRestorationClock.Operators.chart_alt_plain_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.chart_alt_plain_loc

/-- info: 'SkewRestorationClock.Operators.chart_alt_turn_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.chart_alt_turn_loc

/-- info: 'SkewRestorationClock.Operators.chart_heads_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.chart_heads_loc

-- Cell.FreeStopCases
/-- info: 'SkewRestorationClock.Cell.signatureCase_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.signatureCase_of_source

-- Cell.FreeStopChart
/-- info: 'SkewRestorationClock.Cell.enterBoardData_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.enterBoardData_of_chart

/-- info: 'SkewRestorationClock.Cell.enterBoardData_of_chart_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.enterBoardData_of_chart_at

-- Cell.FreeStopChartSig
/-- info: 'SkewRestorationClock.Cell.firstRowSingle_of_source_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstRowSingle_of_source_ne

/-- info: 'SkewRestorationClock.Cell.firstRowSingle_of_source_stat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstRowSingle_of_source_stat

/-- info: 'SkewRestorationClock.Cell.row0_ne_zero_iff_readSig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.row0_ne_zero_iff_readSig

/-- info: 'SkewRestorationClock.Cell.uniqueEndDiag_of_startInd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.uniqueEndDiag_of_startInd

-- Cell.FreeStopCuts
/-- info: 'SkewRestorationClock.Cell.enterCuts_of_freeHeadCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.enterCuts_of_freeHeadCuts

-- Cell.FreeStopData
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_boards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_boards

/-- info: 'SkewRestorationClock.Cell.lem_free_stop_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_data

-- Cell.FreeStopEndInst
/-- info: 'SkewRestorationClock.Cell.b20_endHeadsOfData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_endHeadsOfData

-- Cell.FreeStopHeights
/-- info: 'SkewRestorationClock.Cell.capStarts_of_free_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.capStarts_of_free_heads

/-- info: 'SkewRestorationClock.Cell.free_heads_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.free_heads_heights

-- Cell.FreeStopHopp
/-- info: 'SkewRestorationClock.Cell.hopp_E_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hopp_E_form

/-- info: 'SkewRestorationClock.Cell.hopp_of_source_head_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hopp_of_source_head_rows

-- Cell.FreeStopHoppInst
/-- info: 'SkewRestorationClock.Cell.hopp_of_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hopp_of_profiles

/-- info: 'SkewRestorationClock.Cell.p4Mate_hopp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4Mate_hopp

/-- info: 'SkewRestorationClock.Cell.p4Src_rows_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4Src_rows_initial

/-- info: 'SkewRestorationClock.Cell.p4Src_rows_initial_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4Src_rows_initial_turn

-- Cell.FreeStopInst
/-- info: 'SkewRestorationClock.Cell.b20Cell_admits_of_rows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20Cell_admits_of_rows_eq

-- Cell.FreeStopMirror
/-- info: 'SkewRestorationClock.Cell.mirror_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.mirror_adj

/-- info: 'SkewRestorationClock.Cell.pivot_of_adj_first_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.pivot_of_adj_first_row

-- Cell.FreeStopNeutral
/-- info: 'SkewRestorationClock.Operators.hN_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hN_of_free

/-- info: 'SkewRestorationClock.Operators.head_sel_eq_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.head_sel_eq_loc

/-- info: 'SkewRestorationClock.Operators.source_corners_zero_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.source_corners_zero_of_cuts

/-- info: 'SkewRestorationClock.Operators.source_heads_eq_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.source_heads_eq_loc

-- Cell.FreeStopP4Flip
/-- info: 'SkewRestorationClock.Cell.not_both_cuts_of_height_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.not_both_cuts_of_height_ne

/-- info: 'SkewRestorationClock.Cell.p4OuterM_height_one_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4OuterM_height_one_ne

-- Cell.FreeStopPair
/-- info: 'SkewRestorationClock.Cell.admission_of_enter_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admission_of_enter_incl

/-- info: 'SkewRestorationClock.Cell.enter_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.enter_of_data

/-- info: 'SkewRestorationClock.Cell.incl_mate_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.incl_mate_single

/-- info: 'SkewRestorationClock.Cell.incl_mate_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.incl_mate_stop

/-- info: 'SkewRestorationClock.Cell.incl_mate_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.incl_mate_unit

/-- info: 'SkewRestorationClock.Cell.incl_mate_zero_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.incl_mate_zero_row

-- Cell.FreeStopPairInst
/-- info: 'SkewRestorationClock.Cell.b20Mate_incl_of_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20Mate_incl_of_pivot

/-- info: 'SkewRestorationClock.Cell.b20Mate_mirror_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20Mate_mirror_adj

-- Cell.FreeStopPairedEnd
/-- info: 'SkewRestorationClock.Cell.pairedEndEq_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.pairedEndEq_of_cell

-- Cell.FreeStopPivot
/-- info: 'SkewRestorationClock.Cell.firstRowStop_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstRowStop_of_data

/-- info: 'SkewRestorationClock.Cell.first_row_eq_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.first_row_eq_of_free

/-- info: 'SkewRestorationClock.Cell.pivot_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.pivot_of_data

-- Cell.FreeStopPole
/-- info: 'SkewRestorationClock.Cell.uniqueEndDiag_of_counts_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.uniqueEndDiag_of_counts_pole

-- Cell.FreeStopProfiles
/-- info: 'SkewRestorationClock.Cell.chi_of_profile_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.chi_of_profile_pair

/-- info: 'SkewRestorationClock.Cell.exists_enterBoardData_of_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.exists_enterBoardData_of_profiles

-- Cell.FreeStopRun
/-- info: 'SkewRestorationClock.Cell.hrun_of_free_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hrun_of_free_stop

/-- info: 'SkewRestorationClock.Cell.lem_free_stop_of_families' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_of_families

-- Cell.FreeStopSignature
/-- info: 'SkewRestorationClock.Cell.firstRowSigAt_mirror_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstRowSigAt_mirror_of_data

/-- info: 'SkewRestorationClock.Cell.firstRowSigAt_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstRowSigAt_of_data

/-- info: 'SkewRestorationClock.Cell.row0_entry_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.row0_entry_der

/-- info: 'SkewRestorationClock.Cell.row0_mate_ne_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.row0_mate_ne_of_ne

-- Cell.FreeStopSpan
/-- info: 'SkewRestorationClock.Cell.hopp_of_enterOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hopp_of_enterOut

/-- info: 'SkewRestorationClock.Cell.incl_mate_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.incl_mate_dichotomy

/-- info: 'SkewRestorationClock.Cell.stopAt_of_cell_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.stopAt_of_cell_start

/-- info: 'SkewRestorationClock.Cell.stopAt_of_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.stopAt_of_spanning

-- Cell.FreeStopSpanInst
/-- info: 'SkewRestorationClock.Cell.m5_stopAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.m5_stopAt_one

/-- info: 'SkewRestorationClock.Cell.q5_stopAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.q5_stopAt_one

-- Cell.FreeStopSpanLocal
/-- info: 'SkewRestorationClock.Cell.incl_of_chart_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.incl_of_chart_corner

/-- info: 'SkewRestorationClock.Cell.stopAt_of_chart_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.stopAt_of_chart_corner

-- Cell.FreeStopSrc
/-- info: 'SkewRestorationClock.Cell.cutPair_transfer_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cutPair_transfer_back

/-- info: 'SkewRestorationClock.Cell.edgeCutSets_of_freeHeadCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.edgeCutSets_of_freeHeadCuts

/-- info: 'SkewRestorationClock.Cell.free_stop_enter_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.free_stop_enter_of_data

/-- info: 'SkewRestorationClock.Cell.hsrc_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hsrc_of_data

-- Cell.FreeStopTied
/-- info: 'SkewRestorationClock.Cell.admission_of_profiles_none'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admission_of_profiles_none'

/-- info: 'SkewRestorationClock.Cell.tiedIncl_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.tiedIncl_of_strip

-- Cell.FreeStopTurn
/-- info: 'SkewRestorationClock.Cell.EnterBoardData.turn_boards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.EnterBoardData.turn_boards

/-- info: 'SkewRestorationClock.Cell.antiT_castBoard_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.antiT_castBoard_rotate

/-- info: 'SkewRestorationClock.Cell.enter_of_data_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.enter_of_data_turn

-- Cell.FreeStopTwelve
/-- info: 'SkewRestorationClock.Cell.twelve_cuts_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.twelve_cuts_of_free

-- Cell.FreeStopTwoStarts
/-- info: 'SkewRestorationClock.Cell.twoStartsCase_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.twoStartsCase_iff

/-- info: 'SkewRestorationClock.Strip.tsE_twoStartsCase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsE_twoStartsCase

-- Cell.FreeStopUnique
/-- info: 'SkewRestorationClock.Cell.uniqueEndDiag_of_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.uniqueEndDiag_of_counts

-- Cell.FreeStopUniqueCaps
/-- info: 'SkewRestorationClock.Operators.uniqueCaps_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.uniqueCaps_of_free

-- Cell.FreeStopWitness
/-- info: 'SkewRestorationClock.Cell.b20Mate_incl_mate_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20Mate_incl_mate_single

/-- info: 'SkewRestorationClock.Cell.b20_enterBoardData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_enterBoardData

-- Cell.HeadLayoutP
/-- info: 'SkewRestorationClock.Ribbon.b20MateR_headLayoutP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.b20MateR_headLayoutP

/-- info: 'SkewRestorationClock.Ribbon.b20Mate_headLayoutP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.b20Mate_headLayoutP

/-- info: 'SkewRestorationClock.Ribbon.pairMate_headLayoutP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.pairMate_headLayoutP

/-- info: 'SkewRestorationClock.Ribbon.pairSrc_headLayoutP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.pairSrc_headLayoutP

-- Cell.N17BothChart
/-- info: 'SkewRestorationClock.Cell.n17_both_blocks_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17_both_blocks_of_chart

/-- info: 'SkewRestorationClock.Cell.n17_both_blocks_of_chart_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17_both_blocks_of_chart_delta

/-- info: 'SkewRestorationClock.Cell.n17_both_blocks_of_chart_turned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17_both_blocks_of_chart_turned

/-- info: 'SkewRestorationClock.Cell.n17_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17_chart

/-- info: 'SkewRestorationClock.Cell.n17y_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17y_chart

/-- info: 'SkewRestorationClock.Cell.n17y_corners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17y_corners

/-- info: 'SkewRestorationClock.Cell.n17y_hone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17y_hone

-- Cell.N17BothHyp
/-- info: 'SkewRestorationClock.Cell.corner_zero_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.corner_zero_cast

/-- info: 'SkewRestorationClock.Cell.corner_zero_cast_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.corner_zero_cast_turn

/-- info: 'SkewRestorationClock.Cell.corner_zero_of_cut_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.corner_zero_of_cut_in

/-- info: 'SkewRestorationClock.Cell.n17_both_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17_both_blocks

/-- info: 'SkewRestorationClock.Cell.n17x_conjN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17x_conjN

/-- info: 'SkewRestorationClock.Cell.n17x_conjN'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17x_conjN'

/-- info: 'SkewRestorationClock.Cell.n17x_cut4_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17x_cut4_13

/-- info: 'SkewRestorationClock.Cell.n17x_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17x_heights

/-- info: 'SkewRestorationClock.Cell.n17x_heights'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17x_heights'

/-- info: 'SkewRestorationClock.Cell.n17x_hm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17x_hm

/-- info: 'SkewRestorationClock.Cell.n17x_hone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17x_hone

/-- info: 'SkewRestorationClock.Cell.n17x_hsrcIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17x_hsrcIncl

/-- info: 'SkewRestorationClock.Cell.n17x_outer_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17x_outer_span

-- Cell.N17FirstDirect
/-- info: 'SkewRestorationClock.Cell.n17Mate_firstHeadBetween_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17Mate_firstHeadBetween_direct

-- Cell.N20bCounts
/-- info: 'SkewRestorationClock.Cell.b20_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_counts

-- Cell.N20bEnter
/-- info: 'SkewRestorationClock.Cell.b20Mate_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20Mate_enter

-- Cell.N20bFirstDirect
/-- info: 'SkewRestorationClock.Cell.b20Mate_firstHeadBetween_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20Mate_firstHeadBetween_direct

-- Cell.P4Final
/-- info: 'SkewRestorationClock.Cell.p4_freeFirst_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4_freeFirst_all

/-- info: 'SkewRestorationClock.Cell.p4_hfree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4_hfree

-- Cell.Pair20Admit
/-- info: 'SkewRestorationClock.Cell.pairCell_admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.pairCell_admits

/-- info: 'SkewRestorationClock.Cell.pairCell_hop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.pairCell_hop

-- Cell.Pair20Hfree
/-- info: 'SkewRestorationClock.Cell.pair_hfree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.pair_hfree

-- Cell.Pair20Paired
/-- info: 'SkewRestorationClock.Cell.pair_freeFirst_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.pair_freeFirst_all

/-- info: 'SkewRestorationClock.Cell.pair_hpaired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.pair_hpaired

-- Cell.PairedW1
/-- info: 'SkewRestorationClock.Cell.paired_w1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.paired_w1

-- Cell.Pivot
/-- info: 'SkewRestorationClock.Cell.first_row_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.first_row_of_free

/-- info: 'SkewRestorationClock.Cell.pivot_of_first_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.pivot_of_first_rows

-- Cell.PoleExpJunk
/-- info: 'SkewRestorationClock.Cell.not_forall_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.not_forall_drop

/-- info: 'SkewRestorationClock.Cell.not_forall_start_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.not_forall_start_one

-- Cell.PoleExpUnsat
/-- info: 'SkewRestorationClock.Cell.hPc_unsat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hPc_unsat

-- Cell.SourceCompose
/-- info: 'SkewRestorationClock.Cell.sourceTiedWords_of_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.sourceTiedWords_of_compose

-- Cell.SourceNeutralComposite
/-- info: 'SkewRestorationClock.Cell.sourceNeutral_of_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.sourceNeutral_of_legal

-- Cell.ThinInclRot
/-- info: 'SkewRestorationClock.Grid.b20MateR_thinInclAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.b20MateR_thinInclAt

/-- info: 'SkewRestorationClock.Grid.thinParentR_thinInclAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.thinParentR_thinInclAt

-- Cell.TiedStrip
/-- info: 'SkewRestorationClock.Cell.conj_of_signature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.conj_of_signature

/-- info: 'SkewRestorationClock.Cell.firstHeadBetween_tied_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstHeadBetween_tied_strip

/-- info: 'SkewRestorationClock.Cell.tiedHeights_of_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.tiedHeights_of_compose

-- Cell.TiedWordsC
/-- info: 'SkewRestorationClock.Cell.firstHeadBetween_tied_words_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstHeadBetween_tied_words_c

-- Cell.TwoStartCuts
/-- info: 'SkewRestorationClock.Strip.tsA_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsA_cuts

/-- info: 'SkewRestorationClock.Strip.tsB_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsB_cuts

-- Cell.TwoStartFinal
/-- info: 'SkewRestorationClock.Strip.tsA_two_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsA_two_starts

-- Cell.TwoStartPair
/-- info: 'SkewRestorationClock.Strip.tsA_headLayoutP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsA_headLayoutP

/-- info: 'SkewRestorationClock.Strip.tsB_headLayoutP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsB_headLayoutP

/-- info: 'SkewRestorationClock.Strip.tsSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsSchur

-- Cell.TwoStartRead
/-- info: 'SkewRestorationClock.Strip.tsA_cellRead1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsA_cellRead1

/-- info: 'SkewRestorationClock.Strip.tsA_cellRead2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsA_cellRead2

/-- info: 'SkewRestorationClock.Strip.tsA_hCY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsA_hCY

/-- info: 'SkewRestorationClock.Strip.tsA_hCYt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsA_hCYt

/-- info: 'SkewRestorationClock.Strip.tsA_hIY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsA_hIY

/-- info: 'SkewRestorationClock.Strip.tsA_hIYt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsA_hIYt

-- Cell.TwoStartsBoardCut
/-- info: 'SkewRestorationClock.Cell.compInv_cuts_of_board' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.compInv_cuts_of_board

-- Cell.TwoStartsChi
/-- info: 'SkewRestorationClock.Cell.dLgy_zero_of_cellRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.dLgy_zero_of_cellRead

-- Cell.TwoStartsCompCut
/-- info: 'SkewRestorationClock.Cell.compInv_cuts_of_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.compInv_cuts_of_counts

-- Cell.TwoStartsEdge
/-- info: 'SkewRestorationClock.Cell.hcommon_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hcommon_of_source

-- Cell.TwoStartsEdgeInst
/-- info: 'SkewRestorationClock.Strip.tsA_hcommon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsA_hcommon

-- Cell.TwoStartsFixed
/-- info: 'SkewRestorationClock.Cell.fixed_cell_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.fixed_cell_data

-- Cell.TwoStartsGen
/-- info: 'SkewRestorationClock.Cell.hS_of_source_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hS_of_source_heads

/-- info: 'SkewRestorationClock.Cell.hopp_of_common_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hopp_of_common_sum

/-- info: 'SkewRestorationClock.Cell.startVariation_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.startVariation_of_cells

-- Cell.TwoStartsGenInst
/-- info: 'SkewRestorationClock.Strip.tsA_startVariation_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsA_startVariation_gen

-- Cell.TwoStartsHopp
/-- info: 'SkewRestorationClock.Cell.hopp_of_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hopp_of_enter

-- Cell.TwoStartsHoppInst
/-- info: 'SkewRestorationClock.Strip.tsA_hopp_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsA_hopp_src

-- Cell.TwoStartsHoppSrc
/-- info: 'SkewRestorationClock.Cell.hopp_of_source_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hopp_of_source_rows

-- Cell.TwoStartsLow
/-- info: 'SkewRestorationClock.Cell.lem_two_starts_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_two_starts_low

-- Cell.TwoStartsSource
/-- info: 'SkewRestorationClock.Cell.hS_of_source_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hS_of_source_fixed

-- Cell.TwoStartsSrcRows
/-- info: 'SkewRestorationClock.Strip.source_rows_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.source_rows_initial

/-- info: 'SkewRestorationClock.Strip.source_rows_initial_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.source_rows_initial_turn

-- Cell.TwoStartsSrcRowsInst
/-- info: 'SkewRestorationClock.Strip.tsB_rows_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsB_rows_initial

/-- info: 'SkewRestorationClock.Strip.tsO1_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsO1_strip

-- Compensation.Comp2AdmitX1
/-- info: 'SkewRestorationClock.Cell.terminalInInitial_of_x1_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.terminalInInitial_of_x1_zero

-- Compensation.Comp2AffineLine
/-- info: 'SkewRestorationClock.Compensation.gauged_on_affine_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.gauged_on_affine_line

/-- info: 'SkewRestorationClock.Compensation.padded_on_affine_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.padded_on_affine_line

-- Compensation.Comp2Assemble
/-- info: 'SkewRestorationClock.Compensation.last_column_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.last_column_of_inputs

-- Compensation.Comp2B20Admit
/-- info: 'SkewRestorationClock.Cell.b20_admitsLegalMark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_admitsLegalMark

/-- info: 'SkewRestorationClock.Cell.b20_terminalInInitial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_terminalInInitial

-- Compensation.Comp2B20Final
/-- info: 'SkewRestorationClock.Cell.b20_incl_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_incl_final

-- Compensation.Comp2B20ThinDev
/-- info: 'SkewRestorationClock.Compensation.b20Mate_enterLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.b20Mate_enterLower

/-- info: 'SkewRestorationClock.Compensation.b20Mate_headDev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.b20Mate_headDev

/-- info: 'SkewRestorationClock.Compensation.b20Mate_plain_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.b20Mate_plain_flags

/-- info: 'SkewRestorationClock.Compensation.b20Mate_thinLowerAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.b20Mate_thinLowerAt

/-- info: 'SkewRestorationClock.Compensation.b20Mate_turned_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.b20Mate_turned_flags

-- Compensation.Comp2B20Witness
/-- info: 'SkewRestorationClock.Cell.b20_incl_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_incl_witness

-- Compensation.Comp2B20X1
/-- info: 'SkewRestorationClock.Cell.b20Mate_x1_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20Mate_x1_zero

-- Compensation.Comp2Between
/-- info: 'SkewRestorationClock.Compensation.between_balanced_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.between_balanced_neutral

/-- info: 'SkewRestorationClock.Compensation.neutral_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.neutral_between

-- Compensation.Comp2Boards
/-- info: 'SkewRestorationClock.Compensation.firstRowReach_of_boards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.firstRowReach_of_boards

-- Compensation.Comp2BorderAt
/-- info: 'SkewRestorationClock.Grid.border_small_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.border_small_at

-- Compensation.Comp2Caps
/-- info: 'SkewRestorationClock.Compensation.incl_of_betweenCaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.incl_of_betweenCaps

/-- info: 'SkewRestorationClock.Compensation.initialCap_of_include' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.initialCap_of_include

/-- info: 'SkewRestorationClock.Compensation.two_frames_of_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.two_frames_of_caps

-- Compensation.Comp2Chart
/-- info: 'SkewRestorationClock.Compensation.firstRowReach_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.firstRowReach_of_chart

-- Compensation.Comp2Chart215
/-- info: 'SkewRestorationClock.Compensation.chart215_thinBranchBAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.chart215_thinBranchBAt

/-- info: 'SkewRestorationClock.Compensation.chart215_thinInclAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.chart215_thinInclAt

/-- info: 'SkewRestorationClock.Compensation.src215_zeroRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.src215_zeroRow

/-- info: 'SkewRestorationClock.Compensation.unit_window_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.unit_window_entries

-- Compensation.Comp2ComponentWindows
/-- info: 'SkewRestorationClock.Ribbon.coveredHeadAt_of_mate_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.coveredHeadAt_of_mate_words

-- Compensation.Comp2CostFinal
/-- info: 'SkewRestorationClock.Compensation.costStep_fourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.costStep_fourier

-- Compensation.Comp2CoveredGrid
/-- info: 'SkewRestorationClock.Compensation.gridded_through_of_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.gridded_through_of_covered

-- Compensation.Comp2CycInv
/-- info: 'SkewRestorationClock.Compensation.exists_inverting_aut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.exists_inverting_aut

-- Compensation.Comp2D2mBranch
/-- info: 'SkewRestorationClock.Compensation.d2m_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.d2m_branch

-- Compensation.Comp2DominoMinimumStatement
/-- info: 'SkewRestorationClock.Domino.exists_oriented_maxInRed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.exists_oriented_maxInRed

/-- info: 'SkewRestorationClock.Domino.levels_zero_of_redEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.levels_zero_of_redEmpty

/-- info: 'SkewRestorationClock.Domino.propDominoMinimum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.propDominoMinimum_iff

-- Compensation.Comp2EndDataAll
/-- info: 'SkewRestorationClock.Compensation.free_action_of_end_data_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.free_action_of_end_data_all

-- Compensation.Comp2EnterLowerSingle
/-- info: 'SkewRestorationClock.Compensation.enterDeviationLower_of_headDev_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.enterDeviationLower_of_headDev_zero

/-- info: 'SkewRestorationClock.Compensation.pairMate_enterDeviationLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pairMate_enterDeviationLower

-- Compensation.Comp2EnteringEdge
/-- info: 'SkewRestorationClock.Compensation.native_of_entrance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.native_of_entrance

-- Compensation.Comp2FixedTemplate
/-- info: 'SkewRestorationClock.Compensation.stripFixedTemplate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.stripFixedTemplate

-- Compensation.Comp2FreeFinal
/-- info: 'SkewRestorationClock.Compensation.free_action_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.free_action_final

-- Compensation.Comp2FreeSepEnds
/-- info: 'SkewRestorationClock.Compensation.border_small_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.border_small_ends

/-- info: 'SkewRestorationClock.Compensation.unitU_cells_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.unitU_cells_fwd

/-- info: 'SkewRestorationClock.Compensation.unitU_cells_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.unitU_cells_turn

-- Compensation.Comp2FreeSepHead
/-- info: 'SkewRestorationClock.Compensation.border_small_ends_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.border_small_ends_head

/-- info: 'SkewRestorationClock.Compensation.head_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.head_bounds

-- Compensation.Comp2FreeSepHnb
/-- info: 'SkewRestorationClock.Compensation.hnb_of_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.hnb_of_ends

-- Compensation.Comp2FreeSepN20
/-- info: 'SkewRestorationClock.Compensation.n20_border_ends_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n20_border_ends_head

-- Compensation.Comp2FreeSepT2
/-- info: 'SkewRestorationClock.Compensation.t2_border_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.t2_border_ends

-- Compensation.Comp2GaugeRegular
/-- info: 'SkewRestorationClock.Compensation.gauge_coeff_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.gauge_coeff_polynomial

-- Compensation.Comp2GaugeSupport
/-- info: 'SkewRestorationClock.Compensation.evaluated_gauge_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.evaluated_gauge_zero

/-- info: 'SkewRestorationClock.Compensation.incl_cols_of_coframe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.incl_cols_of_coframe

-- Compensation.Comp2GaugeSupportN20
/-- info: 'SkewRestorationClock.Compensation.pair_incl_cols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pair_incl_cols

-- Compensation.Comp2HeadDevDiff
/-- info: 'SkewRestorationClock.Compensation.headDev_zero_of_window_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headDev_zero_of_window_diff

-- Compensation.Comp2HeadDevFree
/-- info: 'SkewRestorationClock.Grid.freeHeadIsNative_of_dev_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.freeHeadIsNative_of_dev_action

/-- info: 'SkewRestorationClock.Grid.headDev_zero_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.headDev_zero_of_rows

-- Compensation.Comp2HeadDevSingle
/-- info: 'SkewRestorationClock.Compensation.headDev_zero_of_single_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headDev_zero_of_single_cell

-- Compensation.Comp2HeadDevSingleN20
/-- info: 'SkewRestorationClock.Compensation.pairMate_deviations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pairMate_deviations

-- Compensation.Comp2HeadToCell
/-- info: 'SkewRestorationClock.Cell.terminalInInitial_of_firstHeadBetween' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.terminalInInitial_of_firstHeadBetween

-- Compensation.Comp2HeadTwoSided
/-- info: 'SkewRestorationClock.Compensation.projHead_eq_twoSided_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.projHead_eq_twoSided_mul

-- Compensation.Comp2HeadsFlagsWitness
/-- info: 'SkewRestorationClock.Operators.heads_eq_of_pv_eq_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.heads_eq_of_pv_eq_instance

-- Compensation.Comp2InclDiff
/-- info: 'SkewRestorationClock.Compensation.enterDeviationLower_of_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.enterDeviationLower_of_incl

/-- info: 'SkewRestorationClock.Compensation.headDev_zero_of_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headDev_zero_of_incl

/-- info: 'SkewRestorationClock.Compensation.padded_diff_of_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.padded_diff_of_incl

-- Compensation.Comp2InitialSums
/-- info: 'SkewRestorationClock.Compensation.head_sums_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.head_sums_common

-- Compensation.Comp2JointDelta
/-- info: 'SkewRestorationClock.Joint.JointBlue.delta_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.JointBlue.delta_low

/-- info: 'SkewRestorationClock.Joint.JointBlue.griddedLift_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.JointBlue.griddedLift_all

/-- info: 'SkewRestorationClock.Joint.jointBlueGriddedHard_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.jointBlueGriddedHard_proved

/-- info: 'SkewRestorationClock.Joint.jointBlueGriddedHigh_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.jointBlueGriddedHigh_proved

-- Compensation.Comp2JointDeltaMid
/-- info: 'SkewRestorationClock.Joint.JointMid0.delta_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.JointMid0.delta_low

/-- info: 'SkewRestorationClock.Joint.JointMid0.griddedLift_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.JointMid0.griddedLift_all

/-- info: 'SkewRestorationClock.Joint.jointMid0GriddedHard_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.jointMid0GriddedHard_proved

/-- info: 'SkewRestorationClock.Joint.jointMid0PairHard_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.jointMid0PairHard_proved

/-- info: 'SkewRestorationClock.Joint.lemJointTransfer_of_pitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.lemJointTransfer_of_pitch

-- Compensation.Comp2JointDeltaNonzero
/-- info: 'SkewRestorationClock.Joint.kappaBlueA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.kappaBlueA

/-- info: 'SkewRestorationClock.Joint.kappa_griddedLift_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.kappa_griddedLift_nonzero

-- Compensation.Comp2JointDeltaNonzeroMid
/-- info: 'SkewRestorationClock.Joint.kappaMid0A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.kappaMid0A

/-- info: 'SkewRestorationClock.Joint.kappa_griddedLift_nonzero_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.kappa_griddedLift_nonzero_mid

-- Compensation.Comp2JointDeltaWitness
/-- info: 'SkewRestorationClock.Joint.kappa_delta_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.kappa_delta_low

-- Compensation.Comp2JointFinal
/-- info: 'SkewRestorationClock.corTwoSlotCriterion_of_pitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.corTwoSlotCriterion_of_pitch

/-- info: 'SkewRestorationClock.lemFixedCost_of_thmPitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.lemFixedCost_of_thmPitch

/-- info: 'SkewRestorationClock.propDominoMinimum_of_pitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.propDominoMinimum_of_pitch

/-- info: 'SkewRestorationClock.thmFiberNew_of_pitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.thmFiberNew_of_pitch

-- Compensation.Comp2JointGridded
/-- info: 'SkewRestorationClock.Joint.jointBluePairHard_of_gridded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.jointBluePairHard_of_gridded

/-- info: 'SkewRestorationClock.Joint.lemJointTransfer_of_gridded_hard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.lemJointTransfer_of_gridded_hard

-- Compensation.Comp2JointHard
/-- info: 'SkewRestorationClock.Joint.jointBluePair_of_hard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.jointBluePair_of_hard

/-- info: 'SkewRestorationClock.Joint.jointMid0Pair_of_hard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.jointMid0Pair_of_hard

/-- info: 'SkewRestorationClock.Joint.lemJointTransfer_of_hard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.lemJointTransfer_of_hard

-- Compensation.Comp2JointHigh
/-- info: 'SkewRestorationClock.Joint.jointBlueGriddedHard_of_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.jointBlueGriddedHard_of_high

/-- info: 'SkewRestorationClock.Joint.lemJointTransfer_of_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.lemJointTransfer_of_high

-- Compensation.Comp2JointLow
/-- info: 'SkewRestorationClock.Joint.JointBlue.classRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.JointBlue.classRel

/-- info: 'SkewRestorationClock.Joint.JointBlue.griddedLift_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.JointBlue.griddedLift_step

-- Compensation.Comp2JointPairs
/-- info: 'SkewRestorationClock.Joint.lemJointTransfer_of_kappa_via_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.lemJointTransfer_of_kappa_via_pairs

/-- info: 'SkewRestorationClock.Joint.lemJointTransfer_of_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.lemJointTransfer_of_pairs

-- Compensation.Comp2KappaLow
/-- info: 'SkewRestorationClock.Joint.kappa_zero_of_alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.kappa_zero_of_alpha

-- Compensation.Comp2L2Card
/-- info: 'SkewRestorationClock.Windows.l2_varies_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.l2_varies_eq_two

-- Compensation.Comp2LemPrivatePeriod
/-- info: 'SkewRestorationClock.Compensation.lemPrivatePeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.lemPrivatePeriod

/-- info: 'SkewRestorationClock.Compensation.stripLeast_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.stripLeast_all

-- Compensation.Comp2MarkCCuts
/-- info: 'SkewRestorationClock.Compensation.markC_heights_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.markC_heights_middle

/-- info: 'SkewRestorationClock.Compensation.markC_mate_corners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.markC_mate_corners

/-- info: 'SkewRestorationClock.Compensation.markC_mate_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.markC_mate_cuts

/-- info: 'SkewRestorationClock.Compensation.outer215_not_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.outer215_not_ribbon

-- Compensation.Comp2N17Final
/-- info: 'SkewRestorationClock.Cell.n17_incl_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17_incl_final

-- Compensation.Comp2N17Witness
/-- info: 'SkewRestorationClock.Cell.n17_incl_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17_incl_witness

-- Compensation.Comp2NativeAlg
/-- info: 'SkewRestorationClock.Compensation.caps_invariants_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.caps_invariants_differ

/-- info: 'SkewRestorationClock.Compensation.deriv_interp_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.deriv_interp_ne

/-- info: 'SkewRestorationClock.Compensation.not_both_native_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.not_both_native_spanning

/-- info: 'SkewRestorationClock.Compensation.not_both_native_spanning_boards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.not_both_native_spanning_boards

/-- info: 'SkewRestorationClock.Compensation.trace_interp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.trace_interp_eq

-- Compensation.Comp2NativePairBranchA
/-- info: 'SkewRestorationClock.Domino.headDev_of_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.headDev_of_corner

/-- info: 'SkewRestorationClock.Domino.headDev_of_source_corners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.headDev_of_source_corners

/-- info: 'SkewRestorationClock.Domino.headDev_of_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.headDev_of_thin

/-- info: 'SkewRestorationClock.Domino.rowFive_headDev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.rowFive_headDev

/-- info: 'SkewRestorationClock.Domino.rowInnerFour_headDev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.rowInnerFour_headDev

-- Compensation.Comp2NativePairSupport
/-- info: 'SkewRestorationClock.Compensation.betweenCaps_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.betweenCaps_iff

/-- info: 'SkewRestorationClock.Compensation.betweenCaps_of_supports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.betweenCaps_of_supports

/-- info: 'SkewRestorationClock.Compensation.containsTerminal_iff_insideInitial_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.containsTerminal_iff_insideInitial_turn

/-- info: 'SkewRestorationClock.Compensation.head_native_of_supports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.head_native_of_supports

/-- info: 'SkewRestorationClock.Compensation.neutral_of_supports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.neutral_of_supports

/-- info: 'SkewRestorationClock.Compensation.padded_eq_of_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.padded_eq_of_flags

/-- info: 'SkewRestorationClock.Compensation.support_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.support_instance

-- Compensation.Comp2NativePairTensor
/-- info: 'SkewRestorationClock.Compensation.coframeTensor_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coframeTensor_one

/-- info: 'SkewRestorationClock.Compensation.residue_factors_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.residue_factors_one

/-- info: 'SkewRestorationClock.Compensation.residue_factors_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.residue_factors_two

-- Compensation.Comp2NonspanFlags
/-- info: 'SkewRestorationClock.Compensation.nonspanning_flags_residue_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.nonspanning_flags_residue_zero

-- Compensation.Comp2OccurrenceProduct
/-- info: 'SkewRestorationClock.Compensation.occurrence_products_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.occurrence_products_agree

-- Compensation.Comp2OffPoleHead
/-- info: 'SkewRestorationClock.Compensation.nonspanning_head_residue_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.nonspanning_head_residue_zero

-- Compensation.Comp2Outgoing
/-- info: 'SkewRestorationClock.Compensation.outgoing_modConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.outgoing_modConst

/-- info: 'SkewRestorationClock.Compensation.runData_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.runData_of_inputs

-- Compensation.Comp2PairAdmit
/-- info: 'SkewRestorationClock.Cell.pair_admitsLegalMark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.pair_admitsLegalMark

-- Compensation.Comp2PairHA
/-- info: 'SkewRestorationClock.Cell.pairMate_headDev_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.pairMate_headDev_two

-- Compensation.Comp2PairNativeChoices
/-- info: 'SkewRestorationClock.Compensation.exists_Z0_padded_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.exists_Z0_padded_inverse

/-- info: 'SkewRestorationClock.Compensation.pair_Z0_residue_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pair_Z0_residue_zero

/-- info: 'SkewRestorationClock.Compensation.pair_head_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pair_head_lists

/-- info: 'SkewRestorationClock.Compensation.pair_native_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pair_native_between

/-- info: 'SkewRestorationClock.Compensation.pair_window_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pair_window_flags

-- Compensation.Comp2PairNativeSum
/-- info: 'SkewRestorationClock.Compensation.pair_companion_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pair_companion_native

/-- info: 'SkewRestorationClock.Compensation.pair_native_residue_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pair_native_residue_sum

-- Compensation.Comp2PoleExpansion
/-- info: 'SkewRestorationClock.Operators.exists_corner_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.exists_corner_expansion

-- Compensation.Comp2PrivCriterion
/-- info: 'SkewRestorationClock.Compensation.exists_least_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.exists_least_fixed

/-- info: 'SkewRestorationClock.Compensation.least_fixed_no_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.least_fixed_no_proper

-- Compensation.Comp2PrivPeriods
/-- info: 'SkewRestorationClock.Compensation.plist_eq_zero_of_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.plist_eq_zero_of_period

-- Compensation.Comp2QrSolution
/-- info: 'SkewRestorationClock.Compensation.exists_Qr_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.exists_Qr_solution

-- Compensation.Comp2RealSelf
/-- info: 'SkewRestorationClock.Compensation.real_self_of_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.real_self_of_hyps

-- Compensation.Comp2RouteNoThin
/-- info: 'SkewRestorationClock.Ribbon.nonribbonAllHeads_of_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.nonribbonAllHeads_of_layout

/-- info: 'SkewRestorationClock.Ribbon.nonribbonSandwich_of_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.nonribbonSandwich_of_all

/-- info: 'SkewRestorationClock.Ribbon.thmPitch_of_layout_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.thmPitch_of_layout_final

/-- info: 'SkewRestorationClock.Ribbon.thmPitch_of_route_inputs_noThin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.thmPitch_of_route_inputs_noThin

-- Compensation.Comp2SingleCellHead
/-- info: 'SkewRestorationClock.Compensation.gauge_coeff_single_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.gauge_coeff_single_input

/-- info: 'SkewRestorationClock.Compensation.single_cell_head_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.single_cell_head_residue

-- Compensation.Comp2SingleCellN20
/-- info: 'SkewRestorationClock.Compensation.pair_single_cell_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pair_single_cell_residue

-- Compensation.Comp2SourceChildHead
/-- info: 'SkewRestorationClock.Compensation.pairSrc_child_window_residue_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pairSrc_child_window_residue_zero

-- Compensation.Comp2SpanningCorner
/-- info: 'SkewRestorationClock.Compensation.spanning_head_residue_of_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.spanning_head_residue_of_corner

-- Compensation.Comp2SpanningDistinct
/-- info: 'SkewRestorationClock.Compensation.spanning_head_residue_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.spanning_head_residue_regular

-- Compensation.Comp2SpanningDistinctN20
/-- info: 'SkewRestorationClock.Compensation.pair_spanning_head_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pair_spanning_head_regular

-- Compensation.Comp2SpanningHead
/-- info: 'SkewRestorationClock.Compensation.spanning_head_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.spanning_head_residue

-- Compensation.Comp2SpanningN20
/-- info: 'SkewRestorationClock.Compensation.pair_spanning_head_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pair_spanning_head_residue

-- Compensation.Comp2Stop
/-- info: 'SkewRestorationClock.Compensation.last_column_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.last_column_covered

/-- info: 'SkewRestorationClock.Compensation.runData_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.runData_covered

-- Compensation.Comp2StripPrivatePeriod
/-- info: 'SkewRestorationClock.Compensation.stripPrivatePeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.stripPrivatePeriod

/-- info: 'SkewRestorationClock.Compensation.stripPrivatePeriod_least_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.stripPrivatePeriod_least_both

/-- info: 'SkewRestorationClock.Compensation.stripPrivatePeriod_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.stripPrivatePeriod_witness

-- Compensation.Comp2TensorFourier
/-- info: 'SkewRestorationClock.Compensation.four_terms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.four_terms

/-- info: 'SkewRestorationClock.Compensation.real_invariance_lambda' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.real_invariance_lambda

-- Compensation.Comp2TensorOrder
/-- info: 'SkewRestorationClock.Compensation.sym_lead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.sym_lead

/-- info: 'SkewRestorationClock.Compensation.tensor_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.tensor_vanish

-- Compensation.Comp2ThinBoardData
/-- info: 'SkewRestorationClock.Compensation.exists_enterBoardData_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.exists_enterBoardData_thin

-- Compensation.Comp2ThinBranch
/-- info: 'SkewRestorationClock.Ribbon.nonribbonThinIncl_of_branchB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.nonribbonThinIncl_of_branchB

/-- info: 'SkewRestorationClock.Ribbon.thinInclAt_of_branchBAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.thinInclAt_of_branchBAt

/-- info: 'SkewRestorationClock.Ribbon.thinInclAt_of_corners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.thinInclAt_of_corners

-- Compensation.Comp2ThinCutsGiven
/-- info: 'SkewRestorationClock.Grid.thin_cuts_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.thin_cuts_of_profile

-- Compensation.Comp2ThinEquiv
/-- info: 'SkewRestorationClock.Ribbon.nonribbonThinLower_iff_thinIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.nonribbonThinLower_iff_thinIncl

/-- info: 'SkewRestorationClock.Ribbon.nonribbonThinLower_of_thinIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.nonribbonThinLower_of_thinIncl

-- Compensation.Comp2ThinWidthOne
/-- info: 'SkewRestorationClock.Compensation.srcZeroRow_of_corners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.srcZeroRow_of_corners

/-- info: 'SkewRestorationClock.Compensation.thinBranchBAt_of_unitAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.thinBranchBAt_of_unitAgree

-- Compensation.Comp2TwoInputWitness
/-- info: 'SkewRestorationClock.Compensation.strip_lam_zero_sol_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.strip_lam_zero_sol_instance

/-- info: 'SkewRestorationClock.Compensation.strip_lam_zero_sol_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.strip_lam_zero_sol_witness

-- Compensation.Comp2UniqueEndMarkC
/-- info: 'SkewRestorationClock.Compensation.markC_uniqueEndDiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.markC_uniqueEndDiag

-- Compensation.Comp2UniqueEndW1
/-- info: 'SkewRestorationClock.Compensation.uniqueEndDiag_both_w1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.uniqueEndDiag_both_w1

/-- info: 'SkewRestorationClock.Compensation.uniqueEndDiag_both_w1_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.uniqueEndDiag_both_w1_flags

/-- info: 'SkewRestorationClock.Compensation.uniqueEndDiag_w1_of_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.uniqueEndDiag_w1_of_profiles

/-- info: 'SkewRestorationClock.Compensation.uniqueEndDiag_zero_w1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.uniqueEndDiag_zero_w1

/-- info: 'SkewRestorationClock.Compensation.uniqueEndDiag_zero_w1_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.uniqueEndDiag_zero_w1_flags

-- Compensation.Comp2UnitBits
/-- info: 'SkewRestorationClock.Compensation.blk_unit_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.blk_unit_entry

/-- info: 'SkewRestorationClock.Compensation.hasPhases_width_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.hasPhases_width_one

/-- info: 'SkewRestorationClock.Compensation.thinBranchBAt_w1_of_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.thinBranchBAt_w1_of_bits

/-- info: 'SkewRestorationClock.Compensation.thinBranchBAt_w1_of_bits_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.thinBranchBAt_w1_of_bits_one

/-- info: 'SkewRestorationClock.Compensation.thin_bits_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.thin_bits_eq

/-- info: 'SkewRestorationClock.Compensation.unitAgree_iff_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.unitAgree_iff_bits

/-- info: 'SkewRestorationClock.Compensation.unitAgree_iff_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.unitAgree_iff_flags

/-- info: 'SkewRestorationClock.Compensation.unitAgree_iff_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.unitAgree_iff_words

-- Compensation.Comp2UnitMarkC
/-- info: 'SkewRestorationClock.Compensation.markC_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.markC_legal

/-- info: 'SkewRestorationClock.Compensation.markC_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.markC_span

/-- info: 'SkewRestorationClock.Compensation.markC_unit_disagree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.markC_unit_disagree

-- Compensation.Comp2UnitRow
/-- info: 'SkewRestorationClock.Compensation.incl_of_srcUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.incl_of_srcUnit

/-- info: 'SkewRestorationClock.Compensation.incl_turn_of_srcUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.incl_turn_of_srcUnit

/-- info: 'SkewRestorationClock.Compensation.thinBranchBAt_of_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.thinBranchBAt_of_unit

-- Compensation.Comp2WindowAdd
/-- info: 'SkewRestorationClock.Compensation.padded_add_seat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.padded_add_seat

-- Compensation.Comp2WindowAddHead
/-- info: 'SkewRestorationClock.Compensation.headDev_zero_of_added_seat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headDev_zero_of_added_seat

-- Compensation.Comp2ZeroRow
/-- info: 'SkewRestorationClock.Compensation.firstRowZero_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.firstRowZero_of_source

/-- info: 'SkewRestorationClock.Compensation.incl_of_source_zero_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.incl_of_source_zero_row

-- Compensation.Comp2ZeroRowChart
/-- info: 'SkewRestorationClock.Compensation.thinBranchBAt_of_zeroRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.thinBranchBAt_of_zeroRow

-- Compensation.LastColumn
/-- info: 'SkewRestorationClock.Compensation.lem_last_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.lem_last_column

-- Compensation.NativePair
/-- info: 'SkewRestorationClock.Compensation.doubly_nonspanning_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.doubly_nonspanning_split

-- Compensation.RunPropagate
/-- info: 'SkewRestorationClock.Compensation.run_propagate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.run_propagate

-- Domino.ActiveRow
/-- info: 'SkewRestorationClock.Domino.lemActiveRow_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemActiveRow_of

-- Domino.CeilSym
/-- info: 'SkewRestorationClock.Domino.ceiling_of_pitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ceiling_of_pitch

-- Domino.CellSandwichInstances
/-- info: 'SkewRestorationClock.Domino.b20Mate_cellSandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.b20Mate_cellSandwich

/-- info: 'SkewRestorationClock.Domino.b20Partner_cellSandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.b20Partner_cellSandwich

/-- info: 'SkewRestorationClock.Domino.cellSandwich_of_composite_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.cellSandwich_of_composite_profile

/-- info: 'SkewRestorationClock.Domino.n17Mate_cellSandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.n17Mate_cellSandwich

/-- info: 'SkewRestorationClock.Domino.n17Partner_cellSandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.n17Partner_cellSandwich

-- Domino.CellSandwichNoncell
/-- info: 'SkewRestorationClock.Domino.cellSandwich_of_noncell_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.cellSandwich_of_noncell_chart

/-- info: 'SkewRestorationClock.Domino.cellSandwich_of_noncell_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.cellSandwich_of_noncell_component

/-- info: 'SkewRestorationClock.Domino.l2_cellSandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.l2_cellSandwich

-- Domino.ChartLargeHeights
/-- info: 'SkewRestorationClock.Domino.chart_largeHeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.chart_largeHeights

/-- info: 'SkewRestorationClock.Domino.hsw_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.hsw_of_chart

/-- info: 'SkewRestorationClock.Domino.largeHeights_of_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.largeHeights_of_legal

/-- info: 'SkewRestorationClock.Domino.largeOnGrid_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.largeOnGrid_of_chart

/-- info: 'SkewRestorationClock.Domino.setting_of_component_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.setting_of_component_of_chart

/-- info: 'SkewRestorationClock.Domino.windows_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.windows_of_chart

-- Domino.ChartMateSetting
/-- info: 'SkewRestorationClock.Domino.chart_mate_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.chart_mate_setting

-- Domino.CollectiveMixed
/-- info: 'SkewRestorationClock.Domino.lemOrderTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemOrderTwo

-- Domino.CopyComponent
/-- info: 'SkewRestorationClock.Domino.ceiling_of_component_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ceiling_of_component_copy

/-- info: 'SkewRestorationClock.Domino.component_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.component_copy

/-- info: 'SkewRestorationClock.Domino.component_copy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.component_copy_bound

/-- info: 'SkewRestorationClock.Domino.row_ge_of_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.row_ge_of_copy

-- Domino.CopyCuts
/-- info: 'SkewRestorationClock.Domino.ceilCopy_of_pitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ceilCopy_of_pitch

-- Domino.CopyReach
/-- info: 'SkewRestorationClock.Domino.lemCopyReach_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemCopyReach_of

/-- info: 'SkewRestorationClock.Domino.lemReachPrivate_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemReachPrivate_of

-- Domino.CoveredMateComponent
/-- info: 'SkewRestorationClock.Domino.coveredHeadAtP_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.coveredHeadAtP_translate

/-- info: 'SkewRestorationClock.Domino.covered_of_mate_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.covered_of_mate_component

-- Domino.CutHeight
/-- info: 'SkewRestorationClock.Domino.heightB_of_isCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.heightB_of_isCut

/-- info: 'SkewRestorationClock.Domino.isCut_iff_heightB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.isCut_iff_heightB

-- Domino.DominoMinimum
/-- info: 'SkewRestorationClock.Domino.nonGenerating_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.nonGenerating_false

-- Domino.DominoMinimumChain
/-- info: 'SkewRestorationClock.Domino.lemFixedCost_of_pitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemFixedCost_of_pitch

/-- info: 'SkewRestorationClock.Domino.propDominoMinimum_of_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.propDominoMinimum_of_period

-- Domino.FiberBase
/-- info: 'SkewRestorationClock.Domino.innerSettled_of_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.innerSettled_of_minimum

/-- info: 'SkewRestorationClock.Domino.upperEmpty_of_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.upperEmpty_of_minimum

-- Domino.FiberFinal
/-- info: 'SkewRestorationClock.thmFiberNew_of_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.thmFiberNew_of_minimum

/-- info: 'SkewRestorationClock.thmFiberNew_of_period_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.thmFiberNew_of_period_inputs

-- Domino.FixedCost
/-- info: 'SkewRestorationClock.Domino.partner_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.partner_bound

/-- info: 'SkewRestorationClock.Domino.vanish_of_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.vanish_of_period

-- Domino.FreeHeadsFlags
/-- info: 'SkewRestorationClock.Domino.firstHeadBetween_of_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.firstHeadBetween_of_flags

-- Domino.FreeHeadsInstances
/-- info: 'SkewRestorationClock.Domino.b20Mate_freeHeads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.b20Mate_freeHeads

/-- info: 'SkewRestorationClock.Domino.b20Partner_freeHeads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.b20Partner_freeHeads

/-- info: 'SkewRestorationClock.Domino.n17Mate_freeHeads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.n17Mate_freeHeads

/-- info: 'SkewRestorationClock.Domino.n17Partner_freeHeads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.n17Partner_freeHeads

-- Domino.HeadCut
/-- info: 'SkewRestorationClock.Domino.lemHeadCut_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemHeadCut_of

-- Domino.HeadLayoutAssembly
/-- info: 'SkewRestorationClock.Domino.nonribbon_headLayoutP_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.nonribbon_headLayoutP_of_inputs

/-- info: 'SkewRestorationClock.Domino.thmPitch_of_route_inputs_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.thmPitch_of_route_inputs_layout

-- Domino.HeadLayoutInstances
/-- info: 'SkewRestorationClock.Domino.b20_layout_mateSrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.b20_layout_mateSrc

/-- info: 'SkewRestorationClock.Domino.b20_layout_partnerSrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.b20_layout_partnerSrc

/-- info: 'SkewRestorationClock.Domino.headLayoutAt_of_inputs_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.headLayoutAt_of_inputs_at

/-- info: 'SkewRestorationClock.Domino.l2Mate_freeHeads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.l2Mate_freeHeads

/-- info: 'SkewRestorationClock.Domino.l2_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.l2_layout

-- Domino.InitPlain
/-- info: 'SkewRestorationClock.Domino.initBlock_plain_of_uAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.initBlock_plain_of_uAgree

/-- info: 'SkewRestorationClock.Domino.wAgree_plain_of_uAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.wAgree_plain_of_uAgree

-- Domino.InitTurned
/-- info: 'SkewRestorationClock.Domino.initBlock_turned_of_uAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.initBlock_turned_of_uAgree

-- Domino.JointAssemble
/-- info: 'SkewRestorationClock.Domino.jointStep_of_cores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.jointStep_of_cores

-- Domino.JointBluePrivate
/-- info: 'SkewRestorationClock.Domino.JointBlue.period_private'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.JointBlue.period_private'

-- Domino.JointInterface
/-- info: 'SkewRestorationClock.Domino.blue_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.blue_equation

/-- info: 'SkewRestorationClock.Domino.lemJointTransfer_of_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemJointTransfer_of_step

-- Domino.JointMidData
/-- info: 'SkewRestorationClock.Domino.jointMidRead_of_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.jointMidRead_of_ctx

/-- info: 'SkewRestorationClock.Domino.lemJointTransfer_of_cores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemJointTransfer_of_cores

-- Domino.JointMotion
/-- info: 'SkewRestorationClock.Domino.ordered_motion_strips_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ordered_motion_strips_D

-- Domino.LeadBridge8
/-- info: 'SkewRestorationClock.Domino.leadingListsOfCtx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.leadingListsOfCtx

/-- info: 'SkewRestorationClock.Domino.signedRegular_of_pitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.signedRegular_of_pitch

-- Domino.LeadingOf
/-- info: 'SkewRestorationClock.Domino.leading_domino_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.leading_domino_of

-- Domino.LemWindowsNonribbon
/-- info: 'SkewRestorationClock.Domino.lem_windows_of_nonribbon_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_windows_of_nonribbon_chart

-- Domino.LevelSkewHorizon
/-- info: 'SkewRestorationClock.Domino.horizonTriple_of_pitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.horizonTriple_of_pitch

-- Domino.LiftHorizonS
/-- info: 'SkewRestorationClock.Domino.compSum_level_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.compSum_level_zero

-- Domino.LiftHorizonS4
/-- info: 'SkewRestorationClock.Domino.SubgroupContext.levelSkew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.SubgroupContext.levelSkew

/-- info: 'SkewRestorationClock.Domino.SubgroupContext.triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.SubgroupContext.triple

/-- info: 'SkewRestorationClock.Domino.liftHorizonS_of_pitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.liftHorizonS_of_pitch

-- Domino.MateLargeComponent
/-- info: 'SkewRestorationClock.Domino.chart_mate_posComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.chart_mate_posComp

/-- info: 'SkewRestorationClock.Domino.mate_posComp_of_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.mate_posComp_of_child

/-- info: 'SkewRestorationClock.Domino.thinParent_mate_posComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.thinParent_mate_posComp

-- Domino.MixedFinal
/-- info: 'SkewRestorationClock.Domino.mixedContrast_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.mixedContrast_false

-- Domino.MixedPitch
/-- info: 'SkewRestorationClock.Domino.lemOrderTwoMixed_of_pitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemOrderTwoMixed_of_pitch

-- Domino.NativeB20
/-- info: 'SkewRestorationClock.Domino.b20Mate_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.b20Mate_native

/-- info: 'SkewRestorationClock.Domino.b20Partner_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.b20Partner_native

-- Domino.NativeOfIncl
/-- info: 'SkewRestorationClock.Domino.nativeThinHead_iff_thinIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.nativeThinHead_iff_thinIncl

/-- info: 'SkewRestorationClock.Domino.windowRowsAgree_of_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.windowRowsAgree_of_incl

/-- info: 'SkewRestorationClock.Domino.windowRowsAgree_of_thinInclAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.windowRowsAgree_of_thinInclAt

-- Domino.OrderTwoPremises
/-- info: 'SkewRestorationClock.Domino.lemOrderTwo_of_propDominoMinimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemOrderTwo_of_propDominoMinimum

/-- info: 'SkewRestorationClock.Domino.liftContext_false_of_propDominoMinimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.liftContext_false_of_propDominoMinimum

-- Domino.OrderedAssembly
/-- info: 'SkewRestorationClock.Domino.leadRegular_of_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.leadRegular_of_classes

-- Domino.OrderedScalar4
/-- info: 'SkewRestorationClock.Domino.orderedStep_of_pitch''' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.orderedStep_of_pitch''

-- Domino.PaperFinal
/-- info: 'SkewRestorationClock.Domino.propRibbonOuter_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.propRibbonOuter_final

/-- info: 'SkewRestorationClock.Domino.ribbonSelInclSpanning_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonSelInclSpanning_final

-- Domino.PaperNeighbors
/-- info: 'SkewRestorationClock.Domino.actual_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.actual_split

/-- info: 'SkewRestorationClock.Domino.lemNeighborsActual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemNeighborsActual

/-- info: 'SkewRestorationClock.Domino.lemTransverseActual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemTransverseActual

/-- info: 'SkewRestorationClock.Domino.ribbonSplitIdsW_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonSplitIdsW_final

-- Domino.PeriodSumDominoCharts
/-- info: 'SkewRestorationClock.Domino.lem_period_sum_domino' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_period_sum_domino

-- Domino.PeriodSumSchur
/-- info: 'SkewRestorationClock.Domino.period_sum_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.period_sum_schur

-- Domino.PitchOnly
/-- info: 'SkewRestorationClock.Domino.ceiling_of_component_copy_pitch_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ceiling_of_component_copy_pitch_only

/-- info: 'SkewRestorationClock.Domino.ceiling_of_pitch_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ceiling_of_pitch_only

/-- info: 'SkewRestorationClock.Domino.lemOrderTwo_pitch_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemOrderTwo_pitch_only

-- Domino.PrimeDomino
/-- info: 'SkewRestorationClock.Domino.innerSettled_domino_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.innerSettled_domino_prime

-- Domino.PrivateAssemble
/-- info: 'SkewRestorationClock.Domino.strip_lam_zero_sol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.strip_lam_zero_sol

-- Domino.PrivateConsumers
/-- info: 'SkewRestorationClock.corTwoSlotCriterion_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.corTwoSlotCriterion_final

/-- info: 'SkewRestorationClock.propDominoMinimum_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.propDominoMinimum_final

/-- info: 'SkewRestorationClock.thmFiberNew_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.thmFiberNew_final

-- Domino.PrivateCost
/-- info: 'SkewRestorationClock.Domino.cost_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.cost_induction

-- Domino.PrivateCost2
/-- info: 'SkewRestorationClock.Domino.cost_induction_case2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.cost_induction_case2

-- Domino.PrivateFinal
/-- info: 'SkewRestorationClock.Domino.privatePeriod_least_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.privatePeriod_least_all

/-- info: 'SkewRestorationClock.Domino.privatePeriod_tfae_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.privatePeriod_tfae_all

-- Domino.PrivateStep
/-- info: 'SkewRestorationClock.Domino.lemPrivateStep_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemPrivateStep_of

-- Domino.PrivateTemplate
/-- info: 'SkewRestorationClock.Domino.offGrid_of_stripTmpl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.offGrid_of_stripTmpl

-- Domino.RegisterIff
/-- info: 'SkewRestorationClock.Domino.lem_register_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_register_iff

-- Domino.RibbonInterior
/-- info: 'SkewRestorationClock.Domino.chart_mate_posComp_of_not_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.chart_mate_posComp_of_not_ribbon

/-- info: 'SkewRestorationClock.Domino.chart_mate_setting_of_not_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.chart_mate_setting_of_not_ribbon

/-- info: 'SkewRestorationClock.Domino.interior_nonempty_of_not_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.interior_nonempty_of_not_ribbon

-- Domino.STest
/-- info: 'SkewRestorationClock.Domino.sTest_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.sTest_equation

/-- info: 'SkewRestorationClock.Domino.sTest_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.sTest_midpoint

-- Domino.SelInclAssembly
/-- info: 'SkewRestorationClock.Domino.spanning_lower_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.spanning_lower_delta

-- Domino.SelInclCases
/-- info: 'SkewRestorationClock.Domino.head_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.head_cases

-- Domino.SelInclPos
/-- info: 'SkewRestorationClock.Domino.ribbonSelIncl_of_splitIds_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonSelIncl_of_splitIds_pos

/-- info: 'SkewRestorationClock.Domino.ribbonSelIncl_of_swap_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonSelIncl_of_swap_pos

/-- info: 'SkewRestorationClock.Domino.ribbonSelIncl_of_zeroCorner_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonSelIncl_of_zeroCorner_pos

-- Domino.SelInclSums
/-- info: 'SkewRestorationClock.Domino.ribbonSelIncl_of_sums_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonSelIncl_of_sums_final

-- Domino.SelInclWidthZero
/-- info: 'SkewRestorationClock.Domino.ribbonSelInclWidthZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonSelInclWidthZero

-- Domino.SmallerFromChain
/-- info: 'SkewRestorationClock.Domino.lemSmaller_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemSmaller_of_chain

-- Domino.SmallerGrid
/-- info: 'SkewRestorationClock.Domino.lemSmallerG_of_varies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemSmallerG_of_varies

-- Domino.SmallerInstance
/-- info: 'SkewRestorationClock.Domino.constM_indOp_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.constM_indOp_lower

/-- info: 'SkewRestorationClock.Domino.lemSmallerG_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemSmallerG_hypotheses

/-- info: 'SkewRestorationClock.Domino.rowPeriodic_two_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.rowPeriodic_two_of_odd

-- Domino.SmallerWitness
/-- info: 'SkewRestorationClock.Domino.dominoContext_pitch_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.dominoContext_pitch_four

-- Domino.SourceCornerLocal
/-- info: 'SkewRestorationClock.Domino.ribbonSelIncl_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonSelIncl_final

/-- info: 'SkewRestorationClock.Domino.ribbonSourceCornerTwoValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonSourceCornerTwoValues

/-- info: 'SkewRestorationClock.Domino.ribbon_bits_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbon_bits_eq

/-- info: 'SkewRestorationClock.Domino.source_corner_eq_of_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.source_corner_eq_of_bits

-- Domino.SpanHeadCuts
/-- info: 'SkewRestorationClock.Domino.lem_span_head_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_span_head_cuts

/-- info: 'SkewRestorationClock.Domino.oneCorner_span_head_four_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.oneCorner_span_head_four_cuts

/-- info: 'SkewRestorationClock.Domino.oneCorner_span_head_one_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.oneCorner_span_head_one_cuts

-- Domino.SpanHeadEither
/-- info: 'SkewRestorationClock.Domino.lem_span_head_either' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_span_head_either

/-- info: 'SkewRestorationClock.Domino.thinParent_span_head_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.thinParent_span_head_minus

-- Domino.SpanHeadOneCorner
/-- info: 'SkewRestorationClock.Domino.oneCorner_head_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.oneCorner_head_four

/-- info: 'SkewRestorationClock.Domino.oneCorner_head_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.oneCorner_head_one

/-- info: 'SkewRestorationClock.Domino.oneCorner_span_head_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.oneCorner_span_head_four

/-- info: 'SkewRestorationClock.Domino.oneCorner_span_head_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.oneCorner_span_head_one

-- Domino.SpanningIncl
/-- info: 'SkewRestorationClock.Domino.ribbonSelInclSpanning_of_zeroCorner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonSelInclSpanning_of_zeroCorner

-- Domino.SplitIncl
/-- info: 'SkewRestorationClock.Operators.incl_both_of_lower_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.incl_both_of_lower_rows

-- Domino.SplitRestReduced
/-- info: 'SkewRestorationClock.Domino.split_facts_of_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.split_facts_of_pair

-- Domino.SplitRestSrc
/-- info: 'SkewRestorationClock.Domino.ribbonCornerTwoValues_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonCornerTwoValues_of_source

-- Domino.SplitRestTwoVal
/-- info: 'SkewRestorationClock.Domino.ribbonCornerExclusion_of_twoValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonCornerExclusion_of_twoValues

-- Domino.SwapChart
/-- info: 'SkewRestorationClock.Domino.hswap_plain_of_uAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.hswap_plain_of_uAgree

-- Domino.SwapChartTurned
/-- info: 'SkewRestorationClock.Domino.hswap_turned_of_uAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.hswap_turned_of_uAgree

-- Domino.SwapFinal
/-- info: 'SkewRestorationClock.Domino.ribbonSelInclSpanning_of_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonSelInclSpanning_of_orientation

/-- info: 'SkewRestorationClock.Domino.ribbonSelIncl_of_orientation_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonSelIncl_of_orientation_final

-- Domino.SwapOrientation
/-- info: 'SkewRestorationClock.Domino.ribbonSwap_of_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonSwap_of_orientation

-- Domino.ThinBranchA
/-- info: 'SkewRestorationClock.Domino.chart_hsrcIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.chart_hsrcIncl

/-- info: 'SkewRestorationClock.Domino.enterLower_of_corners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.enterLower_of_corners

/-- info: 'SkewRestorationClock.Domino.headLower_of_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.headLower_of_corner

/-- info: 'SkewRestorationClock.Domino.thinLower_of_source_corners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.thinLower_of_source_corners

/-- info: 'SkewRestorationClock.Domino.thinParent_thinLower_of_source_corners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.thinParent_thinLower_of_source_corners

-- Domino.ThinChart215
/-- info: 'SkewRestorationClock.Domino.pf215_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.pf215_native

/-- info: 'SkewRestorationClock.Domino.pf215r_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.pf215r_native

-- Domino.ThinLowerAssembly
/-- info: 'SkewRestorationClock.Domino.nonribbonThinLower_of_branchB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.nonribbonThinLower_of_branchB

/-- info: 'SkewRestorationClock.Domino.thinLowerAt_of_branchB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.thinLowerAt_of_branchB

-- Domino.TwoSlotFiber
/-- info: 'SkewRestorationClock.classification_to_twoSlotCondition_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.classification_to_twoSlotCondition_of_chart

/-- info: 'SkewRestorationClock.commonPresentations_of_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.commonPresentations_of_fiber

/-- info: 'SkewRestorationClock.corTwoSlotCriterion_of_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.corTwoSlotCriterion_of_fiber

/-- info: 'SkewRestorationClock.corTwoSlotCriterion_of_period_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.corTwoSlotCriterion_of_period_inputs

-- Domino.VaryGFinal
/-- info: 'SkewRestorationClock.Domino.lemSmallerG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lemSmallerG

/-- info: 'SkewRestorationClock.Domino.regularVaries_of_offgrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.regularVaries_of_offgrid

/-- info: 'SkewRestorationClock.Domino.rowPeriodicVaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.rowPeriodicVaries

-- Domino.ZeroCornerAssembly
/-- info: 'SkewRestorationClock.Domino.ribbonSplitIds_of_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonSplitIds_of_swap

-- Domino.ZeroCornerChart
/-- info: 'SkewRestorationClock.Domino.ribbonZeroCornerIncl_of_splitIds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.ribbonZeroCornerIncl_of_splitIds

-- Domino.ZeroCornerSplit
/-- info: 'SkewRestorationClock.Domino.incl_zero_corner_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.incl_zero_corner_of_split

-- Domino.ZeroCornerSumsD
/-- info: 'SkewRestorationClock.Domino.htr_of_sums_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.htr_of_sums_d

-- Domino.ZeroCornerTransverse
/-- info: 'SkewRestorationClock.Domino.htr_of_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.htr_of_swap

-- Grid.ActionR0Chart
/-- info: 'SkewRestorationClock.Grid.actionR0_of_agreesOnR0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_agreesOnR0

/-- info: 'SkewRestorationClock.Grid.actionR0_of_strip_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_strip_agreement

-- Grid.CalibrationBounds
/-- info: 'SkewRestorationClock.Grid.bal_of_isCut_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.bal_of_isCut_profile

/-- info: 'SkewRestorationClock.Grid.lem_calibration_final'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_final'

/-- info: 'SkewRestorationClock.Grid.lem_calibration_final''' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_final''

-- Grid.CalibrationComposites
/-- info: 'SkewRestorationClock.Grid.lem_calibration_of_composites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_of_composites

-- Grid.CalibrationFinal
/-- info: 'SkewRestorationClock.Grid.lem_calibration_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_final

-- Grid.CalibrationFull
/-- info: 'SkewRestorationClock.Grid.lem_calibration_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_chart_source

-- Grid.CalibrationMarks
/-- info: 'SkewRestorationClock.Grid.lem_calibration_of_chart_source_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_of_chart_source_marks

/-- info: 'SkewRestorationClock.Grid.lem_calibration_of_composites_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_of_composites_marks

-- Grid.CalibrationNoFree
/-- info: 'SkewRestorationClock.Grid.lem_calibration_extension_chart_source_nofree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_extension_chart_source_nofree

/-- info: 'SkewRestorationClock.Grid.lem_calibration_extension_chart_source_noncell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_extension_chart_source_noncell

-- Grid.CapIdentChart
/-- info: 'SkewRestorationClock.Grid.capIdentification_of_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.capIdentification_of_mark

/-- info: 'SkewRestorationClock.Grid.capIdentification_of_mark_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.capIdentification_of_mark_bdd

/-- info: 'SkewRestorationClock.Grid.headLists_ends_of_windowsAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.headLists_ends_of_windowsAgree

-- Grid.CellAdmissionP4
/-- info: 'SkewRestorationClock.Grid.p4_cells_admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.p4_cells_admit

-- Grid.CellAdmissionPairs
/-- info: 'SkewRestorationClock.Grid.cells_admit_of_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.cells_admit_of_composite

/-- info: 'SkewRestorationClock.Grid.m6_cells_admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.m6_cells_admit

/-- info: 'SkewRestorationClock.Grid.n6_cells_admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n6_cells_admit

/-- info: 'SkewRestorationClock.Grid.p3_cells_admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.p3_cells_admit

/-- info: 'SkewRestorationClock.Grid.q4_cells_admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.q4_cells_admit

-- Grid.CellOnlyAdmissionOfCases
/-- info: 'SkewRestorationClock.Grid.cellOnlyAdmission_of_routes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.cellOnlyAdmission_of_routes

/-- info: 'SkewRestorationClock.Grid.nonribbonPrivate_of_routes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.nonribbonPrivate_of_routes

-- Grid.CellRoutesP4
/-- info: 'SkewRestorationClock.Grid.p4Cell_admits_of_routes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.p4Cell_admits_of_routes

/-- info: 'SkewRestorationClock.Grid.p4Cell_routes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.p4Cell_routes

-- Grid.CellSandwichChart
/-- info: 'SkewRestorationClock.Grid.cellSandwichInputInd_of_propAdmission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.cellSandwichInputInd_of_propAdmission

/-- info: 'SkewRestorationClock.Grid.cellSandwich_of_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.cellSandwich_of_mark

/-- info: 'SkewRestorationClock.Grid.nonribbon_headLayoutP_of_inputs_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.nonribbon_headLayoutP_of_inputs_ind

-- Grid.ChartCompare
/-- info: 'SkewRestorationClock.Grid.free_transfer_of_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.free_transfer_of_refl

/-- info: 'SkewRestorationClock.Grid.largeComp_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.largeComp_reflect

-- Grid.ChartLayout
/-- info: 'SkewRestorationClock.Grid.hcutH_of_largeComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hcutH_of_largeComp

/-- info: 'SkewRestorationClock.Grid.hmax_of_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hmax_of_clause

/-- info: 'SkewRestorationClock.Grid.lem_calibration_of_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_of_chart_source

-- Grid.ChartMark
/-- info: 'SkewRestorationClock.Grid.exists_mark_of_noncell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_mark_of_noncell

/-- info: 'SkewRestorationClock.Grid.lem_calibration_chart_source_noncell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_chart_source_noncell

/-- info: 'SkewRestorationClock.Grid.lem_extension_chart_source_noncell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_extension_chart_source_noncell

-- Grid.ChartSourceWitness20
/-- info: 'SkewRestorationClock.Grid.n20_extension_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_extension_chart_source

-- Grid.ChartSourceWitnessCuts
/-- info: 'SkewRestorationClock.Grid.n20_freeHeadCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_freeHeadCuts

/-- info: 'SkewRestorationClock.Grid.t2_head_four_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.t2_head_four_cuts

-- Grid.ChartSourceWitnessNoFree
/-- info: 'SkewRestorationClock.Grid.n20_calibration_nofree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_calibration_nofree

/-- info: 'SkewRestorationClock.Grid.t2_calibration_nofree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.t2_calibration_nofree

-- Grid.ChartSourceWitnessT2
/-- info: 'SkewRestorationClock.Grid.t2_extension_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.t2_extension_chart_source

-- Grid.ChiTop
/-- info: 'SkewRestorationClock.Strip.deriv_chi_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.deriv_chi_top

-- Grid.CoarseDet
/-- info: 'SkewRestorationClock.Strip.exists_paddedInverse_of_aeval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.exists_paddedInverse_of_aeval

-- Grid.CoarseIndependence
/-- info: 'SkewRestorationClock.Strip.coarse_aeval_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.coarse_aeval_injective

-- Grid.CoarseInstances
/-- info: 'SkewRestorationClock.Grid.pair_coarse_aeval_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.pair_coarse_aeval_injective

-- Grid.CoarseTriangular
/-- info: 'SkewRestorationClock.Strip.coarse_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.coarse_deriv

-- Grid.CoframeBelow
/-- info: 'SkewRestorationClock.Grid.coframeOf_of_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.coframeOf_of_below

-- Grid.CoframeFinal
/-- info: 'SkewRestorationClock.Grid.coframeOf_of_long_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.coframeOf_of_long_row

-- Grid.CoveredColsLow
/-- info: 'SkewRestorationClock.Probes.colsOK_covered_of_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.colsOK_covered_of_trial

-- Grid.CoveredFromTrial
/-- info: 'SkewRestorationClock.Probes.coveredBlock_of_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.coveredBlock_of_trial

/-- info: 'SkewRestorationClock.Probes.coveredBlock_turned_of_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.coveredBlock_turned_of_trial

-- Grid.CoveredHeadRepair
/-- info: 'SkewRestorationClock.Ribbon.coveredHeadAt'_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.coveredHeadAt'_self

/-- info: 'SkewRestorationClock.Ribbon.nonribbonHeadLayout_of_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.nonribbonHeadLayout_of_P

-- Grid.DriverChild
/-- info: 'SkewRestorationClock.Grid.dchi_zero_of_lem_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.dchi_zero_of_lem_strip

/-- info: 'SkewRestorationClock.Grid.dlog_terminal_of_chart_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.dlog_terminal_of_chart_strip

/-- info: 'SkewRestorationClock.Grid.dlog_terminal_of_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.dlog_terminal_of_lift

/-- info: 'SkewRestorationClock.Grid.driver_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.driver_exists

-- Grid.DriverFixes
/-- info: 'SkewRestorationClock.Grid.dlog_terminal_of_driver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.dlog_terminal_of_driver

/-- info: 'SkewRestorationClock.Grid.dlow_of_driver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.dlow_of_driver

/-- info: 'SkewRestorationClock.Grid.driver_fixes_monic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.driver_fixes_monic

-- Grid.EndCutsLt
/-- info: 'SkewRestorationClock.Grid.chart_source_end_cuts_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.chart_source_end_cuts_of_lt

-- Grid.EnterDeviationReduced
/-- info: 'SkewRestorationClock.Ribbon.enterDeviationLower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.enterDeviationLower_iff

-- Grid.ExtendsFromStrip
/-- info: 'SkewRestorationClock.Grid.extendsThrough_of_composites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.extendsThrough_of_composites

/-- info: 'SkewRestorationClock.Grid.extendsThrough_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.extendsThrough_of_strip

-- Grid.Extension
/-- info: 'SkewRestorationClock.Grid.lem_extension_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_extension_core

-- Grid.ExtensionFull
/-- info: 'SkewRestorationClock.Grid.lem_extension_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_extension_chart_source

/-- info: 'SkewRestorationClock.Grid.lem_extension_free_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_extension_free_chart_source

-- Grid.FiberInputs
/-- info: 'SkewRestorationClock.Ribbon.nonribbonInputsOfFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.nonribbonInputsOfFiber

/-- info: 'SkewRestorationClock.Ribbon.routeInputsAt_of_thmFiberContained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.routeInputsAt_of_thmFiberContained

/-- info: 'SkewRestorationClock.Ribbon.selIncl_of_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.selIncl_of_fiber

-- Grid.FirstHeadComposite
/-- info: 'SkewRestorationClock.Ribbon.firstHeadBetween_of_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.firstHeadBetween_of_composite

/-- info: 'SkewRestorationClock.Ribbon.headLayoutPAt_of_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.headLayoutPAt_of_fiber

-- Grid.FreeActionChart
/-- info: 'SkewRestorationClock.Grid.actionR0_of_free_action_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_free_action_strip

-- Grid.FreeActionDriver
/-- info: 'SkewRestorationClock.Grid.dchi_wholeCell_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.dchi_wholeCell_zero

/-- info: 'SkewRestorationClock.Grid.dcoarse_of_dchi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.dcoarse_of_dchi

/-- info: 'SkewRestorationClock.Grid.eqTwoFrames_of_agreements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.eqTwoFrames_of_agreements

/-- info: 'SkewRestorationClock.Grid.n20_line_structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_line_structural

-- Grid.FreeActionLine
/-- info: 'SkewRestorationClock.Grid.freeHeadIsNative_of_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.freeHeadIsNative_of_neutral

/-- info: 'SkewRestorationClock.Grid.headLists_native_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.headLists_native_of_line

-- Grid.FreeActionPieces
/-- info: 'SkewRestorationClock.Grid.dlog_terminal_of_monic_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.dlog_terminal_of_monic_zero

/-- info: 'SkewRestorationClock.Grid.eqTwoFrames_of_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.eqTwoFrames_of_incl

/-- info: 'SkewRestorationClock.Grid.scalar_ne_zero_of_flags_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.scalar_ne_zero_of_flags_ne

-- Grid.FreeCutsCalibrated
/-- info: 'SkewRestorationClock.Grid.freeHeadCuts_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.freeHeadCuts_chart_source

-- Grid.FreeCutsSmall
/-- info: 'SkewRestorationClock.Grid.lem_calibration_chart_source_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_chart_source_of_cuts

/-- info: 'SkewRestorationClock.Grid.noSmallCrossing_of_freeHeadCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.noSmallCrossing_of_freeHeadCuts

-- Grid.FreeFirstCutsChart
/-- info: 'SkewRestorationClock.Grid.freeFirst_cuts_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.freeFirst_cuts_chart_source

-- Grid.FreeHeadLineChart
/-- info: 'SkewRestorationClock.Grid.freeHeadLineInputs_of_action_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.freeHeadLineInputs_of_action_rows

-- Grid.FreeHeadNativeFlags
/-- info: 'SkewRestorationClock.Grid.firstHeadBetween_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.firstHeadBetween_of_native

/-- info: 'SkewRestorationClock.Grid.freeHeadsBetweenInputInd_of_isNative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.freeHeadsBetweenInputInd_of_isNative

/-- info: 'SkewRestorationClock.Grid.headFlags_native_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.headFlags_native_of_line

/-- info: 'SkewRestorationClock.Grid.nonribbon_headLayoutP_of_isNative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.nonribbon_headLayoutP_of_isNative

-- Grid.FreeHeadNativeHeld
/-- info: 'SkewRestorationClock.Grid.n20_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_native

/-- info: 'SkewRestorationClock.Grid.p4Flip_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.p4Flip_native

-- Grid.FreeHeadNeutralAssembly
/-- info: 'SkewRestorationClock.Grid.freeHeadIsNative_of_line_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.freeHeadIsNative_of_line_inputs

/-- info: 'SkewRestorationClock.Grid.headNeutral_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.headNeutral_of_inputs

-- Grid.FreeHeadsBetweenChart
/-- info: 'SkewRestorationClock.Grid.firstHeadBetween_free_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.firstHeadBetween_free_chart_source

/-- info: 'SkewRestorationClock.Grid.nonribbon_headLayoutP_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.nonribbon_headLayoutP_of_native

-- Grid.FreeHeadsBetweenN20
/-- info: 'SkewRestorationClock.Grid.n20_firstHeadBetween' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_firstHeadBetween

-- Grid.FreeHeadsBetweenP4
/-- info: 'SkewRestorationClock.Grid.p4Flip_firstHeadBetween' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.p4Flip_firstHeadBetween

-- Grid.FreeHeadsHeld
/-- info: 'SkewRestorationClock.Grid.p3_free_heads_unreached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.p3_free_heads_unreached

-- Grid.FreeStartCut
/-- info: 'SkewRestorationClock.Grid.freeHeadCuts_of_posComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.freeHeadCuts_of_posComp

/-- info: 'SkewRestorationClock.Grid.lem_calibration_of_chart_source'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_of_chart_source'

-- Grid.HeadDevRows
/-- info: 'SkewRestorationClock.Grid.hrows_of_headDev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hrows_of_headDev

-- Grid.HeadFlags
/-- info: 'SkewRestorationClock.Grid.headLists_last_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.headLists_last_flags

/-- info: 'SkewRestorationClock.Grid.headLists_zero_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.headLists_zero_flags

/-- info: 'SkewRestorationClock.Grid.nativeLineData_of_chart_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.nativeLineData_of_chart_cuts

-- Grid.JtInjective
/-- info: 'SkewRestorationClock.Grid.jt_injective_of_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.jt_injective_of_dom

-- Grid.L2Instance
/-- info: 'SkewRestorationClock.Grid.l2_calibration_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.l2_calibration_instance

-- Grid.L2Layout
/-- info: 'SkewRestorationClock.Grid.l2_hfree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.l2_hfree

-- Grid.L2Trial
/-- info: 'SkewRestorationClock.Grid.l2_calibration_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.l2_calibration_trial

-- Grid.LargeMultiset
/-- info: 'SkewRestorationClock.Grid.large_multiset_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.large_multiset_eq

-- Grid.LargePrimeOccurrences
/-- info: 'SkewRestorationClock.Grid.largeOnGrid_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.largeOnGrid_rotate

-- Grid.LayoutCuts
/-- info: 'SkewRestorationClock.Grid.hcutH_of_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hcutH_of_composite

/-- info: 'SkewRestorationClock.Grid.hfree_of_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hfree_of_composite

-- Grid.LayoutTPrivateIff
/-- info: 'SkewRestorationClock.Ribbon.nonribbonLayoutT'_iff_private' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.nonribbonLayoutT'_iff_private

-- Grid.LayoutTSource
/-- info: 'SkewRestorationClock.Ribbon.thmPitch_final'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.thmPitch_final'

-- Grid.LineOfAction
/-- info: 'SkewRestorationClock.Grid.action_of_head_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.action_of_head_sums

/-- info: 'SkewRestorationClock.Grid.action_rows_of_smul_E0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.action_rows_of_smul_E0

/-- info: 'SkewRestorationClock.Grid.eq_smul_E0_of_action_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.eq_smul_E0_of_action_rows

/-- info: 'SkewRestorationClock.Grid.nativeLineData_of_chart_cuts_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.nativeLineData_of_chart_cuts_rows

-- Grid.MinorProduct
/-- info: 'SkewRestorationClock.Grid.bd_toep_eq_prod_comps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.bd_toep_eq_prod_comps

-- Grid.N20Instance
/-- info: 'SkewRestorationClock.Grid.n20_calibration_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_calibration_trial

/-- info: 'SkewRestorationClock.Grid.n20_ratioP_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_ratioP_ne_one

-- Grid.N20LineChartCuts
/-- info: 'SkewRestorationClock.Grid.n20_nativeLineData_chart_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_nativeLineData_chart_cuts

-- Grid.N20LineData
/-- info: 'SkewRestorationClock.Grid.n20_head_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_head_neutral

/-- info: 'SkewRestorationClock.Grid.n20_nativeLineData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_nativeLineData

-- Grid.N20LineGeneral
/-- info: 'SkewRestorationClock.Grid.n20_nativeLineData_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_nativeLineData_general

-- Grid.N20NativeAlgebra
/-- info: 'SkewRestorationClock.Grid.native_diff_n20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.native_diff_n20

-- Grid.N20RatioM
/-- info: 'SkewRestorationClock.Grid.n20_calibration_trial_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_calibration_trial_both

/-- info: 'SkewRestorationClock.Grid.n20_ratioM_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_ratioM_ne_one

-- Grid.NativeBoards
/-- info: 'SkewRestorationClock.Grid.exists_native_padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_native_padded

/-- info: 'SkewRestorationClock.Grid.slotHead_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.slotHead_feasible

-- Grid.NativeDiff
/-- info: 'SkewRestorationClock.Grid.n20_native_padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_native_padded

/-- info: 'SkewRestorationClock.Grid.native_diff_E0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.native_diff_E0

/-- info: 'SkewRestorationClock.Grid.native_projection_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.native_projection_diff

-- Grid.NativeLineChart
/-- info: 'SkewRestorationClock.Grid.nativeLineData_of_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.nativeLineData_of_chart_source

/-- info: 'SkewRestorationClock.Grid.nesting_of_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.nesting_of_between

-- Grid.NativeLineMark
/-- info: 'SkewRestorationClock.Grid.nativeLineData_of_mark_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.nativeLineData_of_mark_windows

-- Grid.NativeSlotsAudit
/-- info: 'SkewRestorationClock.Ribbon.nonribbonNative_iff_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.nonribbonNative_iff_step

-- Grid.NativeThinHead
/-- info: 'SkewRestorationClock.Ribbon.nonribbonThinLower_iff_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.nonribbonThinLower_iff_reduced

/-- info: 'SkewRestorationClock.Ribbon.nonribbonThinLower_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.nonribbonThinLower_of_native

-- Grid.NativeThinIncl
/-- info: 'SkewRestorationClock.Ribbon.nonribbonThinIncl_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.nonribbonThinIncl_of_native

-- Grid.NonribbonPrivateChart
/-- info: 'SkewRestorationClock.Grid.nonribbonPrivate_of_calibration_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.nonribbonPrivate_of_calibration_inputs

-- Grid.NonribbonPrivateInduction
/-- info: 'SkewRestorationClock.Grid.admitsLegalMark_of_width_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.admitsLegalMark_of_width_zero

/-- info: 'SkewRestorationClock.Grid.nonribbonPrivate_of_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.nonribbonPrivate_of_induction

/-- info: 'SkewRestorationClock.Grid.privateCalibrationInputs_of_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.privateCalibrationInputs_of_induction

-- Grid.NonribbonThinUnitFalse
/-- info: 'SkewRestorationClock.Domino.not_nonribbonThinUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.not_nonribbonThinUnit

-- Grid.NormalGen
/-- info: 'SkewRestorationClock.Grid.lem_calibration_of_border_inputs_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_of_border_inputs_gen

-- Grid.NormalProfiles
/-- info: 'SkewRestorationClock.Grid.lem_calibration_of_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_of_profiles

-- Grid.OccCharts
/-- info: 'SkewRestorationClock.Grid.hocc_of_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hocc_of_charts

-- Grid.P4LineData
/-- info: 'SkewRestorationClock.Grid.native_diff_p4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.native_diff_p4

/-- info: 'SkewRestorationClock.Grid.p4_head_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.p4_head_neutral

/-- info: 'SkewRestorationClock.Grid.p4_nativeLineData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.p4_nativeLineData

-- Grid.PaddedCount
/-- info: 'SkewRestorationClock.Grid.initialCap_counts_of_padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.initialCap_counts_of_padded

/-- info: 'SkewRestorationClock.Grid.padded_card_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.padded_card_prefix

-- Grid.PairedFromSchur
/-- info: 'SkewRestorationClock.Grid.hHF_of_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hHF_of_schur

/-- info: 'SkewRestorationClock.Grid.strict_product_of_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.strict_product_of_schur

-- Grid.PrivateBands
/-- info: 'SkewRestorationClock.Grid.privateRowsColumnsZero_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.privateRowsColumnsZero_of_strip

-- Grid.PrivateReturnChartP4
/-- info: 'SkewRestorationClock.Grid.p4_privateReturnFinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.p4_privateReturnFinal

-- Grid.PrivateReturnChartSource
/-- info: 'SkewRestorationClock.Grid.chartSource_private_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.chartSource_private_data

/-- info: 'SkewRestorationClock.Grid.privateReturnFinalW_chart_source_wp1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.privateReturnFinalW_chart_source_wp1

/-- info: 'SkewRestorationClock.Grid.privateReturnFinal_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.privateReturnFinal_chart_source

-- Grid.PrivateReturnPaired
/-- info: 'SkewRestorationClock.Grid.readingLayoutsP_of_calibration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.readingLayoutsP_of_calibration

-- Grid.PrivateReturnPairs
/-- info: 'SkewRestorationClock.Grid.m6_privateReturnAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.m6_privateReturnAt

/-- info: 'SkewRestorationClock.Grid.n6_privateReturnAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n6_privateReturnAt

/-- info: 'SkewRestorationClock.Grid.p3_privateReturnAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.p3_privateReturnAt

/-- info: 'SkewRestorationClock.Grid.privateReturnFinal_of_composite_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.privateReturnFinal_of_composite_pair

/-- info: 'SkewRestorationClock.Grid.q4_privateReturnAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.q4_privateReturnAt

-- Grid.PrivateReturnWitnessWp1
/-- info: 'SkewRestorationClock.Grid.n20_privateReturnFinalW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_privateReturnFinalW

/-- info: 'SkewRestorationClock.Grid.t2_privateReturnFinalW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.t2_privateReturnFinalW

-- Grid.PrivateWindowsEnds
/-- info: 'SkewRestorationClock.Probes.privateWindows_of_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.privateWindows_of_upper

-- Grid.ProfilePresentation
/-- info: 'SkewRestorationClock.Grid.exists_profile_succ_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_profile_succ_of_chart

-- Grid.RatioConst
/-- info: 'SkewRestorationClock.Grid.ratio_m_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.ratio_m_const

/-- info: 'SkewRestorationClock.Grid.ratio_p_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.ratio_p_const

-- Grid.RibbonNonspanningFalse
/-- info: 'SkewRestorationClock.Domino.not_ribbonNonspanningInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.not_ribbonNonspanningInputs

-- Grid.RibbonOneFalse
/-- info: 'SkewRestorationClock.Domino.not_ribbonOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.not_ribbonOne

-- Grid.RouteFinal
/-- info: 'SkewRestorationClock.Ribbon.thmPitch_of_route_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.thmPitch_of_route_inputs

-- Grid.RouteFinalInputs
/-- info: 'SkewRestorationClock.Ribbon.thmPitch_of_four_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.thmPitch_of_four_inputs

/-- info: 'SkewRestorationClock.Ribbon.thmPitch_of_isNative_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.thmPitch_of_isNative_inputs

/-- info: 'SkewRestorationClock.Ribbon.thmPitch_of_three_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.thmPitch_of_three_inputs

/-- info: 'SkewRestorationClock.Ribbon.thmPitch_of_two_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.thmPitch_of_two_inputs

-- Grid.SigmaPort
/-- info: 'SkewRestorationClock.Grid.sigma_port_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.sigma_port_ne_zero

-- Grid.SourceChildChart
/-- info: 'SkewRestorationClock.Grid.pitchConclusion_of_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.pitchConclusion_of_child

-- Grid.StartCutChart
/-- info: 'SkewRestorationClock.Grid.start_cut_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.start_cut_of_chart

-- Grid.StrictComposites
/-- info: 'SkewRestorationClock.Grid.strict_product_of_composites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.strict_product_of_composites

-- Grid.StrictInstance
/-- info: 'SkewRestorationClock.Grid.strict_product_degenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.strict_product_degenerate

/-- info: 'SkewRestorationClock.Grid.strict_product_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.strict_product_pair

-- Grid.StripBridge
/-- info: 'SkewRestorationClock.Grid.lem_extension_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_extension_of_strip

-- Grid.StripCut
/-- info: 'SkewRestorationClock.Grid.lem_extension_of_whole_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_extension_of_whole_child

-- Grid.StripEndsGeneral
/-- info: 'SkewRestorationClock.Grid.childTurned_of_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.childTurned_of_composite

/-- info: 'SkewRestorationClock.Grid.stripEndsBelow_of_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.stripEndsBelow_of_composite

-- Grid.StripRows
/-- info: 'SkewRestorationClock.Grid.stripBounds_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.stripBounds_of_strip

-- Grid.StripSupport
/-- info: 'SkewRestorationClock.Grid.diagSignal_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.diagSignal_ne_zero

-- Grid.SupportNonzero
/-- info: 'SkewRestorationClock.Grid.coeff_ne_zero_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.coeff_ne_zero_of_mem

-- Grid.T2Instance
/-- info: 'SkewRestorationClock.Grid.t2_calibration_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.t2_calibration_trial

/-- info: 'SkewRestorationClock.Grid.t2_ratioP_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.t2_ratioP_ne_one

-- Grid.T2Pair
/-- info: 'SkewRestorationClock.Windows.t2_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.t2_setting

-- Grid.TerminalCap
/-- info: 'SkewRestorationClock.Grid.nativeLineData_of_inclusions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.nativeLineData_of_inclusions

/-- info: 'SkewRestorationClock.Grid.projOpOf_antiT_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.projOpOf_antiT_adj

/-- info: 'SkewRestorationClock.Grid.terminalCap_of_include' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.terminalCap_of_include

-- Grid.ThinChartExists
/-- info: 'SkewRestorationClock.Grid.exists_nonribbon_thin_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_nonribbon_thin_chart

-- Grid.ThinCuts
/-- info: 'SkewRestorationClock.Grid.thin_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.thin_cuts

/-- info: 'SkewRestorationClock.Grid.thin_cuts_rowFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.thin_cuts_rowFive

-- Grid.ThinHeights
/-- info: 'SkewRestorationClock.Grid.thin_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.thin_heights

-- Grid.ThinInclChart
/-- info: 'SkewRestorationClock.Ribbon.thinParent_thinIncl_all_mates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.thinParent_thinIncl_all_mates

-- Grid.ThinInclInstances
/-- info: 'SkewRestorationClock.Grid.b20Mate_thinInclAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.b20Mate_thinInclAt

/-- info: 'SkewRestorationClock.Grid.b20_thinIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.b20_thinIncl

-- Grid.ThmPitchW0
/-- info: 'SkewRestorationClock.Ribbon.thmPitchW0_of_private' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.thmPitchW0_of_private

-- Grid.TrialBoardTurned
/-- info: 'SkewRestorationClock.Probes.trialBoardTurned_of_mate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.trialBoardTurned_of_mate

-- Grid.TrialLowLayout
/-- info: 'SkewRestorationClock.Grid.lem_strip_trial_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_strip_trial_low

-- Grid.TrialMixed
/-- info: 'SkewRestorationClock.Probes.lemPrivateReturn_final_of_trial_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.lemPrivateReturn_final_of_trial_mixed

-- Grid.TrialMixedK
/-- info: 'SkewRestorationClock.Probes.lemPrivateReturn_final_of_trial_mixedK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.lemPrivateReturn_final_of_trial_mixedK

-- Grid.TriangularIndependent
/-- info: 'SkewRestorationClock.Grid.algebraicIndepOn_of_triangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.algebraicIndepOn_of_triangular

-- Grid.UpperChartSource
/-- info: 'SkewRestorationClock.Grid.source_chain_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.source_chain_facts

/-- info: 'SkewRestorationClock.Grid.upper_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.upper_chart_source

-- Grid.UpperCompositePair
/-- info: 'SkewRestorationClock.Grid.hIH_of_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hIH_of_composite

/-- info: 'SkewRestorationClock.Grid.upper_of_composite_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.upper_of_composite_pair

-- Grid.UpperPairs
/-- info: 'SkewRestorationClock.Grid.m6_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.m6_upper

/-- info: 'SkewRestorationClock.Grid.n6_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n6_upper

/-- info: 'SkewRestorationClock.Grid.p3_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.p3_upper

/-- info: 'SkewRestorationClock.Grid.q4_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.q4_upper

-- Grid.UpperWitnessP4
/-- info: 'SkewRestorationClock.Grid.p4_hIH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.p4_hIH

/-- info: 'SkewRestorationClock.Grid.p4_upper_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.p4_upper_chart_source

-- Grid.WinCutsCalibrated
/-- info: 'SkewRestorationClock.Grid.winCut_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.winCut_chart_source

-- Joint.KappaCounterexample
/-- info: 'SkewRestorationClock.Joint.not_jointBlueKappa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.not_jointBlueKappa

/-- info: 'SkewRestorationClock.Joint.not_jointMid0Kappa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.not_jointMid0Kappa

-- Joint.XMidGridded
/-- info: 'SkewRestorationClock.Joint.JointMid0.pairShift_of_gridded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.JointMid0.pairShift_of_gridded

/-- info: 'SkewRestorationClock.Joint.JointMid0.same_pulse_of_gridded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.JointMid0.same_pulse_of_gridded

/-- info: 'SkewRestorationClock.Joint.jointMid0PairHard_of_gridded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.jointMid0PairHard_of_gridded

/-- info: 'SkewRestorationClock.Joint.lemJointTransfer_of_gridded_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Joint.lemJointTransfer_of_gridded_both

-- Operators.ChartFamilies
/-- info: 'SkewRestorationClock.Operators.chart_cut_families' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.chart_cut_families

/-- info: 'SkewRestorationClock.Operators.chart_loss_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.chart_loss_data

/-- info: 'SkewRestorationClock.Operators.chart_source_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.chart_source_incl

/-- info: 'SkewRestorationClock.Operators.chart_source_stat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.chart_source_stat

-- Operators.ChartLoss
/-- info: 'SkewRestorationClock.Operators.unique_end_loss_chart_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.unique_end_loss_chart_span

/-- info: 'SkewRestorationClock.Operators.unique_end_loss_chart_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.unique_end_loss_chart_unit

/-- info: 'SkewRestorationClock.Operators.unique_end_loss_chart_unit_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.unique_end_loss_chart_unit_span

-- Operators.ConjBoards
/-- info: 'SkewRestorationClock.Operators.exists_conj_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.exists_conj_succ

/-- info: 'SkewRestorationClock.Operators.full_window_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.full_window_data

/-- info: 'SkewRestorationClock.Operators.mem_insert_selC_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.mem_insert_selC_conj

/-- info: 'SkewRestorationClock.Operators.mem_insert_selI_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.mem_insert_selI_conj

/-- info: 'SkewRestorationClock.Operators.natSet_image_properCol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.natSet_image_properCol

/-- info: 'SkewRestorationClock.Operators.natSet_image_properRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.natSet_image_properRow

/-- info: 'SkewRestorationClock.Operators.natSet_sel_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.natSet_sel_cast

/-- info: 'SkewRestorationClock.Operators.padded_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.padded_unique

-- Operators.ConjFromCorner
/-- info: 'SkewRestorationClock.Operators.conj_of_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.conj_of_corner

/-- info: 'SkewRestorationClock.Operators.corner_zero_of_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.corner_zero_of_cut

-- Operators.ConjIncl
/-- info: 'SkewRestorationClock.Operators.incl_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.incl_conj

/-- info: 'SkewRestorationClock.Operators.incl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.incl_iff

/-- info: 'SkewRestorationClock.Operators.mem_natSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.mem_natSet

/-- info: 'SkewRestorationClock.Operators.mem_natSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.mem_natSet_iff

/-- info: 'SkewRestorationClock.Operators.mem_natSet_map_rev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.mem_natSet_map_rev

/-- info: 'SkewRestorationClock.Operators.mem_winSel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.mem_winSel_iff

/-- info: 'SkewRestorationClock.Operators.natSet_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.natSet_subset

-- Operators.ConjSets
/-- info: 'SkewRestorationClock.Operators.card_cols_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.card_cols_filter

/-- info: 'SkewRestorationClock.Operators.card_compl_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.card_compl_add

/-- info: 'SkewRestorationClock.Operators.card_natC_conj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.card_natC_conj_le

/-- info: 'SkewRestorationClock.Operators.card_natR_conj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.card_natR_conj_le

/-- info: 'SkewRestorationClock.Operators.card_rows_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.card_rows_filter

/-- info: 'SkewRestorationClock.Operators.heightB_conj_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.heightB_conj_iff

/-- info: 'SkewRestorationClock.Operators.isConjOf_conjProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.isConjOf_conjProfile

/-- info: 'SkewRestorationClock.Operators.mem_natC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.mem_natC

/-- info: 'SkewRestorationClock.Operators.mem_natC_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.mem_natC_conj

/-- info: 'SkewRestorationClock.Operators.mem_natR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.mem_natR

/-- info: 'SkewRestorationClock.Operators.mem_natR_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.mem_natR_conj

/-- info: 'SkewRestorationClock.Operators.natC_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.natC_lt

/-- info: 'SkewRestorationClock.Operators.natR_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.natR_lt

-- Operators.ConjWindow
/-- info: 'SkewRestorationClock.Operators.chi_antiT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.chi_antiT

/-- info: 'SkewRestorationClock.Operators.conj_rel_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.conj_rel_turn

/-- info: 'SkewRestorationClock.Operators.map_rev_rev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.map_rev_rev

/-- info: 'SkewRestorationClock.Operators.rows_of_conj_cols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.rows_of_conj_cols

/-- info: 'SkewRestorationClock.Operators.win_conj_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.win_conj_C

/-- info: 'SkewRestorationClock.Operators.win_conj_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.win_conj_I

-- Operators.EnterHyps
/-- info: 'SkewRestorationClock.Operators.proj_blk_row_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.proj_blk_row_eq

-- Operators.EnterObserved
/-- info: 'SkewRestorationClock.Operators.lem_enter_mate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lem_enter_mate

-- Operators.HeadBlocks
/-- info: 'SkewRestorationClock.Operators.isPaddedInverse_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.isPaddedInverse_blk

/-- info: 'SkewRestorationClock.Operators.lem_include' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lem_include

-- Operators.HeadMotion
/-- info: 'SkewRestorationClock.Operators.blk_self_motion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.blk_self_motion

-- Operators.HeadsBothChart
/-- info: 'SkewRestorationClock.Operators.neighbors_both_blocks_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.neighbors_both_blocks_chart

/-- info: 'SkewRestorationClock.Operators.neighbors_both_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.neighbors_both_chart

-- Operators.HeadsBothChartWrap
/-- info: 'SkewRestorationClock.Operators.Incl_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.Incl_congr

/-- info: 'SkewRestorationClock.Operators.chart_heads_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.chart_heads_one

/-- info: 'SkewRestorationClock.Operators.conjN_pos_of_source_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.conjN_pos_of_source_corner

/-- info: 'SkewRestorationClock.Operators.neighbors_both_blocks_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.neighbors_both_blocks_of_chart

/-- info: 'SkewRestorationClock.Operators.neighbors_both_blocks_of_chart_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.neighbors_both_blocks_of_chart_width

-- Operators.HeadsBothCorner
/-- info: 'SkewRestorationClock.Operators.exists_pole_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.exists_pole_of_window

/-- info: 'SkewRestorationClock.Operators.not_regular_single_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.not_regular_single_neg

/-- info: 'SkewRestorationClock.Operators.proj_eq_of_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.proj_eq_of_corner

-- Operators.HeadsBothDelta
/-- info: 'SkewRestorationClock.Operators.neighbors_both_blocks_of_chart_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.neighbors_both_blocks_of_chart_delta

/-- info: 'SkewRestorationClock.Operators.neighbors_both_blocks_of_chart_delta_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.neighbors_both_blocks_of_chart_delta_width

/-- info: 'SkewRestorationClock.Operators.one_read_spans_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.one_read_spans_source

-- Operators.HeadsBothMinus
/-- info: 'SkewRestorationClock.Operators.cuts4_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.cuts4_swap

/-- info: 'SkewRestorationClock.Operators.proj_eq_of_corner_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.proj_eq_of_corner_minus

-- Operators.HeadsBothPole
/-- info: 'SkewRestorationClock.Operators.blk_init_corner_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.blk_init_corner_zero

/-- info: 'SkewRestorationClock.Operators.blk_projOp_local_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.blk_projOp_local_unit

/-- info: 'SkewRestorationClock.Operators.neighbors_both_of_blocks_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.neighbors_both_of_blocks_eq

/-- info: 'SkewRestorationClock.Operators.proj_blk_col_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.proj_blk_col_regular

/-- info: 'SkewRestorationClock.Operators.proj_blk_regM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.proj_blk_regM

/-- info: 'SkewRestorationClock.Operators.proj_eq_of_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.proj_eq_of_pole

-- Operators.HeadsBothReads
/-- info: 'SkewRestorationClock.Operators.hboth_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hboth_minus

/-- info: 'SkewRestorationClock.Operators.hboth_of_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hboth_of_reads

/-- info: 'SkewRestorationClock.Operators.hboth_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hboth_plain

-- Operators.HeadsBothWeak
/-- info: 'SkewRestorationClock.Operators.hnb_of_neighbors_delta_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hnb_of_neighbors_delta_w

-- Operators.HeadsCornerStat
/-- info: 'SkewRestorationClock.Operators.corner_projOp_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.corner_projOp_blk

/-- info: 'SkewRestorationClock.Operators.mate_corner_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.mate_corner_pair

/-- info: 'SkewRestorationClock.Operators.mul_mulMat_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.mul_mulMat_corner

/-- info: 'SkewRestorationClock.Operators.source_pair_stat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.source_pair_stat

-- Operators.HeadsEdgePair
/-- info: 'SkewRestorationClock.Operators.edgeBlockU_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.edgeBlockU_add

/-- info: 'SkewRestorationClock.Operators.edgeBlockU_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.edgeBlockU_congr

/-- info: 'SkewRestorationClock.Operators.edgeBlockU_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.edgeBlockU_smul

/-- info: 'SkewRestorationClock.Operators.edge_block_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.edge_block_at

/-- info: 'SkewRestorationClock.Operators.edge_pair_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.edge_pair_common

/-- info: 'SkewRestorationClock.Operators.edge_pair_common_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.edge_pair_common_var

-- Operators.HeadsFlags
/-- info: 'SkewRestorationClock.Operators.heads_eq_of_pv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.heads_eq_of_pv_eq

-- Operators.HeadsHalfTurn
/-- info: 'SkewRestorationClock.Operators.cast_eq_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.cast_eq_symm

/-- info: 'SkewRestorationClock.Operators.hF_halfturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hF_halfturn

/-- info: 'SkewRestorationClock.Operators.hF_halfturn_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hF_halfturn_alg

/-- info: 'SkewRestorationClock.Operators.halfturn_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.halfturn_minus

/-- info: 'SkewRestorationClock.Operators.halfturn_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.halfturn_plus

/-- info: 'SkewRestorationClock.Operators.properPaddedInverse_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.properPaddedInverse_rotate

-- Operators.HeadsInclSumStat
/-- info: 'SkewRestorationClock.Operators.incl_all_of_sumstat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.incl_all_of_sumstat

/-- info: 'SkewRestorationClock.Operators.pair_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.pair_ne_zero_iff

/-- info: 'SkewRestorationClock.Operators.sourceSumStat_of_firstRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.sourceSumStat_of_firstRow

-- Operators.HeadsInitBlock
/-- info: 'SkewRestorationClock.Operators.E0_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.E0_congr

/-- info: 'SkewRestorationClock.Operators.blk_projOp_zero_eq_of_posSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.blk_projOp_zero_eq_of_posSet

/-- info: 'SkewRestorationClock.Operators.blk_projOp_zero_eq_of_winSel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.blk_projOp_zero_eq_of_winSel

/-- info: 'SkewRestorationClock.Operators.gram_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.gram_congr

/-- info: 'SkewRestorationClock.Operators.winSel_zero_eq_of_posSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.winSel_zero_eq_of_posSet

-- Operators.HeadsLowerEntry
/-- info: 'SkewRestorationClock.Operators.lem_lower_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lem_lower_entry

-- Operators.HeadsMotionActual
/-- info: 'SkewRestorationClock.Operators.edgeCuts_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.edgeCuts_head

/-- info: 'SkewRestorationClock.Operators.head_low_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.head_low_derivative

/-- info: 'SkewRestorationClock.Operators.ref_derivatives_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ref_derivatives_blk

-- Operators.HeadsNeighborsAssemble
/-- info: 'SkewRestorationClock.Operators.neighbors_case_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.neighbors_case_b

-- Operators.HeadsNeighborsBoth
/-- info: 'SkewRestorationClock.Operators.neighbors_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.neighbors_both

-- Operators.HeadsOneRead
/-- info: 'SkewRestorationClock.Operators.one_read_spans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.one_read_spans

/-- info: 'SkewRestorationClock.Operators.one_read_spans_of_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.one_read_spans_of_pair

-- Operators.HeadsPairActual
/-- info: 'SkewRestorationClock.Operators.hpair_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hpair_actual

/-- info: 'SkewRestorationClock.Operators.paired_sum_first_row_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.paired_sum_first_row_blk

-- Operators.HeadsPairAlgebra
/-- info: 'SkewRestorationClock.Operators.ETE_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ETE_zero

/-- info: 'SkewRestorationClock.Operators.EU_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.EU_zero

/-- info: 'SkewRestorationClock.Operators.VE_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.VE_zero

/-- info: 'SkewRestorationClock.Operators.edgeBlock_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.edgeBlock_shift

/-- info: 'SkewRestorationClock.Operators.hPair_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hPair_of_source

/-- info: 'SkewRestorationClock.Operators.lam_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lam_pair

/-- info: 'SkewRestorationClock.Operators.refEdge_eq_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.refEdge_eq_source

/-- info: 'SkewRestorationClock.Operators.transverse_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.transverse_of_source

-- Operators.HeadsPairAlgebra3
/-- info: 'SkewRestorationClock.Operators.hPair_of_source3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hPair_of_source3

/-- info: 'SkewRestorationClock.Operators.refEdge_eq_source3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.refEdge_eq_source3

/-- info: 'SkewRestorationClock.Operators.transverse_of_source3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.transverse_of_source3

-- Operators.HeadsPairChart
/-- info: 'SkewRestorationClock.Operators.corner_blk_antiT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.corner_blk_antiT

/-- info: 'SkewRestorationClock.Operators.hpair_chartfree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hpair_chartfree

-- Operators.HeadsPairFirstRow
/-- info: 'SkewRestorationClock.Operators.pair_first_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.pair_first_row

-- Operators.HeadsPerIndex
/-- info: 'SkewRestorationClock.Operators.perIndex_of_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.perIndex_of_swap

/-- info: 'SkewRestorationClock.Operators.transverse_of_shifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.transverse_of_shifts

-- Operators.HeadsPoleEdge
/-- info: 'SkewRestorationClock.Operators.RegM.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.RegM.add

/-- info: 'SkewRestorationClock.Operators.RegM.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.RegM.mul

/-- info: 'SkewRestorationClock.Operators.RegM.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.RegM.smul

/-- info: 'SkewRestorationClock.Operators.RegM.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.RegM.sub

/-- info: 'SkewRestorationClock.Operators.coeff_act_X_pow_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.coeff_act_X_pow_last

/-- info: 'SkewRestorationClock.Operators.edgeBlock_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.edgeBlock_pole

/-- info: 'SkewRestorationClock.Operators.mulMat_act_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.mulMat_act_pole

/-- info: 'SkewRestorationClock.Operators.pole_value_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.pole_value_eq

/-- info: 'SkewRestorationClock.Operators.regM_edgeBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.regM_edgeBlock

/-- info: 'SkewRestorationClock.Operators.regM_mulMat_X_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.regM_mulMat_X_pow

/-- info: 'SkewRestorationClock.Operators.regM_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.regM_one

/-- info: 'SkewRestorationClock.Operators.regM_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.regM_zero

-- Operators.HeadsPoleFlags
/-- info: 'SkewRestorationClock.Operators.evM_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.evM_mul

/-- info: 'SkewRestorationClock.Operators.evM_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.evM_one

/-- info: 'SkewRestorationClock.Operators.ev_sum_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ev_sum_mul

/-- info: 'SkewRestorationClock.Operators.gauge_regM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.gauge_regM

/-- info: 'SkewRestorationClock.Operators.lblock_eq_of_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lblock_eq_of_ev

/-- info: 'SkewRestorationClock.Operators.paddedInverse_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.paddedInverse_ev

/-- info: 'SkewRestorationClock.Operators.projOpOf_regM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.projOpOf_regM

/-- info: 'SkewRestorationClock.Operators.regM_mulMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.regM_mulMat

/-- info: 'SkewRestorationClock.Operators.regular_coeff_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.regular_coeff_mul

/-- info: 'SkewRestorationClock.Operators.regular_jt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.regular_jt

/-- info: 'SkewRestorationClock.Operators.sel_eq_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.sel_eq_of_eq

-- Operators.HeadsRefDerivs
/-- info: 'SkewRestorationClock.Operators.ref_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ref_derivatives

/-- info: 'SkewRestorationClock.Operators.vecMulVec_e0_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.vecMulVec_e0_mulVec

-- Operators.HeadsSelf
/-- info: 'SkewRestorationClock.Operators.self_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.self_identity

-- Operators.HeadsSelfActual
/-- info: 'SkewRestorationClock.Operators.selfId_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.selfId_actual

-- Operators.HeadsSelfAll
/-- info: 'SkewRestorationClock.Operators.selfAll_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.selfAll_actual

-- Operators.HeadsSelfConst
/-- info: 'SkewRestorationClock.Operators.mate_corner_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.mate_corner_nonzero

/-- info: 'SkewRestorationClock.Operators.selfAll_of_X_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.selfAll_of_X_zero

/-- info: 'SkewRestorationClock.Operators.selfAll_of_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.selfAll_of_const

/-- info: 'SkewRestorationClock.Operators.selfExpr_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.selfExpr_add

/-- info: 'SkewRestorationClock.Operators.selfExpr_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.selfExpr_smul

-- Operators.HeadsSelfUnit
/-- info: 'SkewRestorationClock.Operators.B_sq_of_A_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.B_sq_of_A_sq

/-- info: 'SkewRestorationClock.Operators.selfExpr_one_of_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.selfExpr_one_of_idem

-- Operators.HeadsSelfUnitActual
/-- info: 'SkewRestorationClock.Operators.refCol_of_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.refCol_of_col

/-- info: 'SkewRestorationClock.Operators.refSq_of_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.refSq_of_idem

/-- info: 'SkewRestorationClock.Operators.rhoP_of_adj_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.rhoP_of_adj_e

/-- info: 'SkewRestorationClock.Operators.selfExpr_one_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.selfExpr_one_actual

-- Operators.HeadsSelfUnitBoards
/-- info: 'SkewRestorationClock.Operators.blk_init_mulVec_e0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.blk_init_mulVec_e0

/-- info: 'SkewRestorationClock.Operators.blk_mulVec_e0_of_firstRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.blk_mulVec_e0_of_firstRow

/-- info: 'SkewRestorationClock.Operators.selfExpr_one_boards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.selfExpr_one_boards

-- Operators.HeadsSourceShift
/-- info: 'SkewRestorationClock.Operators.blk_projOp_sub_E0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.blk_projOp_sub_E0

/-- info: 'SkewRestorationClock.Operators.kblock_sub_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.kblock_sub_corner

/-- info: 'SkewRestorationClock.Operators.vecMulVec_single_mul_mulMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.vecMulVec_single_mul_mulMat

-- Operators.HeadsSpanEnter
/-- info: 'SkewRestorationClock.Operators.enter_zero_of_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.enter_zero_of_plus

-- Operators.HeadsSpanIncl
/-- info: 'SkewRestorationClock.Operators.incl_minus_of_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.incl_minus_of_plus

-- Operators.HeadsSpanningDelta
/-- info: 'SkewRestorationClock.Operators.prop_spanning_internal_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.prop_spanning_internal_delta

-- Operators.HeadsSplitCorners
/-- info: 'SkewRestorationClock.Operators.delta_refl_of_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.delta_refl_of_star

/-- info: 'SkewRestorationClock.Operators.internalSplit2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.internalSplit2

/-- info: 'SkewRestorationClock.Operators.lamM_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lamM_mul

/-- info: 'SkewRestorationClock.Operators.lamP_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lamP_mul

-- Operators.HeadsSplitInternal
/-- info: 'SkewRestorationClock.Operators.internalSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.internalSplit

/-- info: 'SkewRestorationClock.Operators.prop_spanning_internal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.prop_spanning_internal

-- Operators.HeadsSrcCorner
/-- info: 'SkewRestorationClock.Operators.source_mate_corner_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.source_mate_corner_data

-- Operators.HeadsStrictLower
/-- info: 'SkewRestorationClock.Operators.spanning_strict_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.spanning_strict_lower

-- Operators.HeadsSwap
/-- info: 'SkewRestorationClock.Operators.hswap_of_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hswap_of_init

-- Operators.HeadsSwapAssemble
/-- info: 'SkewRestorationClock.Operators.hswap_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hswap_core

/-- info: 'SkewRestorationClock.Operators.hswap_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hswap_plain

/-- info: 'SkewRestorationClock.Operators.hswap_turned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hswap_turned

/-- info: 'SkewRestorationClock.Operators.rowdiff_of_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.rowdiff_of_init

-- Operators.HeadsSwapBoards
/-- info: 'SkewRestorationClock.Operators.firstRow_of_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.firstRow_of_rows

/-- info: 'SkewRestorationClock.Operators.hswap_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hswap_of_rows

/-- info: 'SkewRestorationClock.Operators.hswap_of_rows_turned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hswap_of_rows_turned

-- Operators.HeadsSwapRef
/-- info: 'SkewRestorationClock.Operators.ref_eq_of_firstRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ref_eq_of_firstRow

-- Operators.HeadsSwapWitness
/-- info: 'SkewRestorationClock.Operators.E0_wit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.E0_wit

/-- info: 'SkewRestorationClock.Operators.SwapWitness.hBs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.SwapWitness.hBs

/-- info: 'SkewRestorationClock.Operators.SwapWitness.hBs'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.SwapWitness.hBs'

/-- info: 'SkewRestorationClock.Operators.SwapWitness.hF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.SwapWitness.hF

/-- info: 'SkewRestorationClock.Operators.SwapWitness.hF'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.SwapWitness.hF'

/-- info: 'SkewRestorationClock.Operators.SwapWitness.hP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.SwapWitness.hP

/-- info: 'SkewRestorationClock.Operators.SwapWitness.hW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.SwapWitness.hW

/-- info: 'SkewRestorationClock.Operators.SwapWitness.hstar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.SwapWitness.hstar

/-- info: 'SkewRestorationClock.Operators.SwapWitness.hswap_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.SwapWitness.hswap_witness

/-- info: 'SkewRestorationClock.Operators.adj_wit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.adj_wit

/-- info: 'SkewRestorationClock.Operators.gram_wit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.gram_wit

-- Operators.HeadsTransverse
/-- info: 'SkewRestorationClock.Operators.transverse_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.transverse_identity

-- Operators.HeadsXAllZero
/-- info: 'SkewRestorationClock.Operators.X_all_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.X_all_zero

/-- info: 'SkewRestorationClock.Operators.diag_zero_of_X_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.diag_zero_of_X_zero

-- Operators.HeadsXZero
/-- info: 'SkewRestorationClock.Operators.fr_of_coeffVec_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.fr_of_coeffVec_one

/-- info: 'SkewRestorationClock.Operators.xzero_chartfree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.xzero_chartfree

/-- info: 'SkewRestorationClock.Operators.xzero_of_first_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.xzero_of_first_row

-- Operators.Motion
/-- info: 'SkewRestorationClock.Operators.partial_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.partial_proj

-- Operators.PoleEv
/-- info: 'SkewRestorationClock.Operators.Regular.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.Regular.one

/-- info: 'SkewRestorationClock.Operators.Regular.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.Regular.zero

/-- info: 'SkewRestorationClock.Operators.ev0_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ev0_add

/-- info: 'SkewRestorationClock.Operators.ev0_eq_zero_of_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ev0_eq_zero_of_pole

/-- info: 'SkewRestorationClock.Operators.ev0_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ev0_mul

/-- info: 'SkewRestorationClock.Operators.ev0_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ev0_neg

/-- info: 'SkewRestorationClock.Operators.ev0_ofPS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ev0_ofPS

/-- info: 'SkewRestorationClock.Operators.ev0_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ev0_one

/-- info: 'SkewRestorationClock.Operators.ev0_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ev0_sub

/-- info: 'SkewRestorationClock.Operators.ev0_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ev0_zero

-- Operators.RibbonJoinChart
/-- info: 'SkewRestorationClock.Ribbon.atMostTwoVary_chart_of_selIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.atMostTwoVary_chart_of_selIncl

/-- info: 'SkewRestorationClock.Ribbon.incl_width_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.incl_width_zero

/-- info: 'SkewRestorationClock.Ribbon.last_notMem_image_properCol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.last_notMem_image_properCol

/-- info: 'SkewRestorationClock.Ribbon.propRibbonOuterRows_of_selIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.propRibbonOuterRows_of_selIncl

/-- info: 'SkewRestorationClock.Ribbon.zero_notMem_image_properRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.zero_notMem_image_properRow

-- Operators.SpanHeadColsAbs
/-- info: 'SkewRestorationClock.Operators.span_head_cols_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.span_head_cols_abs

/-- info: 'SkewRestorationClock.Operators.window_profile_of_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.window_profile_of_corner

-- Operators.SpanHeadIncl
/-- info: 'SkewRestorationClock.Operators.lem_span_head_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lem_span_head_incl

/-- info: 'SkewRestorationClock.Operators.span_head_boards_chi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.span_head_boards_chi

-- Operators.SpanHeadInclLocal
/-- info: 'SkewRestorationClock.Operators.lem_span_head_incl_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lem_span_head_incl_local

-- Operators.SpanHeadInclMinus
/-- info: 'SkewRestorationClock.Operators.lem_span_head_incl_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lem_span_head_incl_minus

-- Operators.SpanHeadInclMinusLocal
/-- info: 'SkewRestorationClock.Operators.lem_span_head_incl_minus_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lem_span_head_incl_minus_local

-- Operators.SpanHeadOfHeights
/-- info: 'SkewRestorationClock.Operators.lem_span_head_incl_minus_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lem_span_head_incl_minus_of_heights

/-- info: 'SkewRestorationClock.Operators.lem_span_head_incl_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lem_span_head_incl_of_heights

/-- info: 'SkewRestorationClock.Operators.lem_span_head_rows_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lem_span_head_rows_of_heights

/-- info: 'SkewRestorationClock.Operators.local_heights_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.local_heights_of_heights

-- Operators.SpanHeadRows
/-- info: 'SkewRestorationClock.Operators.lem_span_head_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lem_span_head_rows

-- Operators.SpanHeadRowsLocal
/-- info: 'SkewRestorationClock.Operators.lem_span_head_rows_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lem_span_head_rows_local

-- Operators.Tied2AltFinal
/-- info: 'SkewRestorationClock.Operators.ribbonSelInclNonspanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ribbonSelInclNonspanning

/-- info: 'SkewRestorationClock.Operators.ribbonSelIncl_of_alternatives_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ribbonSelIncl_of_alternatives_final

-- Operators.Tied2AltRefute
/-- info: 'SkewRestorationClock.Operators.not_ribbonNonspanningInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.not_ribbonNonspanningInputs

-- Operators.Tied2CapAlt
/-- info: 'SkewRestorationClock.Operators.chart_alt_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.chart_alt_plain

/-- info: 'SkewRestorationClock.Operators.chart_alt_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.chart_alt_turn

-- Operators.Tied2CapChart
/-- info: 'SkewRestorationClock.Operators.capStarts_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.capStarts_of_chart

-- Operators.Tied2CapDerive
/-- info: 'SkewRestorationClock.Operators.source_corners_zero_of_nospan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.source_corners_zero_of_nospan

/-- info: 'SkewRestorationClock.Operators.uniqueCaps_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.uniqueCaps_of_data

-- Operators.Tied2CaseSplit
/-- info: 'SkewRestorationClock.Operators.ribbonSelIncl_tied_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ribbonSelIncl_tied_branch

-- Operators.Tied2CasesFree4
/-- info: 'SkewRestorationClock.Operators.hone_of_width_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hone_of_width_le_four

-- Operators.Tied2CasesGen4
/-- info: 'SkewRestorationClock.Operators.ribbonSelIncl_of_cases_gen4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ribbonSelIncl_of_cases_gen4

-- Operators.Tied2Closed
/-- info: 'SkewRestorationClock.Operators.lem_tied_chart_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lem_tied_chart_closed

-- Operators.Tied2ClosedC
/-- info: 'SkewRestorationClock.Operators.lem_tied_chart_closed_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lem_tied_chart_closed_corner

-- Operators.Tied2HeightsSig
/-- info: 'SkewRestorationClock.Operators.tied_heights_of_signature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.tied_heights_of_signature

-- Operators.Tied2Hsep
/-- info: 'SkewRestorationClock.Operators.tied_hsep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.tied_hsep

-- Operators.Tied2InstFinal
/-- info: 'SkewRestorationClock.Operators.tied_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.tied_instance

-- Operators.Tied2InstGen4
/-- info: 'SkewRestorationClock.Operators.figure_witness_gen4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.figure_witness_gen4

/-- info: 'SkewRestorationClock.Operators.two_witness_gen4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.two_witness_gen4

-- Operators.Tied2InstGen4More
/-- info: 'SkewRestorationClock.Operators.figureRot_witness_gen4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.figureRot_witness_gen4

/-- info: 'SkewRestorationClock.Operators.ufl_witness_gen4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ufl_witness_gen4

/-- info: 'SkewRestorationClock.Operators.unit_witness_gen4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.unit_witness_gen4

/-- info: 'SkewRestorationClock.Operators.zero_witness_gen4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.zero_witness_gen4

-- Operators.Tied2InstTwo
/-- info: 'SkewRestorationClock.Operators.twoChart_isProperLegalOfPitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.twoChart_isProperLegalOfPitch

-- Operators.Tied2InstTwoB
/-- info: 'SkewRestorationClock.Operators.twoBChart_isProperLegalOfPitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.twoBChart_isProperLegalOfPitch

-- Operators.Tied2LemTiedB
/-- info: 'SkewRestorationClock.Operators.lem_tied_chart_final'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lem_tied_chart_final'

-- Operators.Tied2Loss
/-- info: 'SkewRestorationClock.Operators.loss_of_data_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.loss_of_data_owner

/-- info: 'SkewRestorationClock.Operators.loss_of_data_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.loss_of_data_plain

-- Operators.Tied2LossOther
/-- info: 'SkewRestorationClock.Operators.loss_other_color' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.loss_other_color

-- Operators.Tied2N17Head9
/-- info: 'SkewRestorationClock.Cell.n17Partner_corner6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17Partner_corner6

/-- info: 'SkewRestorationClock.Cell.n17Partner_corner9T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17Partner_corner9T

/-- info: 'SkewRestorationClock.Cell.n17_head_incl_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17_head_incl_minus

/-- info: 'SkewRestorationClock.Cell.n17_head_incl_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17_head_incl_plain

-- Operators.Tied2N17Source
/-- info: 'SkewRestorationClock.Cell.n17Mate_hone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.n17Mate_hone

-- Operators.Tied2NeighborsA
/-- info: 'SkewRestorationClock.Operators.hnb_of_neighbors_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.hnb_of_neighbors_delta

/-- info: 'SkewRestorationClock.Operators.neighbors_case_a_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.neighbors_case_a_delta

/-- info: 'SkewRestorationClock.Operators.transverse_case_a_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.transverse_case_a_form

-- Operators.Tied2NeighborsDelta
/-- info: 'SkewRestorationClock.Operators.neighbors_step_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.neighbors_step_delta

-- Operators.Tied2OtherFromLoss
/-- info: 'SkewRestorationClock.Operators.otherPosOr_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.otherPosOr_flip

/-- info: 'SkewRestorationClock.Operators.otherPosOr_nonflip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.otherPosOr_nonflip

-- Operators.Tied2RotMate
/-- info: 'SkewRestorationClock.Operators.rot_mate_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.rot_mate_starts

-- Operators.Tied2SigTransfer
/-- info: 'SkewRestorationClock.Operators.lem_tied_chart_incl_sig_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lem_tied_chart_incl_sig_all

-- Operators.Tied2SrcEq
/-- info: 'SkewRestorationClock.Operators.src_proj_eq_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.src_proj_eq_plain

/-- info: 'SkewRestorationClock.Operators.src_proj_eq_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.src_proj_eq_turn

-- Operators.Tied2TiedRot
/-- info: 'SkewRestorationClock.Operators.tied_rot_witness_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.tied_rot_witness_branch

-- Operators.Tied2TiedWit
/-- info: 'SkewRestorationClock.Operators.tied_witness_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.tied_witness_branch

-- Operators.Tied2TwoBInst
/-- info: 'SkewRestorationClock.Operators.twoB_largestOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.twoB_largestOnce

/-- info: 'SkewRestorationClock.Operators.twoB_witness_gen4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.twoB_witness_gen4

-- Operators.Tied2TwoSigInst
/-- info: 'SkewRestorationClock.Operators.two_largestOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.two_largestOnce

-- Operators.Tied2UniqueBranch
/-- info: 'SkewRestorationClock.Operators.ribbonSelIncl_unique_end_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ribbonSelIncl_unique_end_branch

-- Operators.Tied2UniqueCaps
/-- info: 'SkewRestorationClock.Operators.unique_end_loss_of_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.unique_end_loss_of_caps

-- Operators.Tied2UniqueDiag
/-- info: 'SkewRestorationClock.Operators.unique_end_diag_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.unique_end_diag_chart

-- Operators.Tied2UniqueDiagWit
/-- info: 'SkewRestorationClock.Operators.figure_witness_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.figure_witness_diag

/-- info: 'SkewRestorationClock.Operators.twoB_witness_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.twoB_witness_diag

/-- info: 'SkewRestorationClock.Operators.two_witness_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.two_witness_diag

-- Operators.Tied2UniqueWit
/-- info: 'SkewRestorationClock.Operators.figure_witness_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.figure_witness_unique

/-- info: 'SkewRestorationClock.Operators.twoB_witness_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.twoB_witness_unique

/-- info: 'SkewRestorationClock.Operators.two_witness_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.two_witness_unique

-- Operators.Tied2UnitEnd
/-- info: 'SkewRestorationClock.Operators.incl_of_unit_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.incl_of_unit_window

/-- info: 'SkewRestorationClock.Operators.ribbonSelIncl_unit_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.ribbonSelIncl_unit_branch

-- Operators.TiedNeutral
/-- info: 'SkewRestorationClock.Operators.source_heads_eq_of_nospan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.source_heads_eq_of_nospan

-- Operators.TiedWindow
/-- info: 'SkewRestorationClock.Operators.source_mate_corner_data_win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.source_mate_corner_data_win

-- Operators.UniqueEndMateAll
/-- info: 'SkewRestorationClock.Operators.unique_end_loss_mate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.unique_end_loss_mate

-- Operators.UniqueEndMateUnit
/-- info: 'SkewRestorationClock.Operators.unique_end_loss_mate_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.unique_end_loss_mate_unit

-- Operators.UpperWitnesses
/-- info: 'SkewRestorationClock.Operators.converse_include_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.converse_include_sorted

-- Operators.WindowRegular
/-- info: 'SkewRestorationClock.Operators.iota_inv_of_chi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.iota_inv_of_chi

/-- info: 'SkewRestorationClock.Operators.paddedInv_regular_of_corner_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.paddedInv_regular_of_corner_zero

/-- info: 'SkewRestorationClock.Operators.window_sel_of_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.window_sel_of_full

-- Probes.Assembly
/-- info: 'SkewRestorationClock.lemProbes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.lemProbes

/-- info: 'SkewRestorationClock.thmPrimeContained_of_thmPitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.thmPrimeContained_of_thmPitch

/-- info: 'SkewRestorationClock.thmPrime_of_thmPitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.thmPrime_of_thmPitch

-- Probes.CalibrationRows
/-- info: 'SkewRestorationClock.Probes.calibration_of_rowStrips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.calibration_of_rowStrips

-- Probes.ChartEndWords
/-- info: 'SkewRestorationClock.Probes.mate_endWords_of_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.mate_endWords_of_chart_source

-- Probes.CoframeGapped
/-- info: 'SkewRestorationClock.Probes.coframeOf_gapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.coframeOf_gapped

-- Probes.CoframeRational
/-- info: 'SkewRestorationClock.Probes.coframeOf_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.coframeOf_rational

-- Probes.CoframeRow
/-- info: 'SkewRestorationClock.Probes.coframeOf_rowStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.coframeOf_rowStrip

-- Probes.CoframeZero
/-- info: 'SkewRestorationClock.Probes.coframeOf_rowStrip_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.coframeOf_rowStrip_zero

-- Probes.CompCutsStrip
/-- info: 'SkewRestorationClock.Operators.compCuts_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.compCuts_of_strip

/-- info: 'SkewRestorationClock.Operators.edge_block_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.edge_block_of_strip

/-- info: 'SkewRestorationClock.Operators.stripColsPriv_of_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.stripColsPriv_of_turn

-- Probes.CompDriver
/-- info: 'SkewRestorationClock.Ribbon.mate_blocks_upper_stationary_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.mate_blocks_upper_stationary_C

-- Probes.CompEdgeBlock
/-- info: 'SkewRestorationClock.Operators.edge_block_of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.edge_block_of_comp

-- Probes.CompositeData
/-- info: 'SkewRestorationClock.Probes.composite_data_of_coframe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.composite_data_of_coframe

-- Probes.CompositeDataChart
/-- info: 'SkewRestorationClock.Probes.coframeOf_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.coframeOf_chart

/-- info: 'SkewRestorationClock.Probes.composite_data_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.composite_data_of_chart

-- Probes.CompositeDataChartWitness
/-- info: 'SkewRestorationClock.Probes.p4w1_composite_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.p4w1_composite_data

-- Probes.Corner
/-- info: 'SkewRestorationClock.lemProbesCorner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.lemProbesCorner

-- Probes.CoveredCross
/-- info: 'SkewRestorationClock.Probes.hcross_of_stripRows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.hcross_of_stripRows

-- Probes.CoveredSplit
/-- info: 'SkewRestorationClock.Ribbon.sandwich_of_covered'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.sandwich_of_covered'

-- Probes.CoveredWindowBlock
/-- info: 'SkewRestorationClock.Probes.blk_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.blk_blk

/-- info: 'SkewRestorationClock.Probes.blk_eq_of_winSel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.blk_eq_of_winSel_eq

/-- info: 'SkewRestorationClock.Probes.covered_window_block_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.covered_window_block_eq

-- Probes.CoveredWindowGridded
/-- info: 'SkewRestorationClock.Probes.covered_window_trace_gridded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.covered_window_trace_gridded

-- Probes.CoveredWindowInstance
/-- info: 'SkewRestorationClock.Probes.covered_trace_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.covered_trace_core

/-- info: 'SkewRestorationClock.Probes.p4w1_covered_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.p4w1_covered_trace

/-- info: 'SkewRestorationClock.Probes.p4w1_src_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.p4w1_src_cuts

-- Probes.CoveredWindowN6
/-- info: 'SkewRestorationClock.Probes.n6_cov_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.n6_cov_data

/-- info: 'SkewRestorationClock.Probes.n6_covered_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.n6_covered_core

/-- info: 'SkewRestorationClock.Probes.n6_covered_trace_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.n6_covered_trace_1

/-- info: 'SkewRestorationClock.Probes.n6_covered_trace_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.n6_covered_trace_3

-- Probes.CoveredWindowSizes
/-- info: 'SkewRestorationClock.Probes.blk_eq_of_winSel_eq_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.blk_eq_of_winSel_eq_sizes

/-- info: 'SkewRestorationClock.Probes.blk_projOpOf_trial_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.blk_projOpOf_trial_sizes

/-- info: 'SkewRestorationClock.Probes.covered_window_trace_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.covered_window_trace_sizes

-- Probes.CoveredWindowTrace
/-- info: 'SkewRestorationClock.Probes.covered_window_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.covered_window_trace

-- Probes.EndCuts
/-- info: 'SkewRestorationClock.Ribbon.nonribbonEndCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.nonribbonEndCuts

/-- info: 'SkewRestorationClock.Ribbon.nonribbonPopulations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.nonribbonPopulations

-- Probes.FreeBetween
/-- info: 'SkewRestorationClock.Ribbon.thmPitch_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.thmPitch_final

-- Probes.FreeHeads
/-- info: 'SkewRestorationClock.Ribbon.thmPitch_of_layoutT_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.thmPitch_of_layoutT_between

-- Probes.GappedInverse
/-- info: 'SkewRestorationClock.Probes.exists_gapped_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.exists_gapped_injective

-- Probes.IntervalProjection
/-- info: 'SkewRestorationClock.Probes.blk_projOpOf_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.blk_projOpOf_conj

/-- info: 'SkewRestorationClock.Probes.blk_projOpOf_of_ratio_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.blk_projOpOf_of_ratio_one

/-- info: 'SkewRestorationClock.Probes.blk_projOpOf_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.blk_projOpOf_trial

/-- info: 'SkewRestorationClock.Probes.blk_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.blk_sub

-- Probes.IntervalProjectionWitness
/-- info: 'SkewRestorationClock.Probes.w0_interval_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.w0_interval_projection

-- Probes.LargeHeightsHead
/-- info: 'SkewRestorationClock.Strip.headReturnBwd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.headReturnBwd_compose

/-- info: 'SkewRestorationClock.Strip.headReturnFwd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.headReturnFwd_compose

/-- info: 'SkewRestorationClock.Strip.headTerm_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.headTerm_bounds

/-- info: 'SkewRestorationClock.Strip.heightB_compose_head_formula_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.heightB_compose_head_formula_le

/-- info: 'SkewRestorationClock.Strip.largeHeights_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.largeHeights_compose

/-- info: 'SkewRestorationClock.Strip.slot_values_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.slot_values_last

/-- info: 'SkewRestorationClock.Strip.slot_values_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.slot_values_zero

-- Probes.LargeHeightsReduction
/-- info: 'SkewRestorationClock.Strip.largeHeights_of_headReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.largeHeights_of_headReturn

-- Probes.LargeHeightsWitness
/-- info: 'SkewRestorationClock.Strip.p4w1_src_largeHeights_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.p4w1_src_largeHeights_generic

-- Probes.LayoutTInstance
/-- info: 'SkewRestorationClock.Probes.p4_body'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.p4_body'

/-- info: 'SkewRestorationClock.Probes.p4_noThinRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.p4_noThinRun

-- Probes.Line
/-- info: 'SkewRestorationClock.lemProbesLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.lemProbesLine

-- Probes.MateEndBlocks
/-- info: 'SkewRestorationClock.Probes.mateEndBlocks_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.mateEndBlocks_of_windows

-- Probes.MateEndBlocksChart
/-- info: 'SkewRestorationClock.Probes.mate_cut_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.mate_cut_of_heights

/-- info: 'SkewRestorationClock.Probes.mate_hDelta_of_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.mate_hDelta_of_chart_source

-- Probes.MateEndBlocksNonribbon
/-- info: 'SkewRestorationClock.Probes.chart_source_end_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.chart_source_end_cuts

/-- info: 'SkewRestorationClock.Probes.mateEndBlocks_of_nonribbon_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.mateEndBlocks_of_nonribbon_chart

/-- info: 'SkewRestorationClock.Probes.mate_cuts_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.mate_cuts_of_heights

-- Probes.MateEndBlocksTurned
/-- info: 'SkewRestorationClock.Probes.mateEndBlocksTurned_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.mateEndBlocksTurned_of_windows

-- Probes.MateEndBlocksTurnedWitness
/-- info: 'SkewRestorationClock.Probes.w0_endBlocksTurned_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.w0_endBlocksTurned_source

-- Probes.MateEndBlocksWitness
/-- info: 'SkewRestorationClock.Probes.w0_endBlocks_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.w0_endBlocks_source

-- Probes.MateReading
/-- info: 'SkewRestorationClock.Probes.readingLayout_of_trial_mate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.readingLayout_of_trial_mate

-- Probes.MotionStrip
/-- info: 'SkewRestorationClock.Operators.motionResidual_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.motionResidual_of_strip

/-- info: 'SkewRestorationClock.Operators.motionRowsLocal_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.motionRowsLocal_of_strip

-- Probes.N20FFinal
/-- info: 'SkewRestorationClock.Probes.pg_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.pg_final

-- Probes.N20Final
/-- info: 'SkewRestorationClock.Probes.pr_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.pr_final

-- Probes.N6FFinal
/-- info: 'SkewRestorationClock.Probes.nf_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.nf_final

-- Probes.N6Final
/-- info: 'SkewRestorationClock.Probes.n6_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.n6_final

-- Probes.NoLargeEnds
/-- info: 'SkewRestorationClock.Probes.mateWindow0Words_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.mateWindow0Words_self

/-- info: 'SkewRestorationClock.Probes.privateReturnFinal_nolarge_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.privateReturnFinal_nolarge_self

-- Probes.NoLargeReturn
/-- info: 'SkewRestorationClock.Probes.mateStripFromPairedSum_nolarge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.mateStripFromPairedSum_nolarge

/-- info: 'SkewRestorationClock.Probes.privateReturnFinal_nolarge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.privateReturnFinal_nolarge

-- Probes.NoLargeWitness
/-- info: 'SkewRestorationClock.Probes.nl_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.nl_final

-- Probes.NongridCut
/-- info: 'SkewRestorationClock.Probes.NongridCut.stripRows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.NongridCut.stripRows

/-- info: 'SkewRestorationClock.Probes.nongridCut_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.nongridCut_composite

/-- info: 'SkewRestorationClock.Probes.nongridCut_of_stripRows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.nongridCut_of_stripRows

-- Probes.P4Final
/-- info: 'SkewRestorationClock.Probes.p4_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.p4_final

-- Probes.P4FlipFinal
/-- info: 'SkewRestorationClock.Probes.pf_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.pf_final

-- Probes.PairedChain
/-- info: 'SkewRestorationClock.Ribbon.mate_blocks_upper_stationary_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.mate_blocks_upper_stationary_P

/-- info: 'SkewRestorationClock.Ribbon.pairedEdge_of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.pairedEdge_of_comp

-- Probes.PairedLayout
/-- info: 'SkewRestorationClock.Probes.blockChange_paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.blockChange_paired

-- Probes.ParentCutsGeneric
/-- info: 'SkewRestorationClock.Probes.mate_cuts_of_source_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.mate_cuts_of_source_cuts

/-- info: 'SkewRestorationClock.Probes.parentCuts_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.parentCuts_of_chart

/-- info: 'SkewRestorationClock.Probes.parentCuts_of_source_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.parentCuts_of_source_heights

/-- info: 'SkewRestorationClock.Probes.windows_of_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.windows_of_chart_source

-- Probes.ParentCutsRows
/-- info: 'SkewRestorationClock.Probes.parentCuts_of_chart_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.parentCuts_of_chart_rows

/-- info: 'SkewRestorationClock.Probes.profile_index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.profile_index_eq

/-- info: 'SkewRestorationClock.Probes.setting_one_le_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.setting_one_le_index

/-- info: 'SkewRestorationClock.Probes.windows_of_chart_source_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.windows_of_chart_source_rows

-- Probes.ParentCutsRowsWitness
/-- info: 'SkewRestorationClock.Probes.w0_windows_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.w0_windows_rows

-- Probes.ParentCutsWitness
/-- info: 'SkewRestorationClock.Probes.w0_parentCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.w0_parentCuts

/-- info: 'SkewRestorationClock.Probes.w0_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.w0_windows

-- Probes.PrincipalBlockConj
/-- info: 'SkewRestorationClock.Probes.principalBlock_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.principalBlock_conj

-- Probes.PrincipalBlockConjWitness
/-- info: 'SkewRestorationClock.Probes.principalBlock_conj_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.principalBlock_conj_witness

-- Probes.PrivateRuns
/-- info: 'SkewRestorationClock.Grid.privateBits_of_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.privateBits_of_runs

/-- info: 'SkewRestorationClock.Grid.privateRunWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.privateRunWords

-- Probes.Q4Final
/-- info: 'SkewRestorationClock.Probes.q4_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.q4_final

-- Probes.RationalGapped
/-- info: 'SkewRestorationClock.Probes.exists_rational_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.exists_rational_injective

-- Probes.ReadingTurn
/-- info: 'SkewRestorationClock.Probes.readingLayout_antiT_of_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.readingLayout_antiT_of_rotate

-- Probes.Ribbon
/-- info: 'SkewRestorationClock.lemProbesRibbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.lemProbesRibbon

-- Probes.SingleRow
/-- info: 'SkewRestorationClock.Ribbon.singleRowPitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.singleRowPitch

-- Probes.StripComposite
/-- info: 'SkewRestorationClock.Strip.edge_block_of_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.edge_block_of_composite

/-- info: 'SkewRestorationClock.Strip.projOp_row_zero_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.projOp_row_zero_composite

/-- info: 'SkewRestorationClock.Strip.stripColsPriv_kPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.stripColsPriv_kPlus

/-- info: 'SkewRestorationClock.Strip.stripPeriodic_composite_of_rowStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.stripPeriodic_composite_of_rowStrip

-- Probes.StripTransport
/-- info: 'SkewRestorationClock.Operators.stripColsPriv_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.stripColsPriv_transport

/-- info: 'SkewRestorationClock.Operators.strip_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.strip_transport

-- Probes.ThinRunObstruction
/-- info: 'SkewRestorationClock.Probes.noRun_n6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.noRun_n6

/-- info: 'SkewRestorationClock.Probes.noRun_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.noRun_nf

/-- info: 'SkewRestorationClock.Probes.noRun_p4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.noRun_p4

/-- info: 'SkewRestorationClock.Probes.noRun_pf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.noRun_pf

/-- info: 'SkewRestorationClock.Probes.noRun_q4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.noRun_q4

-- Probes.TrialBoardFull
/-- info: 'SkewRestorationClock.Probes.trialBoardFull_of_mate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.trialBoardFull_of_mate

-- Probes.TrialFinal
/-- info: 'SkewRestorationClock.Probes.lemPrivateReturn_final_of_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.lemPrivateReturn_final_of_trial

-- Probes.TrialRefl
/-- info: 'SkewRestorationClock.Probes.lemPrivateReturn_final_of_trial_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.lemPrivateReturn_final_of_trial_refl

-- Probes.W0Final
/-- info: 'SkewRestorationClock.Probes.w0_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.w0_final

-- Probes.W4Coframe
/-- info: 'SkewRestorationClock.Probes.w4_final6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.w4_final6

-- Probes.WindowEndWords
/-- info: 'SkewRestorationClock.Probes.endWords_of_windowsAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.endWords_of_windowsAgree

/-- info: 'SkewRestorationClock.Probes.words_eq_of_lastWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.words_eq_of_lastWindow

-- Probes.Witness5Reading
/-- info: 'SkewRestorationClock.Probes.w5_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.w5_reading

-- Proper.JointPrivate
/-- info: 'SkewRestorationClock.Proper.lemJointTransfer_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Proper.lemJointTransfer_of_inputs

-- Proper.RedBlueFiber
/-- info: 'SkewRestorationClock.Proper.blueIncrement_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Proper.blueIncrement_all

-- Proper.RedInduction
/-- info: 'SkewRestorationClock.Proper.red_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Proper.red_induction

-- Proper.RedMean2
/-- info: 'SkewRestorationClock.Proper.mean_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Proper.mean_identity

-- Proper.RedSupplyFinal
/-- info: 'SkewRestorationClock.Proper.lemRedSupply_of_pitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Proper.lemRedSupply_of_pitch

-- Ribbon.BoardThreshold
/-- info: 'SkewRestorationClock.Ribbon.lem_threshold_boards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.lem_threshold_boards

-- Ribbon.ChartHeads
/-- info: 'SkewRestorationClock.Ribbon.chart_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.chart_heads

-- Ribbon.ChartMate
/-- info: 'SkewRestorationClock.Ribbon.chart_private_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.chart_private_count

-- Ribbon.ChartStationary
/-- info: 'SkewRestorationClock.Ribbon.chart_private_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.chart_private_flags

-- Ribbon.CutTransfer
/-- info: 'SkewRestorationClock.Ribbon.cut_of_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.cut_of_sum

-- Ribbon.HeadCuts
/-- info: 'SkewRestorationClock.Ribbon.chart_head_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.chart_head_cuts

/-- info: 'SkewRestorationClock.Ribbon.head_cuts_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.head_cuts_of_heights

-- Ribbon.HeadCutsLocal
/-- info: 'SkewRestorationClock.Ribbon.head_cuts_of_local_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.head_cuts_of_local_heights

/-- info: 'SkewRestorationClock.Ribbon.head_cuts_source_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.head_cuts_source_local

-- Ribbon.HeadPop
/-- info: 'SkewRestorationClock.Ribbon.headSupp_pop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.headSupp_pop

-- Ribbon.Homog.Hrank
/-- info: 'SkewRestorationClock.Ribbon.Homog.atMostTwoVary_mate_of_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.Homog.atMostTwoVary_mate_of_incl

/-- info: 'SkewRestorationClock.Ribbon.Homog.chart_private_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.Homog.chart_private_rank

-- Ribbon.Homog.UnitDrop
/-- info: 'SkewRestorationClock.Ribbon.Homog.mate_total_drop_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.Homog.mate_total_drop_unit

/-- info: 'SkewRestorationClock.Ribbon.Homog.terminalCopy_of_internal_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.Homog.terminalCopy_of_internal_unit

-- Ribbon.Homog.UnitMate
/-- info: 'SkewRestorationClock.Ribbon.Homog.chart_private_count_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.Homog.chart_private_count_unit

-- Ribbon.Homog.UnitPole
/-- info: 'SkewRestorationClock.Ribbon.Homog.board_poleData_starts_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.Homog.board_poleData_starts_unit

-- Ribbon.Homog.UnitRank
/-- info: 'SkewRestorationClock.Ribbon.Homog.window_unit_count_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.Homog.window_unit_count_common

-- Ribbon.Paired
/-- info: 'SkewRestorationClock.Ribbon.common_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.common_G

/-- info: 'SkewRestorationClock.Ribbon.common_K_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.common_K_sum

/-- info: 'SkewRestorationClock.Ribbon.common_P_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.common_P_sum

-- Ribbon.PairedDet
/-- info: 'SkewRestorationClock.Ribbon.paired_rank_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.paired_rank_common

-- Ribbon.PrivateFlags
/-- info: 'SkewRestorationClock.Ribbon.private_flags_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.private_flags_stationary

-- Ribbon.TotalDrop
/-- info: 'SkewRestorationClock.Ribbon.mate_total_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.mate_total_drop

-- Statements.FixedMark
/-- info: 'SkewRestorationClock.lemFixedMark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.lemFixedMark

-- Strip.Bounds
/-- info: 'SkewRestorationClock.Strip.stripBounds_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.stripBounds_of_strip

-- Strip.ChiFormula
/-- info: 'SkewRestorationClock.Strip.chi_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.chi_formula

/-- info: 'SkewRestorationClock.Strip.strip_last_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.strip_last_head

-- Strip.Deriv
/-- info: 'SkewRestorationClock.Strip.deriv_chi_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.deriv_chi_lift

-- Strip.Formula
/-- info: 'SkewRestorationClock.Strip.strip_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.strip_formula

-- Strip.Low
/-- info: 'SkewRestorationClock.Strip.alpha_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.alpha_low

/-- info: 'SkewRestorationClock.Strip.deriv_sigma0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.deriv_sigma0

-- Strip.PairedBelow
/-- info: 'SkewRestorationClock.Strip.crossing_below_of_sorted_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.crossing_below_of_sorted_K

-- Strip.Pairing
/-- info: 'SkewRestorationClock.Strip.chi_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.chi_pairing

-- Strip.Shape
/-- info: 'SkewRestorationClock.Strip.stripShape_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.stripShape_of_strip

-- Strip.Terminal
/-- info: 'SkewRestorationClock.Strip.deriv_signal_eq_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.deriv_signal_eq_trial

/-- info: 'SkewRestorationClock.Strip.dlog_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.dlog_terminal

-- Strip.WordsCalib
/-- info: 'SkewRestorationClock.Strip.gridded_G_of_lem_calibration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.gridded_G_of_lem_calibration

-- Strip.WordsCap
/-- info: 'SkewRestorationClock.Strip.capIdentification_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.capIdentification_strip

-- Strip.WordsCapPair
/-- info: 'SkewRestorationClock.Strip.capIdentification_compose_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.capIdentification_compose_pair

-- Strip.WordsClosed
/-- info: 'SkewRestorationClock.Strip.free_action_final_strip_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.free_action_final_strip_closed

-- Strip.WordsCoarseGeneral
/-- info: 'SkewRestorationClock.Strip.exists_paddedInverse_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.exists_paddedInverse_ratio

-- Strip.WordsCoarseLetters
/-- info: 'SkewRestorationClock.Strip.coarsePhi_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.coarsePhi_injective

/-- info: 'SkewRestorationClock.Strip.exists_coarse_paddedInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.exists_coarse_paddedInverse

-- Strip.WordsCoarseZero
/-- info: 'SkewRestorationClock.Strip.exists_paddedInverse_ratio_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.exists_paddedInverse_ratio_zero

-- Strip.WordsEndSel
/-- info: 'SkewRestorationClock.Strip.endSelAgree_of_composite_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.endSelAgree_of_composite_words

/-- info: 'SkewRestorationClock.Strip.p3_hWag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.p3_hWag

/-- info: 'SkewRestorationClock.Strip.p3_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.p3_terminal

-- Strip.WordsEndSelPairs
/-- info: 'SkewRestorationClock.Strip.endSel_of_composite_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.endSel_of_composite_occ

-- Strip.WordsExtendsRatio
/-- info: 'SkewRestorationClock.Strip.extendsThrough_ratioM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.extendsThrough_ratioM

/-- info: 'SkewRestorationClock.Strip.extendsThrough_ratioP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.extendsThrough_ratioP

-- Strip.WordsExtendsThrough
/-- info: 'SkewRestorationClock.Strip.extendsThrough_of_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.extendsThrough_of_trial

/-- info: 'SkewRestorationClock.Strip.lem_extension_free_head_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.lem_extension_free_head_long

/-- info: 'SkewRestorationClock.Strip.p3_extendsThrough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.p3_extendsThrough

/-- info: 'SkewRestorationClock.Strip.p3_extendsThrough_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.p3_extendsThrough_free

-- Strip.WordsExtension
/-- info: 'SkewRestorationClock.Strip.lem_extension_of_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.lem_extension_of_independent

-- Strip.WordsExtensionLong
/-- info: 'SkewRestorationClock.Strip.coarseNonsingular_of_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.coarseNonsingular_of_below

/-- info: 'SkewRestorationClock.Strip.lem_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.lem_extension

/-- info: 'SkewRestorationClock.Strip.lem_extension_final_w4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.lem_extension_final_w4

-- Strip.WordsExtensionMate
/-- info: 'SkewRestorationClock.Strip.extendsThrough_free_mate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.extendsThrough_free_mate

/-- info: 'SkewRestorationClock.Strip.lem_extension_of_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.lem_extension_of_layout

/-- info: 'SkewRestorationClock.Strip.p3_lem_extension_of_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.p3_lem_extension_of_layout

-- Strip.WordsExtensionWitness
/-- info: 'SkewRestorationClock.Strip.lem_extension_w4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.lem_extension_w4

-- Strip.WordsLargeBridge
/-- info: 'SkewRestorationClock.Strip.largeOnGrid_of_largeHeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.largeOnGrid_of_largeHeights

-- Strip.WordsLargeSource
/-- info: 'SkewRestorationClock.Strip.hsrc_of_largeHeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.hsrc_of_largeHeights

-- Strip.WordsLayoutBridge
/-- info: 'SkewRestorationClock.Strip.childLayout_of_childData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.childLayout_of_childData

/-- info: 'SkewRestorationClock.Strip.extendsThrough_of_childData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.extendsThrough_of_childData

/-- info: 'SkewRestorationClock.Strip.extendsThrough_of_childSettings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.extendsThrough_of_childSettings

/-- info: 'SkewRestorationClock.Strip.extendsThrough_rot_of_childData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.extendsThrough_rot_of_childData

/-- info: 'SkewRestorationClock.Strip.hlarge_of_childSetting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.hlarge_of_childSetting

/-- info: 'SkewRestorationClock.Strip.outer_flags_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.outer_flags_of_window

/-- info: 'SkewRestorationClock.Strip.p3_extendsThrough_of_childSetting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.p3_extendsThrough_of_childSetting

/-- info: 'SkewRestorationClock.Strip.p3_extendsThrough_rot_of_childSetting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.p3_extendsThrough_rot_of_childSetting

-- Strip.WordsMarkChild
/-- info: 'SkewRestorationClock.Strip.childData_of_chartChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.childData_of_chartChild

/-- info: 'SkewRestorationClock.Strip.childData_of_chartChild_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.childData_of_chartChild_legal

-- Strip.WordsMarkReading
/-- info: 'SkewRestorationClock.Strip.markReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.markReading

-- Strip.WordsPairChainSource
/-- info: 'SkewRestorationClock.Strip.p4_chainSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.p4_chainSource

-- Strip.WordsPairCoframe
/-- info: 'SkewRestorationClock.Strip.p3w1_coframe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.p3w1_coframe

/-- info: 'SkewRestorationClock.Strip.p4w1_coframe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.p4w1_coframe

-- Strip.WordsPairP3Setting
/-- info: 'SkewRestorationClock.Strip.p3_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.p3_setting

-- Strip.WordsPairWindows
/-- info: 'SkewRestorationClock.Strip.p4_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.p4_windows

-- Strip.WordsPeriod
/-- info: 'SkewRestorationClock.Strip.rowStrip_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.rowStrip_periodic

-- Strip.WordsPeriodLow
/-- info: 'SkewRestorationClock.Strip.rowStrip_periodic_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.rowStrip_periodic_low

-- Strip.WordsPrivM6Actual
/-- info: 'SkewRestorationClock.Strip.m6_privateReturn_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.m6_privateReturn_actual

-- Strip.WordsPrivP3Actual
/-- info: 'SkewRestorationClock.Strip.p3_privateReturn_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.p3_privateReturn_actual

-- Strip.WordsPrivate
/-- info: 'SkewRestorationClock.Strip.compose_first_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.compose_first_words

/-- info: 'SkewRestorationClock.Strip.compose_private_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.compose_private_const

/-- info: 'SkewRestorationClock.Strip.privateWindowWords_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.privateWindowWords_compose

-- Strip.WordsStripBelow
/-- info: 'SkewRestorationClock.Strip.lem_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.lem_strip

/-- info: 'SkewRestorationClock.Strip.lem_strip_of_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.lem_strip_of_below

/-- info: 'SkewRestorationClock.Strip.lem_strip_p3_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.lem_strip_p3_below

/-- info: 'SkewRestorationClock.Strip.lem_strip_p3_conclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.lem_strip_p3_conclusion

-- Strip.WordsStripIndep
/-- info: 'SkewRestorationClock.Strip.coarseIndependent_of_rowStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.coarseIndependent_of_rowStrip

-- Strip.WordsStripLemma
/-- info: 'SkewRestorationClock.Strip.lem_strip_of_coframe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.lem_strip_of_coframe

/-- info: 'SkewRestorationClock.Strip.lem_strip_p3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.lem_strip_p3

/-- info: 'SkewRestorationClock.Strip.lem_strip_p4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.lem_strip_p4

/-- info: 'SkewRestorationClock.Strip.lem_strip_w4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.lem_strip_w4

-- Strip.WordsTerminalPairs
/-- info: 'SkewRestorationClock.Strip.b20_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.b20_terminal

/-- info: 'SkewRestorationClock.Strip.hWag_of_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.hWag_of_setting

/-- info: 'SkewRestorationClock.Strip.m6_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.m6_terminal

/-- info: 'SkewRestorationClock.Strip.n20_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.n20_terminal

/-- info: 'SkewRestorationClock.Strip.terminal_of_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.terminal_of_setting

-- Strip.WordsWindows
/-- info: 'SkewRestorationClock.Strip.initialCap_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.initialCap_strip

-- Windows.AssemblyConcrete
/-- info: 'SkewRestorationClock.Windows.windowsBlocks_of_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.windowsBlocks_of_concrete

-- Windows.BordersLocal
/-- info: 'SkewRestorationClock.Windows.border_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.border_identity

-- Windows.BordersMates
/-- info: 'SkewRestorationClock.Windows.mates_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.mates_match

-- Windows.BordersWinB20
/-- info: 'SkewRestorationClock.Windows.b20_headLayout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.b20_headLayout

-- Windows.BordersWinB20Flags
/-- info: 'SkewRestorationClock.Windows.b20_incl_unique_of_endFlags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.b20_incl_unique_of_endFlags

-- Windows.BordersWinCellCut
/-- info: 'SkewRestorationClock.Windows.cell_component_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.cell_component_heights

/-- info: 'SkewRestorationClock.Windows.cell_heights_of_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.cell_heights_of_schur_eq

-- Windows.BordersWinCellSchur
/-- info: 'SkewRestorationClock.Windows.cellSchur_mate_comp_eq_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.cellSchur_mate_comp_eq_E

/-- info: 'SkewRestorationClock.Windows.inners_translate_of_windows_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.inners_translate_of_windows_zero

-- Windows.BordersWinClause3
/-- info: 'SkewRestorationClock.Windows.inners_translate_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.inners_translate_of_windows

-- Windows.BordersWinClosing
/-- info: 'SkewRestorationClock.Windows.lem_windows_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.lem_windows_chart_source

/-- info: 'SkewRestorationClock.Windows.lem_windows_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.lem_windows_prime

/-- info: 'SkewRestorationClock.Windows.lem_windows_prime_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.lem_windows_prime_rows

-- Windows.BordersWinClosingL2
/-- info: 'SkewRestorationClock.Windows.l2_coveredHeadAtP_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.l2_coveredHeadAtP_of_chart

/-- info: 'SkewRestorationClock.Windows.l2_lem_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.l2_lem_windows

/-- info: 'SkewRestorationClock.Windows.l2_lem_windows_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.l2_lem_windows_prime

-- Windows.BordersWinClosingThin
/-- info: 'SkewRestorationClock.Windows.thin_coveredHeadAtP_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.thin_coveredHeadAtP_one

/-- info: 'SkewRestorationClock.Windows.thin_lem_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.thin_lem_windows

-- Windows.BordersWinCompBounds
/-- info: 'SkewRestorationClock.Windows.exists_proper_composite_comp'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.exists_proper_composite_comp'

/-- info: 'SkewRestorationClock.Windows.posComp_bounds_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.posComp_bounds_composite

-- Windows.BordersWinComposite
/-- info: 'SkewRestorationClock.Windows.Setting.windows_of_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.Setting.windows_of_composite

/-- info: 'SkewRestorationClock.Windows.isCut_pair_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.isCut_pair_composite

-- Windows.BordersWinCoveredGeneric
/-- info: 'SkewRestorationClock.Windows.card_comp_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.card_comp_lt

/-- info: 'SkewRestorationClock.Windows.coveredHeadAtP_of_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.coveredHeadAtP_of_setting

-- Windows.BordersWinCuts
/-- info: 'SkewRestorationClock.Windows.Setting.parentCuts_of_bal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.Setting.parentCuts_of_bal

-- Windows.BordersWinEnds
/-- info: 'SkewRestorationClock.Windows.border_ends_idx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.border_ends_idx

-- Windows.BordersWinEnterSpanning
/-- info: 'SkewRestorationClock.Ribbon.enterDeviationLower_of_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.enterDeviationLower_of_spanning

-- Windows.BordersWinFinal
/-- info: 'SkewRestorationClock.Windows.Setting.concreteBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.Setting.concreteBlocks

/-- info: 'SkewRestorationClock.Windows.Setting.windows_of_parentCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.Setting.windows_of_parentCuts

-- Windows.BordersWinHeadLayoutG
/-- info: 'SkewRestorationClock.Ribbon.headLayoutG_of_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.headLayoutG_of_covered

-- Windows.BordersWinIH
/-- info: 'SkewRestorationClock.Windows.coveredHeadAtP_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.coveredHeadAtP_of_chart

/-- info: 'SkewRestorationClock.Windows.coveredHeadAtP_of_chart_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.coveredHeadAtP_of_chart_one

/-- info: 'SkewRestorationClock.Windows.hIH_of_thmPitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.hIH_of_thmPitch

/-- info: 'SkewRestorationClock.Windows.lem_windows_of_thmPitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.lem_windows_of_thmPitch

-- Windows.BordersWinL2CoveredP
/-- info: 'SkewRestorationClock.Windows.l2_coveredHeadsP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.l2_coveredHeadsP

-- Windows.BordersWinL2Pitch
/-- info: 'SkewRestorationClock.Windows.l2_coveredHeads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.l2_coveredHeads

-- Windows.BordersWinLayoutCuts
/-- info: 'SkewRestorationClock.Probes.readingLayout_of_cuts_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.readingLayout_of_cuts_pack

/-- info: 'SkewRestorationClock.Probes.rowsOK_of_cuts_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.rowsOK_of_cuts_pack

-- Windows.BordersWinLayoutCutsWitness
/-- info: 'SkewRestorationClock.Probes.nl_readingLayout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.nl_readingLayout

-- Windows.BordersWinNativeComposite
/-- info: 'SkewRestorationClock.Windows.spanning_neutral_of_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.spanning_neutral_of_composite

-- Windows.BordersWinParentCuts
/-- info: 'SkewRestorationClock.Windows.Setting.windows_of_isCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.Setting.windows_of_isCut

-- Windows.BordersWinPhase
/-- info: 'SkewRestorationClock.Windows.Setting.opensOnGridClosesAtPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.Setting.opensOnGridClosesAtPhase

-- Windows.BordersWinProperRestriction
/-- info: 'SkewRestorationClock.Windows.exists_proper_composite_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.exists_proper_composite_comp

-- Windows.BordersWinRunEnds
/-- info: 'SkewRestorationClock.Windows.isCut_after_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.isCut_after_comp

/-- info: 'SkewRestorationClock.Windows.isCut_before_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.isCut_before_comp

/-- info: 'SkewRestorationClock.Windows.mateRunEndBlocks_of_comps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.mateRunEndBlocks_of_comps

/-- info: 'SkewRestorationClock.Windows.mateRunEndBlocks_of_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.mateRunEndBlocks_of_words

-- Windows.BordersWinSchurPos
/-- info: 'SkewRestorationClock.Windows.cellSchur_comp_occ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.cellSchur_comp_occ_eq

-- Windows.BordersWinSeamFlags
/-- info: 'SkewRestorationClock.Windows.profile_words_port' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.profile_words_port

/-- info: 'SkewRestorationClock.Windows.windowFlags_iff_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.windowFlags_iff_words

-- Windows.BordersWinSettingLH
/-- info: 'SkewRestorationClock.Windows.hsw_of_largeHeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.hsw_of_largeHeights

/-- info: 'SkewRestorationClock.Windows.setting_of_component_of_largeHeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.setting_of_component_of_largeHeights

-- Windows.BordersWinSrc
/-- info: 'SkewRestorationClock.Windows.Setting.chainSource_of_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.Setting.chainSource_of_ends

/-- info: 'SkewRestorationClock.Windows.Setting.windows_of_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.Setting.windows_of_ends

-- Windows.BordersWinStripEnds
/-- info: 'SkewRestorationClock.Windows.Setting.windows_of_composite_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.Setting.windows_of_composite_strips

-- Windows.BordersWinStripEndsComposite
/-- info: 'SkewRestorationClock.Windows.diagU_compose_below_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.diagU_compose_below_p

-- Windows.BordersWinThinMate
/-- info: 'SkewRestorationClock.Windows.corner_pair_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.corner_pair_of_cuts

/-- info: 'SkewRestorationClock.Windows.thinParent_mate_span_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.thinParent_mate_span_head

/-- info: 'SkewRestorationClock.Windows.thinParent_nonribbonThinLower_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.thinParent_nonribbonThinLower_chart

-- Windows.BordersWinThinPorts
/-- info: 'SkewRestorationClock.Windows.thin_corner_of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.thin_corner_of_model

-- Windows.BordersWinThinUniversal
/-- info: 'SkewRestorationClock.Windows.thinLower_V_pairMark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.thinLower_V_pairMark

/-- info: 'SkewRestorationClock.Windows.thinLower_of_either_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.thinLower_of_either_corner

-- Windows.BordersWinTrailingIff
/-- info: 'SkewRestorationClock.Windows.hK_iff_private_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.hK_iff_private_words

-- Words.AdmitConverse
/-- info: 'SkewRestorationClock.Words.chart_inner_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Words.chart_inner_slots

-- Words.AdmitTest
/-- info: 'SkewRestorationClock.Words.admit_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Words.admit_test

-- Words.Chart
/-- info: 'SkewRestorationClock.Words.chart_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Words.chart_facts

-- Words.PropTwoSlots
/-- info: 'SkewRestorationClock.Words.prop_two_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Words.prop_two_slots

-- Cell.CrossCell
/-- info: 'SkewRestorationClock.Cell.cell_crossZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cell_crossZero
/-- info: 'SkewRestorationClock.Cell.cellCross_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cellCross_plain
/-- info: 'SkewRestorationClock.Cell.cellCross_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cellCross_turn

-- Cell.CrossFree
/-- info: 'SkewRestorationClock.Cell.isCut_end_of_forward_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.isCut_end_of_forward_zero
/-- info: 'SkewRestorationClock.Cell.freeHeadCuts_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeHeadCuts_of_cells
/-- info: 'SkewRestorationClock.Cell.noSmallCrossing_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.noSmallCrossing_of_cells

-- Cell.CrossSetting
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_chart_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_chart_cross

-- Cell.CrossB20
/-- info: 'SkewRestorationClock.Cell.b20Cell_windowsAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20Cell_windowsAgree
/-- info: 'SkewRestorationClock.Cell.b20Mate_cells_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20Mate_cells_unique
/-- info: 'SkewRestorationClock.Cell.compProfile_flags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.compProfile_flags_iff
/-- info: 'SkewRestorationClock.Cell.b20_Kwin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_Kwin
/-- info: 'SkewRestorationClock.Cell.b20_freeHeadCuts_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_freeHeadCuts_of_cells

-- Cell.TwoStartsSrcPos
/-- info: 'SkewRestorationClock.Cell.edV_row_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.edV_row_shift
/-- info: 'SkewRestorationClock.Cell.inKe_dv_edV_sum_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.inKe_dv_edV_sum_of_rows

-- Cell.TwoStartsFromSource
/-- info: 'SkewRestorationClock.Cell.lowFree_headA_board' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lowFree_headA_board
/-- info: 'SkewRestorationClock.Cell.lowFree_rho_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lowFree_rho_cell
/-- info: 'SkewRestorationClock.Cell.startVariation_of_cells_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.startVariation_of_cells_source
/-- info: 'SkewRestorationClock.Cell.lem_two_starts_of_cells_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_two_starts_of_cells_source

-- Cell.TwoStartsChart
/-- info: 'SkewRestorationClock.Cell.chart_source_rows_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.chart_source_rows_initial
/-- info: 'SkewRestorationClock.Cell.chart_source_cut_w1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.chart_source_cut_w1
/-- info: 'SkewRestorationClock.Cell.lem_two_starts_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_two_starts_chart
/-- info: 'SkewRestorationClock.Cell.lem_two_starts_chart_mate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_two_starts_chart_mate

-- Cell.TwoStartsWindow
/-- info: 'SkewRestorationClock.Cell.cell_first_head_eq_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cell_first_head_eq_window

-- Cell.TwoStartsChartInst
/-- info: 'SkewRestorationClock.Strip.tsChartB_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsChartB_proper
/-- info: 'SkewRestorationClock.Strip.tsB_chartOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsB_chartOf
/-- info: 'SkewRestorationClock.Strip.tsA_two_starts_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsA_two_starts_chart

-- Cell.PairedChartSource
/-- info: 'SkewRestorationClock.Cell.paired_cell_of_composite_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.paired_cell_of_composite_translate
/-- info: 'SkewRestorationClock.Cell.paired_cell_of_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.paired_cell_of_chart_source

-- Cell.PairedChartSourceInst
/-- info: 'SkewRestorationClock.Cell.pairCell_paired_of_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.pairCell_paired_of_translate

-- Cell.TwoStartsKBoard
/-- info: 'SkewRestorationClock.Cell.castBoard_padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.castBoard_padded
/-- info: 'SkewRestorationClock.Cell.child_eq_board' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.child_eq_board

-- Cell.TwoStartsKFlags
/-- info: 'SkewRestorationClock.Cell.fin_flag_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.fin_flag_left
/-- info: 'SkewRestorationClock.Cell.fin_flag_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.fin_flag_right
/-- info: 'SkewRestorationClock.Cell.turn_flag_iff_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.turn_flag_iff_right
/-- info: 'SkewRestorationClock.Cell.turn_flag_iff_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.turn_flag_iff_left
/-- info: 'SkewRestorationClock.Cell.blk_antiT_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.blk_antiT_window

-- Cell.TwoStartsKEnd
/-- info: 'SkewRestorationClock.Cell.headT_eq_adj_headA_antiT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.headT_eq_adj_headA_antiT
/-- info: 'SkewRestorationClock.Cell.endHeads_of_boards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.endHeads_of_boards

-- Cell.TwoStartsPaperAux
/-- info: 'SkewRestorationClock.Cell.window_flags_of_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.window_flags_of_words
/-- info: 'SkewRestorationClock.Cell.comp_window_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.comp_window_flags
/-- info: 'SkewRestorationClock.Cell.boardW_common_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.boardW_common_coeff
/-- info: 'SkewRestorationClock.Cell.chart_source_cuts_wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.chart_source_cuts_wp

-- Cell.TwoStartsPaper
/-- info: 'SkewRestorationClock.Cell.lem_two_starts_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_two_starts_paper

-- Cell.TwoStartsPaperInst
/-- info: 'SkewRestorationClock.Strip.tsCol_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsCol_cuts
/-- info: 'SkewRestorationClock.Strip.tsA_two_starts_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.tsA_two_starts_paper

-- Cell.FreeStopLargest
/-- info: 'SkewRestorationClock.Cell.bare_row0_zero_of_noSig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.bare_row0_zero_of_noSig
/-- info: 'SkewRestorationClock.Cell.firstRowSigAt_of_largestOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstRowSigAt_of_largestOnce

-- Cell.FreeStopCorner
/-- info: 'SkewRestorationClock.Cell.projOp_last_col_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.projOp_last_col_zero
/-- info: 'SkewRestorationClock.Cell.terminal_corner_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.terminal_corner_zero
/-- info: 'SkewRestorationClock.Cell.terminal_corner_zero_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.terminal_corner_zero_turn

-- Cell.FreeStopIni
/-- info: 'SkewRestorationClock.Cell.hini_of_window_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hini_of_window_words

-- Cell.FreeStopPaper
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_paper

-- Cell.EdgeRows
/-- info: 'SkewRestorationClock.Cell.edge_block_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.edge_block_row

-- Cell.EdgeRowsBoards
/-- info: 'SkewRestorationClock.Cell.edge_block_alg_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.edge_block_alg_row
/-- info: 'SkewRestorationClock.Cell.edge_sum_common_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.edge_sum_common_row
/-- info: 'SkewRestorationClock.Cell.rowEq_of_monomials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.rowEq_of_monomials
/-- info: 'SkewRestorationClock.Cell.edge_sum_all_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.edge_sum_all_row
/-- info: 'SkewRestorationClock.Cell.free_edge_of_boards_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.free_edge_of_boards_row

-- Cell.FreeStopRows
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_boards_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_boards_row
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_of_boards_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_of_boards_row

-- Cell.FreeStopDataRow
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_data_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_data_start

-- Cell.FreeStopStart
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_boards_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_boards_start
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_of_boards_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_of_boards_start

-- Cell.FreeStopFamStart
/-- info: 'SkewRestorationClock.Cell.edgeCutSets3W_of_free_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.edgeCutSets3W_of_free_start
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_of_families_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_of_families_start

-- Cell.FreeStopChartStart
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_chart_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_chart_start

-- Cell.FreeStopChartHeightsStart
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_chart_heights_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_chart_heights_start

-- Cell.FreeStopB20K1
/-- info: 'SkewRestorationClock.Cell.b20_largestOnceAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_largestOnceAt

-- Cell.FreeStopB20K1Inst
/-- info: 'SkewRestorationClock.Cell.b20_free_stop_paper_k1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_free_stop_paper_k1

-- Cell.NoLaterRowsSource
/-- info: 'SkewRestorationClock.Cell.composite_noLaterRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.composite_noLaterRows
/-- info: 'SkewRestorationClock.Cell.chart_source_noLaterRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.chart_source_noLaterRows

-- Cell.NoLaterRowsMate
/-- info: 'SkewRestorationClock.Cell.noLaterRows_of_unit_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.noLaterRows_of_unit_agree
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_chart_start_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_chart_start_grid

-- Cell.FreeStopStartData
/-- info: 'SkewRestorationClock.Cell.hsrc_hm_at_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hsrc_hm_at_window

-- Cell.FreeStopStartFinal
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_chart_start_calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_chart_start_calibrated
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_chart_heights_start_calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_chart_heights_start_calibrated

-- Cell.UnitGridGlue
/-- info: 'SkewRestorationClock.Cell.unit_agree_of_gridded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.unit_agree_of_gridded

-- Cell.FreeStopStartCell
/-- info: 'SkewRestorationClock.Cell.start_block_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.start_block_initial
/-- info: 'SkewRestorationClock.Cell.devOf_eq_zero_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.devOf_eq_zero_of_rows
/-- info: 'SkewRestorationClock.Cell.devOf_eq_zero_of_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.devOf_eq_zero_of_add
/-- info: 'SkewRestorationClock.Cell.plain_rows_of_turned_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.plain_rows_of_turned_rows
/-- info: 'SkewRestorationClock.Cell.stop_of_start_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.stop_of_start_plain
/-- info: 'SkewRestorationClock.Cell.stop_of_start_turned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.stop_of_start_turned

-- Cell.FreeStopPaperStart
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_paper_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_paper_start

-- Cell.NoLaterRowsCell
/-- info: 'SkewRestorationClock.Cell.noLaterRows_of_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.noLaterRows_of_cut
/-- info: 'SkewRestorationClock.Cell.bigP_row_eq_properP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.bigP_row_eq_properP
/-- info: 'SkewRestorationClock.Cell.noLaterRows_of_cell_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.noLaterRows_of_cell_start

-- Cell.CellStartOfComp
/-- info: 'SkewRestorationClock.Cell.cuts_of_posComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cuts_of_posComp
/-- info: 'SkewRestorationClock.Cell.cellStartY_of_posComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cellStartY_of_posComp
/-- info: 'SkewRestorationClock.Cell.cellStartY_turn_of_posComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cellStartY_turn_of_posComp
/-- info: 'SkewRestorationClock.Cell.noLaterRows_of_cellStartY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.noLaterRows_of_cellStartY

-- Cell.FreeStopPaperCells
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_paper_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_paper_cells

-- Cell.FreeStopB20K2Inst
/-- info: 'SkewRestorationClock.Cell.b20_free_stop_paper_k2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_free_stop_paper_k2

-- Cell.FreeStopSetting
/-- info: 'SkewRestorationClock.Cell.cover_plain_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cover_plain_start
/-- info: 'SkewRestorationClock.Cell.cover_turn_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cover_turn_end
/-- info: 'SkewRestorationClock.Cell.free_before_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.free_before_start
/-- info: 'SkewRestorationClock.Cell.not_cover_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.not_cover_zero
/-- info: 'SkewRestorationClock.Cell.not_cover_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.not_cover_top
/-- info: 'SkewRestorationClock.Cell.mate_cuts_wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.mate_cuts_wp
/-- info: 'SkewRestorationClock.Cell.comp_flags_of_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.comp_flags_of_setting
/-- info: 'SkewRestorationClock.Cell.largeComp_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.largeComp_cell

-- Cell.FreeStopPaperCov
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_paper_cov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_paper_cov

-- Cell.FreeStopSetting
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_on_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_on_chart_source

-- Cell.FreeStopHp
/-- info: 'SkewRestorationClock.Cell.hp_of_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hp_of_component

-- Cell.FreeStopSettingHp
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_chart_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_chart_setting

-- Cell.FreeStopSettingSmall
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_chart_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_chart_small

-- Cell.FreeStopFreeFirst
/-- info: 'SkewRestorationClock.Cell.boardW_cast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.boardW_cast_eq
/-- info: 'SkewRestorationClock.Cell.hfree_of_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hfree_of_setting

-- Cell.FreeStopChartFF
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_chart_ff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_chart_ff

-- Cell.FreeStopFreeFirstClosed
/-- info: 'SkewRestorationClock.Cell.hfree_of_setting_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hfree_of_setting_closed

-- Cell.FreeStopChartClosed
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_chart_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_chart_closed

-- Cell.FreeStopChartFinal
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_chart_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_chart_final

-- Cell.FreeStopB20Final
/-- info: 'SkewRestorationClock.Cell.b20_free_stop_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_free_stop_final

-- Cell.AdmCellStop
/-- info: 'SkewRestorationClock.Cell.stopAt_of_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.stopAt_of_starts

-- Cell.AdmCellSetup
/-- info: 'SkewRestorationClock.Cell.cellStart_of_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cellStart_of_setting

-- Cell.AdmCellFacts
/-- info: 'SkewRestorationClock.Cell.cellSetting_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cellSetting_facts

-- Cell.AdmCellStopBranch
/-- info: 'SkewRestorationClock.Cell.enterData_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.enterData_cast
/-- info: 'SkewRestorationClock.Cell.firstRowStop_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstRowStop_of_cell

-- Cell.AdmCellMain
/-- info: 'SkewRestorationClock.Cell.words_of_WA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.words_of_WA
/-- info: 'SkewRestorationClock.Cell.prop_admission_two_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_two_free

-- Cell.AdmCellAll
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell

-- Cell.AdmCellSpan
/-- info: 'SkewRestorationClock.Cell.incl_of_corner_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.incl_of_corner_cell

-- Cell.AdmCellAllOff
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_off

-- Cell.B20StopBranch
/-- info: 'SkewRestorationClock.Cell.b20_startCountsOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_startCountsOff
/-- info: 'SkewRestorationClock.Cell.b20_stop_branch_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_stop_branch_inputs
/-- info: 'SkewRestorationClock.Cell.b20_hStop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_hStop

-- Cell.AdmCellFinal
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_final

-- Cell.OneStartHopp
/-- info: 'SkewRestorationClock.Cell.hopp_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hopp_chart_source
/-- info: 'SkewRestorationClock.Cell.blk_bigP_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.blk_bigP_congr

-- Cell.OneStartPaper
/-- info: 'SkewRestorationClock.Cell.lem_one_start_plus_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_one_start_plus_paper

-- Cell.OneStartPaperTurn
/-- info: 'SkewRestorationClock.Cell.lem_one_start_turn_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_one_start_turn_paper

-- Cell.AdmCellFree
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_free

-- Cell.AdmCellLargest
/-- info: 'SkewRestorationClock.Cell.largestOnceAt_of_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.largestOnceAt_of_src

-- Cell.AdmCellCorners
/-- info: 'SkewRestorationClock.Cell.mateCorners_zero_of_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.mateCorners_zero_of_src

-- Cell.AdmCellReduced
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_reduced

-- Cell.AdmCellEitherReduced
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_one_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_one_free
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_turn_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_turn_reduced
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_either_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_either_reduced

-- Cell.AdmCellEitherCases
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_cases
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_turn_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_turn_cases
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_either_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_either_cases

-- Cell.AdmCellEitherSplit
/-- info: 'SkewRestorationClock.Cell.prop_admission_two_free_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_two_free_split
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_split
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_turn_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_turn_split
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_either_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_either_split

-- Cell.AdmCellEitherBorder
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_either_border' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_either_border

-- Cell.AdmCellEitherUnit
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_unit
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_turn_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_turn_unit
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_either_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_either_unit

-- Cell.AdmCellEitherLast
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_last
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_turn_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_turn_last
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_either_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_either_last

-- Cell.AdmCellEitherClosed
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_closed
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_turn_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_turn_closed
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_either_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_either_closed

-- Cell.AdmCellEitherFinal
/-- info: 'SkewRestorationClock.Cell.bareCorners_zero_of_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.bareCorners_zero_of_src
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_open
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_turn_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_turn_open
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_either_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_either_final

-- Cell.AdmCellN20bFinal
/-- info: 'SkewRestorationClock.Cell.b20_prop_admission_cell_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_prop_admission_cell_final

-- Cell.PropAdmissionOfFinal
/-- info: 'SkewRestorationClock.Cell.compWindows_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.compWindows_of_chart
/-- info: 'SkewRestorationClock.Cell.kwin_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.kwin_of_windows
/-- info: 'SkewRestorationClock.Cell.earliest_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.earliest_start
/-- info: 'SkewRestorationClock.Cell.heightB_congr_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.heightB_congr_words
/-- info: 'SkewRestorationClock.Cell.propAdmission_of_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.propAdmission_of_final

-- Cell.PropAdmissionEither
/-- info: 'SkewRestorationClock.Cell.b20_rotate_words_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_rotate_words_ne
/-- info: 'SkewRestorationClock.Cell.admits_comp_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admits_comp_of_chart
/-- info: 'SkewRestorationClock.Cell.propAdmission_of_final_either' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.propAdmission_of_final_either

-- Cell.PropAdmissionNoRow
/-- info: 'SkewRestorationClock.Cell.admits_row_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admits_row_cell
/-- info: 'SkewRestorationClock.Cell.propAdmission_of_final_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.propAdmission_of_final_rows

-- Cell.PropAdmissionInd
/-- info: 'SkewRestorationClock.Cell.wordsFL_of_windowsAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.wordsFL_of_windowsAgree
/-- info: 'SkewRestorationClock.Cell.wordsEither_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.wordsEither_of_windows
/-- info: 'SkewRestorationClock.Cell.propAdmission_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.propAdmission_at
/-- info: 'SkewRestorationClock.Cell.propAdmission_of_markChoice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.propAdmission_of_markChoice
/-- info: 'SkewRestorationClock.Cell.propAdmissionInd_of_markChoiceInd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.propAdmissionInd_of_markChoiceInd
/-- info: 'SkewRestorationClock.Cell.nonribbonPrivate_of_propAdmissionInd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.nonribbonPrivate_of_propAdmissionInd

-- Cell.MateMarkChoiceOfInner
/-- info: 'SkewRestorationClock.Cell.windowsChoice_of_chart_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.windowsChoice_of_chart_inner
/-- info: 'SkewRestorationClock.Cell.mateMarkChoice_of_innerChoice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.mateMarkChoice_of_innerChoice
/-- info: 'SkewRestorationClock.Cell.mateMarkChoiceInd_of_innerChoiceInd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.mateMarkChoiceInd_of_innerChoiceInd
/-- info: 'SkewRestorationClock.Cell.propAdmissionInd_of_innerChoiceInd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.propAdmissionInd_of_innerChoiceInd

-- Cell.HsrcOffRow
/-- info: 'SkewRestorationClock.Cell.hsrc_of_data_offRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hsrc_of_data_offRow

-- Cell.HiniEither
/-- info: 'SkewRestorationClock.Cell.hini_either' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hini_either

-- Cell.TiedNrSel
/-- info: 'SkewRestorationClock.Cell.lead_sel_eq_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lead_sel_eq_loc
/-- info: 'SkewRestorationClock.Cell.hsrcSel_of_neutral_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hsrcSel_of_neutral_loc
/-- info: 'SkewRestorationClock.Cell.middle_sel_eq_head_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.middle_sel_eq_head_loc
/-- info: 'SkewRestorationClock.Cell.winSel_rev_stat_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.winSel_rev_stat_loc

-- Cell.TiedNrCore
/-- info: 'SkewRestorationClock.Cell.middle_sel_eq_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.middle_sel_eq_loc
/-- info: 'SkewRestorationClock.Cell.cross_of_signature_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cross_of_signature_loc
/-- info: 'SkewRestorationClock.Cell.tied_hend_words_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.tied_hend_words_loc
/-- info: 'SkewRestorationClock.Cell.tied_mid_words_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.tied_mid_words_loc
/-- info: 'SkewRestorationClock.Cell.firstHeadBetween_tied_words_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstHeadBetween_tied_words_loc

-- Cell.TiedNrIncl
/-- info: 'SkewRestorationClock.Cell.incl_of_zones' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.incl_of_zones
/-- info: 'SkewRestorationClock.Cell.incl_tied_words_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.incl_tied_words_loc

-- Cell.TiedNrChart
/-- info: 'SkewRestorationClock.Operators.tied_ends_full_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.tied_ends_full_loc
/-- info: 'SkewRestorationClock.Cell.tied_trailing_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.tied_trailing_heights
/-- info: 'SkewRestorationClock.Cell.tiedWordsLoc_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.tiedWordsLoc_of_chart

-- Cell.TiedNrSig
/-- info: 'SkewRestorationClock.Cell.readSig_of_sourceTied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.readSig_of_sourceTied

-- Cell.TiedNrMain
/-- info: 'SkewRestorationClock.Cell.incl_tied_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.incl_tied_chart

-- Cell.TiedNrCell
/-- info: 'SkewRestorationClock.Cell.blk_corner_antiT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.blk_corner_antiT
/-- info: 'SkewRestorationClock.Cell.tiedIncl_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.tiedIncl_of_cell

-- Cell.TiedNrFinal
/-- info: 'SkewRestorationClock.Cell.prop_admission_two_free_tied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_two_free_tied

-- Cell.TiedNrCell
/-- info: 'SkewRestorationClock.Cell.tiedIncl_spanning_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.tiedIncl_spanning_of_cell

-- Cell.SpanNrCell
/-- info: 'SkewRestorationClock.Cell.mate_corner_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.mate_corner_dichotomy
/-- info: 'SkewRestorationClock.Cell.hSpan_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hSpan_of_cell

-- Cell.RotNrSetting
/-- info: 'SkewRestorationClock.Cell.admitsLegalMark_of_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.admitsLegalMark_of_rotate

-- Cell.RotNrFinal
/-- info: 'SkewRestorationClock.Cell.rot_hspan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.rot_hspan

-- Cell.RotNrSetting
/-- info: 'SkewRestorationClock.Cell.rot_hcells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.rot_hcells
/-- info: 'SkewRestorationClock.Cell.rot_hKwin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.rot_hKwin
/-- info: 'SkewRestorationClock.Cell.largeComp_rotate_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.largeComp_rotate_conv
/-- info: 'SkewRestorationClock.Cell.rot_hearlyP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.rot_hearlyP
/-- info: 'SkewRestorationClock.Cell.rot_hearlyT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.rot_hearlyT
/-- info: 'SkewRestorationClock.Cell.rot_hattain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.rot_hattain
/-- info: 'SkewRestorationClock.Cell.wordX_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.wordX_rot
/-- info: 'SkewRestorationClock.Cell.wordY_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.wordY_rot
/-- info: 'SkewRestorationClock.Cell.rot_hwF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.rot_hwF
/-- info: 'SkewRestorationClock.Cell.rot_hwL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.rot_hwL
/-- info: 'SkewRestorationClock.Cell.rot_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.rot_cuts
/-- info: 'SkewRestorationClock.Cell.windowsAgree_translate_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.windowsAgree_translate_both
/-- info: 'SkewRestorationClock.Cell.rot_WA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.rot_WA
/-- info: 'SkewRestorationClock.Cell.mem_profRows_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.mem_profRows_rotate
/-- info: 'SkewRestorationClock.Cell.mem_profCols_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.mem_profCols_rotate

-- Cell.RotNrFinal
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_turn

-- Cell.RotNrEither
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_one
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_either' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_either

-- Cell.ExtNrCell
/-- info: 'SkewRestorationClock.Grid.windowsAgree_translate_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.windowsAgree_translate_left
/-- info: 'SkewRestorationClock.Grid.exists_mark_of_admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_mark_of_admits
/-- info: 'SkewRestorationClock.Grid.lem_extension_chart_source_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_extension_chart_source_cell

-- Cell.UniqPoleOff
/-- info: 'SkewRestorationClock.Cell.diag_zero_of_counts_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.diag_zero_of_counts_off
/-- info: 'SkewRestorationClock.Cell.uniqueEndDiag_of_counts_pole_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.uniqueEndDiag_of_counts_pole_off

-- Cell.UniqSourceOff
/-- info: 'SkewRestorationClock.Cell.initial_start_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.initial_start_zero
/-- info: 'SkewRestorationClock.Cell.startCounts_plus_no_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.startCounts_plus_no_start
/-- info: 'SkewRestorationClock.Cell.startCounts_turned_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.startCounts_turned_start
/-- info: 'SkewRestorationClock.Cell.startCountsOff_of_startCounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.startCountsOff_of_startCounts
/-- info: 'SkewRestorationClock.Cell.uniqueEndDiag_of_source_once_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.uniqueEndDiag_of_source_once_off

-- Cell.UniqAdmOff
/-- info: 'SkewRestorationClock.Cell.firstRowStop_of_data_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstRowStop_of_data_diag
/-- info: 'SkewRestorationClock.Cell.firstRowStop_of_cell_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstRowStop_of_cell_off
/-- info: 'SkewRestorationClock.Cell.prop_admission_two_free_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_two_free_off

-- Cell.UniqStartsOff
/-- info: 'SkewRestorationClock.Cell.initial_shape_of_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.initial_shape_of_caps
/-- info: 'SkewRestorationClock.Cell.startsOff_of_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.startsOff_of_caps

-- Cell.UniqSrcCaps
/-- info: 'SkewRestorationClock.Operators.source_caps_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.source_caps_of_cuts

-- Cell.UniqCellIni
/-- info: 'SkewRestorationClock.Cell.initial_starts_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.initial_starts_eq

-- Cell.UniqCellCounts
/-- info: 'SkewRestorationClock.Cell.gauged_vanishing_of_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.gauged_vanishing_of_enter
/-- info: 'SkewRestorationClock.Cell.startCountsOff_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.startCountsOff_of_cell

-- Cell.UniqAdmDerived
/-- info: 'SkewRestorationClock.Cell.firstRowStop_of_cell_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstRowStop_of_cell_derived
/-- info: 'SkewRestorationClock.Cell.prop_admission_two_free_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_two_free_derived

-- Cell.UniqCellCountsB20
/-- info: 'SkewRestorationClock.Cell.b20_startCountsOff_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_startCountsOff_cell

-- Cell.UniqLargestOnce
/-- info: 'SkewRestorationClock.Cell.isCut_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.isCut_transfer
/-- info: 'SkewRestorationClock.Cell.readSig_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.readSig_transfer
/-- info: 'SkewRestorationClock.Cell.largestOnceAt_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.largestOnceAt_transfer

-- Cell.UniqLargestCell
/-- info: 'SkewRestorationClock.Cell.hlo_of_neutral_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hlo_of_neutral_heads

-- Cell.UniqAdmFinal
/-- info: 'SkewRestorationClock.Cell.firstRowStop_of_cell_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstRowStop_of_cell_final
/-- info: 'SkewRestorationClock.Cell.prop_admission_two_free_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_two_free_final

-- Cell.UniqSpanStopCov
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_paper_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_paper_stop

-- Cell.UniqSpanStop
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_at_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_at_spanning

-- Cell.UniqSpanStopAt
/-- info: 'SkewRestorationClock.Cell.stopAt_of_spanning_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.stopAt_of_spanning_cell

-- Cell.UniqAdmSpanning
/-- info: 'SkewRestorationClock.Cell.firstRowStop_of_cell_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.firstRowStop_of_cell_spanning

-- Cell.UniqAdmCases
/-- info: 'SkewRestorationClock.Cell.prop_admission_two_free_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_two_free_cases

-- Cell.UniqUnitCaps
/-- info: 'SkewRestorationClock.Operators.capStarts_unit_of_chart_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.capStarts_unit_of_chart_loc

-- Cell.UniqUnitSrc
/-- info: 'SkewRestorationClock.Operators.source_caps_unit_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.source_caps_unit_of_cuts

-- Cell.UniqUnitStarts
/-- info: 'SkewRestorationClock.Cell.unit_iff_of_gauged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.unit_iff_of_gauged
/-- info: 'SkewRestorationClock.Cell.initial_shape_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.initial_shape_unit
/-- info: 'SkewRestorationClock.Cell.unitStartsOff_of_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.unitStartsOff_of_caps

-- Cell.UniqUnitCell
/-- info: 'SkewRestorationClock.Cell.gauged_diag_zero_of_unit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.gauged_diag_zero_of_unit_iff
/-- info: 'SkewRestorationClock.Cell.uniqueEndDiag_unit_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.uniqueEndDiag_unit_of_cell

-- Cell.UniqUnitRunCov
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_paper_cov0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_paper_cov0
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_on_chart_source0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_on_chart_source0

-- Cell.UniqUnitRun
/-- info: 'SkewRestorationClock.Cell.unit_run_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.unit_run_of_cell

-- Cell.UniqUnitFinal
/-- info: 'SkewRestorationClock.Cell.uniqueEndDiag_unit_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.uniqueEndDiag_unit_final

-- Cell.UniqAdjLast
/-- info: 'SkewRestorationClock.Operators.lastCol_adj_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lastCol_adj_formula
/-- info: 'SkewRestorationClock.Operators.lastCol_adj_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lastCol_adj_zero
/-- info: 'SkewRestorationClock.Operators.lastCol_adj_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.lastCol_adj_below

-- Cell.UniqTermRows
/-- info: 'SkewRestorationClock.Operators.source_terminal_rows_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.source_terminal_rows_vanish

-- Cell.UniqLastCol
/-- info: 'SkewRestorationClock.Cell.hlastCol_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hlastCol_of_cell

-- Cell.UniqBefore
/-- info: 'SkewRestorationClock.Cell.freeEnterData_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeEnterData_of_chart
/-- info: 'SkewRestorationClock.Cell.source_corners_zero_of_mate_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_corners_zero_of_mate_cell
/-- info: 'SkewRestorationClock.Cell.stopCases_of_mate_corners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.stopCases_of_mate_corners

-- Cell.UniqBeforeRows
/-- info: 'SkewRestorationClock.Cell.source_blocks_neutral_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_blocks_neutral_of_cell
/-- info: 'SkewRestorationClock.Cell.mate_rows_zero_before_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.mate_rows_zero_before_stop
/-- info: 'SkewRestorationClock.Cell.mate_rows_agree_before_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.mate_rows_agree_before_stop

-- Cell.UniqUnitSpanCov
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_paper_stop0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_paper_stop0

-- Cell.UniqUnitSpanStop
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_at_spanning0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_at_spanning0

-- Cell.UniqUnitSpanRun
/-- info: 'SkewRestorationClock.Cell.unit_run_of_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.unit_run_of_spanning

-- Cell.UniqUnitFinalSpan
/-- info: 'SkewRestorationClock.Cell.uniqueEndDiag_unit_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.uniqueEndDiag_unit_spanning

-- Cell.UniqUnitClosed
/-- info: 'SkewRestorationClock.Cell.uniqueEndDiag_unit_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.uniqueEndDiag_unit_closed

-- Cell.UniqStopRot
/-- info: 'SkewRestorationClock.Cell.blk_rot_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.blk_rot_plain
/-- info: 'SkewRestorationClock.Cell.blk_rot_turned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.blk_rot_turned
/-- info: 'SkewRestorationClock.Cell.corner_rot_mate_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.corner_rot_mate_plain
/-- info: 'SkewRestorationClock.Cell.corner_rot_mate_turned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.corner_rot_mate_turned
/-- info: 'SkewRestorationClock.Cell.stopCases_either' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.stopCases_either

-- Cell.AdmCellN20bClosed
/-- info: 'SkewRestorationClock.Cell.b20_prop_admission_cell_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_prop_admission_cell_closed

-- Cell.FreeFirstSetting
/-- info: 'SkewRestorationClock.Cell.isChildBoard_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.isChildBoard_unique
/-- info: 'SkewRestorationClock.Cell.mate_words_of_windowsAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.mate_words_of_windowsAgree
/-- info: 'SkewRestorationClock.Cell.freeFirstBorderDataAt_of_setting_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirstBorderDataAt_of_setting_guard
/-- info: 'SkewRestorationClock.Cell.freeFirst_of_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirst_of_setting

-- Cell.FreeFirstChart
/-- info: 'SkewRestorationClock.Cell.chart_mate_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.chart_mate_cuts
/-- info: 'SkewRestorationClock.Cell.freeFirst_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirst_chart_source
/-- info: 'SkewRestorationClock.Cell.freeFirst_chart_source_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirst_chart_source_turn

-- Cell.SourceHeadSumsCells
/-- info: 'SkewRestorationClock.Cell.sourceHeadSums_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.sourceHeadSums_of_cells

-- Cell.FreeFirstSettingB20
/-- info: 'SkewRestorationClock.Cell.b20_freeFirst_of_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_freeFirst_of_setting

-- Cell.FreeStopChartSource
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_chart_source

-- Cell.SourceHeadSumsNeutral
/-- info: 'SkewRestorationClock.Cell.cell_initial_turn_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cell_initial_turn_head
/-- info: 'SkewRestorationClock.Cell.cell_gram_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cell_gram_common
/-- info: 'SkewRestorationClock.Cell.cell_initial_sum_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cell_initial_sum_common
/-- info: 'SkewRestorationClock.Cell.sourceHeadSums_interior_of_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.sourceHeadSums_interior_of_neutral
/-- info: 'SkewRestorationClock.Cell.sourceHeadSums_last_of_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.sourceHeadSums_last_of_neutral
/-- info: 'SkewRestorationClock.Cell.sourceHeadSums_first_of_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.sourceHeadSums_first_of_caps
/-- info: 'SkewRestorationClock.Cell.sourceHeadSums_of_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.sourceHeadSums_of_neutral

-- Cell.FreeStopChartHeights
/-- info: 'SkewRestorationClock.Cell.chart_freeHeadCuts_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.chart_freeHeadCuts_of_heights
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_chart_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_chart_heights

-- Cell.FreeFirstChartPaired
/-- info: 'SkewRestorationClock.Cell.chart_hpaired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.chart_hpaired
/-- info: 'SkewRestorationClock.Cell.freeFirst_chart_source_paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirst_chart_source_paired
/-- info: 'SkewRestorationClock.Cell.freeFirst_chart_source_turn_paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirst_chart_source_turn_paired

-- Cell.SourceCellsChart
/-- info: 'SkewRestorationClock.Cell.source_cell_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_cell_outer
/-- info: 'SkewRestorationClock.Cell.source_children_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_children_eq
/-- info: 'SkewRestorationClock.Cell.source_cell_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_cell_cuts

-- Cell.SourceHeadSumsChart
/-- info: 'SkewRestorationClock.Cell.cell_terminal_sum_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cell_terminal_sum_common
/-- info: 'SkewRestorationClock.Cell.sourceHeadSums_interior_of_equal_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.sourceHeadSums_interior_of_equal_cells
/-- info: 'SkewRestorationClock.Cell.sourceHeadSums_last_of_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.sourceHeadSums_last_of_cap

-- Cell.SourceCapsChart
/-- info: 'SkewRestorationClock.Cell.initialCap_of_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.initialCap_of_incl
/-- info: 'SkewRestorationClock.Cell.chart_P1_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.chart_P1_cuts
/-- info: 'SkewRestorationClock.Cell.blk_antiT_adj_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.blk_antiT_adj_profile
/-- info: 'SkewRestorationClock.Cell.chart_P1_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.chart_P1_incl
/-- info: 'SkewRestorationClock.Cell.chart_source_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.chart_source_caps

-- Cell.SourceCellCapsChart
/-- info: 'SkewRestorationClock.Cell.low_sel_of_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.low_sel_of_words
/-- info: 'SkewRestorationClock.Cell.source_head_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_head_words
/-- info: 'SkewRestorationClock.Cell.source_child_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_child_caps

-- Cell.SourceHeadSumsAssembly
/-- info: 'SkewRestorationClock.Cell.chi_child_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.chi_child_eq
/-- info: 'SkewRestorationClock.Cell.sourceHeadSums_of_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.sourceHeadSums_of_chart_source

-- Cell.SourceHeadSumsB20
/-- info: 'SkewRestorationClock.Cell.b20_sourceHeadSums_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_sourceHeadSums_chart

-- Cell.FreeFirstChartClosed
/-- info: 'SkewRestorationClock.Cell.freeFirst_chart_source_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirst_chart_source_closed
/-- info: 'SkewRestorationClock.Cell.freeFirst_chart_source_turn_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirst_chart_source_turn_closed

-- Cell.CellBlocksPaper
/-- info: 'SkewRestorationClock.Cell.cell_blocks_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cell_blocks_paper

-- Cell.LemCellBlocks
/-- info: 'SkewRestorationClock.Cell.cellBlocksAt_of_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cellBlocksAt_of_paper
/-- info: 'SkewRestorationClock.Cell.lem_cell_blocks_mate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_cell_blocks_mate

-- Cell.LemCellBlocksB20
/-- info: 'SkewRestorationClock.Cell.b20_cellBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_cellBlocks

-- Cell.SourceCellBlocks
/-- info: 'SkewRestorationClock.Cell.source_window_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_window_words
/-- info: 'SkewRestorationClock.Cell.compProfile_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.compProfile_words
/-- info: 'SkewRestorationClock.Cell.source_cell_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_cell_blocks

-- Cell.SourceCellBlocksB20
/-- info: 'SkewRestorationClock.Cell.b20_sourceCellBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_sourceCellBlocks

-- Cell.FreeFirstBorderData
/-- info: 'SkewRestorationClock.Cell.chart_hpaired_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.chart_hpaired_free
/-- info: 'SkewRestorationClock.Cell.freeFirst_of_border_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirst_of_border_data
/-- info: 'SkewRestorationClock.Cell.freeFirst_of_border_data_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirst_of_border_data_turn
/-- info: 'SkewRestorationClock.Cell.freeFirst_of_border_data_antiT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirst_of_border_data_antiT

-- Cell.FreeFirstOneStart
/-- info: 'SkewRestorationClock.Cell.hFreeP_of_border_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hFreeP_of_border_data
/-- info: 'SkewRestorationClock.Cell.hFreeT_of_border_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hFreeT_of_border_data

-- Cell.SourceHeadSumsEnd
/-- info: 'SkewRestorationClock.Cell.chart_P1_end_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.chart_P1_end_cuts
/-- info: 'SkewRestorationClock.Cell.source_child_cap_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_child_cap_end
/-- info: 'SkewRestorationClock.Cell.sourceHeadSums_of_chart_source_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.sourceHeadSums_of_chart_source_weak

-- Cell.SourceHeadSumsEndB20
/-- info: 'SkewRestorationClock.Cell.b20_freeFirst_of_border_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.b20_freeFirst_of_border_data

-- Cell.SettingSourceComplete
/-- info: 'SkewRestorationClock.Cell.setting_of_component_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.setting_of_component_src
/-- info: 'SkewRestorationClock.Cell.setting_of_component_of_largeHeights_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.setting_of_component_of_largeHeights_src
/-- info: 'SkewRestorationClock.Cell.setting_of_component_of_chart_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.setting_of_component_of_chart_src

-- Cell.SourceCellBlocksK
/-- info: 'SkewRestorationClock.Cell.source_head_wordsK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_head_wordsK
/-- info: 'SkewRestorationClock.Cell.source_window_wordsK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_window_wordsK
/-- info: 'SkewRestorationClock.Cell.source_cell_blocksK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_cell_blocksK

-- Cell.SourceHeadCover
/-- info: 'SkewRestorationClock.Cell.source_comp_at_head1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_comp_at_head1
/-- info: 'SkewRestorationClock.Cell.guard_of_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.guard_of_function

-- Cell.SourceHeadLast
/-- info: 'SkewRestorationClock.Cell.source_comp_at_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_comp_at_last
/-- info: 'SkewRestorationClock.Cell.last_occ_of_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.last_occ_of_function
/-- info: 'SkewRestorationClock.Cell.guard_of_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.guard_of_complete

-- Cell.SourceCellOperator
/-- info: 'SkewRestorationClock.Cell.operator_of_legal_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.operator_of_legal_mark

-- Cell.SourceCellComposite
/-- info: 'SkewRestorationClock.Cell.operator_of_legal_mark_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.operator_of_legal_mark_gen
/-- info: 'SkewRestorationClock.Cell.source_cell_is_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_cell_is_composite
/-- info: 'SkewRestorationClock.Cell.source_cell_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_cell_operator

-- Cell.SourceFunction
/-- info: 'SkewRestorationClock.Cell.compProfile_schur_compSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.compProfile_schur_compSet
/-- info: 'SkewRestorationClock.Cell.comp_schur_eq_of_Kwin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.comp_schur_eq_of_Kwin
/-- info: 'SkewRestorationClock.Cell.hfn_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hfn_of_cells
/-- info: 'SkewRestorationClock.Cell.hFreeP_of_border_data_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hFreeP_of_border_data_cells
/-- info: 'SkewRestorationClock.Cell.last_source_occ_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.last_source_occ_of_cells

-- Cell.SourceMatched
/-- info: 'SkewRestorationClock.Cell.source_border_cases_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_border_cases_ext
/-- info: 'SkewRestorationClock.Cell.freeFirstBorderDataAt_of_setting_guard_M' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirstBorderDataAt_of_setting_guard_M
/-- info: 'SkewRestorationClock.Cell.freeFirst_of_setting_M' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirst_of_setting_M

-- Cell.SourceMatchedChart
/-- info: 'SkewRestorationClock.Cell.chart_P1_cuts_nohh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.chart_P1_cuts_nohh
/-- info: 'SkewRestorationClock.Cell.chart_source_caps_AB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.chart_source_caps_AB
/-- info: 'SkewRestorationClock.Cell.source_child_cap_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_child_cap_start
/-- info: 'SkewRestorationClock.Cell.sourceHeadSumsM_of_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.sourceHeadSumsM_of_chart_source

-- Cell.FreeFirstAll
/-- info: 'SkewRestorationClock.Cell.freeFirst_of_border_data_M' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.freeFirst_of_border_data_M
/-- info: 'SkewRestorationClock.Cell.o2_a1_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.o2_a1_ge
/-- info: 'SkewRestorationClock.Cell.hFreeP_of_border_data_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hFreeP_of_border_data_all
/-- info: 'SkewRestorationClock.Cell.hFreeT_of_border_data_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hFreeT_of_border_data_all

-- Cell.OneStartN1
/-- info: 'SkewRestorationClock.Cell.p4K_windowsAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4K_windowsAgree
/-- info: 'SkewRestorationClock.Cell.p4Mate_cells_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4Mate_cells_unique
/-- info: 'SkewRestorationClock.Cell.p4K_Kwin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4K_Kwin
/-- info: 'SkewRestorationClock.Cell.p4_hFreeT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4_hFreeT

-- Cell.OneStartN2
/-- info: 'SkewRestorationClock.Cell.p4Src_classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4Src_classify
/-- info: 'SkewRestorationClock.Cell.p4_hFreeP_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4_hFreeP_self

-- Cell.OneStartN3
/-- info: 'SkewRestorationClock.Cell.p4_admission_one_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4_admission_one_free

-- Cell.StartsEntries
/-- info: 'SkewRestorationClock.Cell.projOp_corner_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.projOp_corner_of_cuts
/-- info: 'SkewRestorationClock.Cell.projOp_corner_of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.projOp_corner_of_comp
/-- info: 'SkewRestorationClock.Cell.projOp_antiT_corner_of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.projOp_antiT_corner_of_comp
/-- info: 'SkewRestorationClock.Cell.projOp_entry_zero_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.projOp_entry_zero_of_cells
/-- info: 'SkewRestorationClock.Cell.entry_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.entry_plain
/-- info: 'SkewRestorationClock.Cell.entry_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.entry_turn

-- Cell.StartsCount
/-- info: 'SkewRestorationClock.Cell.startCount_eq_ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.startCount_eq_ite
/-- info: 'SkewRestorationClock.Cell.cellBlocksCount_of_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cellBlocksCount_of_corner

-- Compensation.Comp2PairHsrc
/-- info: 'SkewRestorationClock.Compensation.E0_T_E0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.E0_T_E0
/-- info: 'SkewRestorationClock.Compensation.E0_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.E0_U
/-- info: 'SkewRestorationClock.Compensation.V_E0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.V_E0

-- Compensation.Comp2PairProd
/-- info: 'SkewRestorationClock.Compensation.affineHeadRaw_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.affineHeadRaw_entry
/-- info: 'SkewRestorationClock.Compensation.anchorInput_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.anchorInput_map
/-- info: 'SkewRestorationClock.Compensation.anchorOutput_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.anchorOutput_map

-- Compensation.Comp2PairBaseNonspan
/-- info: 'SkewRestorationClock.Compensation.base_Z0_corner_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.base_Z0_corner_zero

-- Compensation.Comp2PairTurned
/-- info: 'SkewRestorationClock.Compensation.blk_antiT_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.blk_antiT_rotate

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.blk_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.blk_cast
/-- info: 'SkewRestorationClock.Compensation.blk_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.blk_rotate

-- Compensation.Comp2PairBoardSplit
/-- info: 'SkewRestorationClock.Compensation.boardHeadSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.boardHeadSplit

-- Compensation.Comp2PairBoardSplitSub
/-- info: 'SkewRestorationClock.Compensation.boardHeadSplit_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.boardHeadSplit_sub

-- Compensation.Comp2PairWAgree
/-- info: 'SkewRestorationClock.Compensation.boardW_agree_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.boardW_agree_of_windows

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.capInit_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.capInit_feasible

-- Compensation.Comp2PairInd
/-- info: 'SkewRestorationClock.Compensation.card_rotate_diagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.card_rotate_diagram

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.chart_neutral_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.chart_neutral_data

-- Compensation.Comp2PairProd
/-- info: 'SkewRestorationClock.Compensation.coeff_head_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coeff_head_prod
/-- info: 'SkewRestorationClock.Compensation.coeff_head_prod_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coeff_head_prod_deriv
/-- info: 'SkewRestorationClock.Compensation.coeff_top_head_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coeff_top_head_prod

-- Compensation.Comp2PairSentence2
/-- info: 'SkewRestorationClock.Compensation.cornerUnit_mul_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.cornerUnit_mul_corner

-- Compensation.Comp2PairNativeCorner
/-- info: 'SkewRestorationClock.Compensation.corner_gaugedHead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.corner_gaugedHead

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.corner_of_npr_hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.corner_of_npr_hyp

-- Compensation.Comp2PairInd
/-- info: 'SkewRestorationClock.Compensation.coveredOppositeDevAllInd_of_turned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coveredOppositeDevAllInd_of_turned

-- Compensation.Comp2PairCoveredAll
/-- info: 'SkewRestorationClock.Compensation.coveredOppositeDevAll_of_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coveredOppositeDevAll_of_cases

-- Compensation.Comp2PairCoveredTurned
/-- info: 'SkewRestorationClock.Compensation.coveredOppositeDevAll_of_turned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coveredOppositeDevAll_of_turned

-- Compensation.Comp2PairInd
/-- info: 'SkewRestorationClock.Compensation.coveredOppositeDevInd_of_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coveredOppositeDevInd_of_all

-- Compensation.Comp2PairCoveredTurned
/-- info: 'SkewRestorationClock.Compensation.coveredOppositeDevZeroFree_of_freeZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coveredOppositeDevZeroFree_of_freeZero

-- Compensation.Comp2PairCoveredAll
/-- info: 'SkewRestorationClock.Compensation.coveredOppositeDevZero_of_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coveredOppositeDevZero_of_all

-- Compensation.Comp2PairCutsFree
/-- info: 'SkewRestorationClock.Compensation.coveredOppositeDevZero_of_freeZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coveredOppositeDevZero_of_freeZero

-- Compensation.Comp2PairCoveredAll
/-- info: 'SkewRestorationClock.Compensation.coveredOppositeDev_of_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coveredOppositeDev_of_all

-- Compensation.Comp2PairProd
/-- info: 'SkewRestorationClock.Compensation.deriv_root_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.deriv_root_eq_sum
/-- info: 'SkewRestorationClock.Compensation.dot_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.dot_der

-- Compensation.Comp2PairBothZero
/-- info: 'SkewRestorationClock.Compensation.doublyFreeBothZeroDev_of_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.doublyFreeBothZeroDev_of_cases

-- Compensation.Comp2PairLastChain
/-- info: 'SkewRestorationClock.Compensation.doublyFreeZeroCornerDev_of_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.doublyFreeZeroCornerDev_of_cases

-- Compensation.Comp2PairBothZero
/-- info: 'SkewRestorationClock.Compensation.doublyFreeZeroCornerDev_of_npr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.doublyFreeZeroCornerDev_of_npr

-- Compensation.Comp2PairLastChain
/-- info: 'SkewRestorationClock.Compensation.doublyFreeZeroInterior_of_entering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.doublyFreeZeroInterior_of_entering

-- Compensation.Comp2PairEdgePair
/-- info: 'SkewRestorationClock.Compensation.edgePairMod_of_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.edgePairMod_of_common

-- Compensation.Comp2PairEdgeRef
/-- info: 'SkewRestorationClock.Compensation.edgePairMod_of_references' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.edgePairMod_of_references

-- Compensation.Comp2PairHsrc
/-- info: 'SkewRestorationClock.Compensation.edge_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.edge_shift

-- Compensation.Comp2PairEntranceFrom
/-- info: 'SkewRestorationClock.Compensation.enteringEdgeEntrance_of_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.enteringEdgeEntrance_of_pair

-- Compensation.Comp2PairEntranceBoards
/-- info: 'SkewRestorationClock.Compensation.enteringEdgeEntrance_on_boards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.enteringEdgeEntrance_on_boards

-- Compensation.Comp2PairHsrcBoards
/-- info: 'SkewRestorationClock.Compensation.enteringEdgeEntrance_on_boards_of_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.enteringEdgeEntrance_on_boards_of_refs

-- Compensation.Comp2PairRun
/-- info: 'SkewRestorationClock.Compensation.entrance_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.entrance_of_run

-- Compensation.Comp2PairProdCond
/-- info: 'SkewRestorationClock.Compensation.exists_letter_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.exists_letter_der

-- Compensation.Comp2PairLetterDer
/-- info: 'SkewRestorationClock.Compensation.exists_topLetter_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.exists_topLetter_der

-- Compensation.Comp2PairStop
/-- info: 'SkewRestorationClock.Compensation.firstRow_of_headDev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.firstRow_of_headDev

-- Compensation.Comp2PairInd
/-- info: 'SkewRestorationClock.Compensation.freeHeadDevFree_of_cases_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.freeHeadDevFree_of_cases_ind

-- Compensation.Comp2PairInputsFinal
/-- info: 'SkewRestorationClock.Compensation.freeHeadDevFree_of_inputs_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.freeHeadDevFree_of_inputs_final

-- Compensation.Comp2PairInd
/-- info: 'SkewRestorationClock.Compensation.freeHeadDevFree_of_inputs_final_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.freeHeadDevFree_of_inputs_final_ind

-- Compensation.Comp2PairFreeOne
/-- info: 'SkewRestorationClock.Compensation.freeHead_dev_of_chart_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.freeHead_dev_of_chart_one

-- Compensation.Comp2PairSentence2
/-- info: 'SkewRestorationClock.Compensation.gaugedHead_eq_kBlock_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.gaugedHead_eq_kBlock_mul

-- Compensation.Comp2PairWAgree
/-- info: 'SkewRestorationClock.Compensation.gram_agree_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.gram_agree_of_windows
/-- info: 'SkewRestorationClock.Compensation.gram_eq_of_coeff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.gram_eq_of_coeff_eq

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.headDev_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headDev_cast

-- Compensation.Comp2PairZeroCases
/-- info: 'SkewRestorationClock.Compensation.headDev_plain_iff_turned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headDev_plain_iff_turned

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.headDev_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headDev_rotate

-- Compensation.Comp2PairZeroCases
/-- info: 'SkewRestorationClock.Compensation.headDev_turned_zero_of_pairedSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headDev_turned_zero_of_pairedSum

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.headDev_width_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headDev_width_zero

-- Compensation.Comp2PairStop
/-- info: 'SkewRestorationClock.Compensation.headSplit_X_zero_of_firstRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headSplit_X_zero_of_firstRows

-- Compensation.Comp2PairEntrance
/-- info: 'SkewRestorationClock.Compensation.headSplit_pair_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headSplit_pair_sum
/-- info: 'SkewRestorationClock.Compensation.headSplit_pair_sum_deviation_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headSplit_pair_sum_deviation_free

-- Compensation.Comp2PairCutsFree
/-- info: 'SkewRestorationClock.Compensation.hfree_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.hfree_of_cuts

-- Compensation.Comp2PairEdgeRef
/-- info: 'SkewRestorationClock.Compensation.hsrc_of_references' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.hsrc_of_references

-- Compensation.Comp2PairHsrc
/-- info: 'SkewRestorationClock.Compensation.hsrc_of_source_references' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.hsrc_of_source_references

-- Compensation.Comp2PairInitial
/-- info: 'SkewRestorationClock.Compensation.initial_blocks_eq_of_windowsE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.initial_blocks_eq_of_windowsE

-- Compensation.Comp2PairTurned
/-- info: 'SkewRestorationClock.Compensation.isCut_antiT_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.isCut_antiT_rotate

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.isCut_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.isCut_cast
/-- info: 'SkewRestorationClock.Compensation.isCut_rotate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.isCut_rotate_iff

-- Compensation.Comp2PairProdCond
/-- info: 'SkewRestorationClock.Compensation.kHead_cleared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.kHead_cleared

-- Compensation.Comp2PairLemma
/-- info: 'SkewRestorationClock.Compensation.lem_native_pair_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.lem_native_pair_chart

-- Compensation.Comp2PairExactChart
/-- info: 'SkewRestorationClock.Compensation.lem_native_pair_chart_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.lem_native_pair_chart_exact

-- Compensation.Comp2PairFinal
/-- info: 'SkewRestorationClock.Compensation.lem_native_pair_chart_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.lem_native_pair_chart_prod

-- Compensation.Comp2PairTurned
/-- info: 'SkewRestorationClock.Compensation.lem_native_pair_chart_turned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.lem_native_pair_chart_turned

-- Compensation.Comp2PairProd
/-- info: 'SkewRestorationClock.Compensation.map_headCreation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.map_headCreation
/-- info: 'SkewRestorationClock.Compensation.map_headTerminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.map_headTerminal
/-- info: 'SkewRestorationClock.Compensation.map_inv_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.map_inv_der
/-- info: 'SkewRestorationClock.Compensation.map_mulVec_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.map_mulVec_der
/-- info: 'SkewRestorationClock.Compensation.map_mul_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.map_mul_der
/-- info: 'SkewRestorationClock.Compensation.map_windowSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.map_windowSeries

-- Compensation.Comp2PairMarkChoice
/-- info: 'SkewRestorationClock.Compensation.markChoice_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.markChoice_profile

-- Compensation.Comp2PairProdCond
/-- info: 'SkewRestorationClock.Compensation.match_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.match_residue

-- Compensation.Comp2PairWitnessN11
/-- info: 'SkewRestorationClock.Compensation.n11Chart_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n11Chart_proper
/-- info: 'SkewRestorationClock.Compensation.n11Mate_capTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n11Mate_capTable
/-- info: 'SkewRestorationClock.Compensation.n11Mate_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n11Mate_corner
/-- info: 'SkewRestorationClock.Compensation.n11Mate_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n11Mate_cuts
/-- info: 'SkewRestorationClock.Compensation.n11Mate_turned_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n11Mate_turned_corner
/-- info: 'SkewRestorationClock.Compensation.n11Schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n11Schur
/-- info: 'SkewRestorationClock.Compensation.n11Src_chartOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n11Src_chartOf
/-- info: 'SkewRestorationClock.Compensation.n11_cap_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n11_cap_prefix
/-- info: 'SkewRestorationClock.Compensation.n11_freeHead_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n11_freeHead_dev
/-- info: 'SkewRestorationClock.Compensation.n11_native_pair_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n11_native_pair_flags
/-- info: 'SkewRestorationClock.Compensation.n11_outer_cellSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n11_outer_cellSchur
/-- info: 'SkewRestorationClock.Compensation.n11_outer_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n11_outer_schur
/-- info: 'SkewRestorationClock.Compensation.n11_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n11_windows
/-- info: 'SkewRestorationClock.Compensation.n11_windowsE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n11_windowsE

-- Compensation.Comp2PairWitnessN14
/-- info: 'SkewRestorationClock.Compensation.n14Mate_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n14Mate_cuts
/-- info: 'SkewRestorationClock.Compensation.n14Schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n14Schur
/-- info: 'SkewRestorationClock.Compensation.n14_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n14_exact
/-- info: 'SkewRestorationClock.Compensation.n14_windowsE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.n14_windowsE

-- Compensation.Comp2PairInd
/-- info: 'SkewRestorationClock.Compensation.nativePairPlainInd_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.nativePairPlainInd_of_inputs

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.nativePairPlain_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.nativePairPlain_of_inputs

-- Compensation.Comp2PairInd
/-- info: 'SkewRestorationClock.Compensation.nativePairResidueInd_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.nativePairResidueInd_of_inputs
/-- info: 'SkewRestorationClock.Compensation.nativePairResidueInd_of_inputs_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.nativePairResidueInd_of_inputs_final

-- Compensation.Comp2PairFinal
/-- info: 'SkewRestorationClock.Compensation.nativePairResidue_of_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.nativePairResidue_of_choice

-- Compensation.Comp2PairCoveredAll
/-- info: 'SkewRestorationClock.Compensation.nativePairResidue_of_choice_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.nativePairResidue_of_choice_all

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.nativePairResidue_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.nativePairResidue_of_inputs

-- Compensation.Comp2PairInputsFinal
/-- info: 'SkewRestorationClock.Compensation.nativePairResidue_of_inputs_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.nativePairResidue_of_inputs_final

-- Compensation.Comp2PairInd
/-- info: 'SkewRestorationClock.Compensation.nativePairTurnedInd_of_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.nativePairTurnedInd_of_plain

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.nativePairTurned_of_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.nativePairTurned_of_plain

-- Compensation.Comp2PairNativeCorner
/-- info: 'SkewRestorationClock.Compensation.native_corner_monic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.native_corner_monic

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.native_pair_chart_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.native_pair_chart_free
/-- info: 'SkewRestorationClock.Compensation.native_pair_chart_free_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.native_pair_chart_free_one

-- Compensation.Comp2PairSentence2
/-- info: 'SkewRestorationClock.Compensation.native_pair_sentence_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.native_pair_sentence_two

-- Compensation.Comp2PairNotBoth
/-- info: 'SkewRestorationClock.Compensation.not_both_native_spanning_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.not_both_native_spanning_actual

-- Compensation.Comp2PairHsrc
/-- info: 'SkewRestorationClock.Compensation.offsets_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.offsets_sum

-- Compensation.Comp2PairCoveredN20
/-- info: 'SkewRestorationClock.Compensation.pairMate_corner_one_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pairMate_corner_one_dev
/-- info: 'SkewRestorationClock.Compensation.pairMate_corner_one_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pairMate_corner_one_ne_zero

-- Compensation.Comp2PairEntrance
/-- info: 'SkewRestorationClock.Compensation.pairedSumAt_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pairedSumAt_map

-- Compensation.Comp2PairProd
/-- info: 'SkewRestorationClock.Compensation.placedAnchorInput_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.placedAnchorInput_map
/-- info: 'SkewRestorationClock.Compensation.placedAnchorOutput_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.placedAnchorOutput_map

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.prefixCount_headLists_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.prefixCount_headLists_fst
/-- info: 'SkewRestorationClock.Compensation.prefixCount_headLists_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.prefixCount_headLists_snd

-- Compensation.Comp2PairProdCond
/-- info: 'SkewRestorationClock.Compensation.prodCondition_of_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.prodCondition_of_spanning

-- Compensation.Comp2PairFreeOne
/-- info: 'SkewRestorationClock.Compensation.prodCondition_of_turned_corner_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.prodCondition_of_turned_corner_zero

-- Compensation.Comp2PairFinal
/-- info: 'SkewRestorationClock.Compensation.prodCondition_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.prodCondition_zero

-- Compensation.Comp2PairHsrcBoards
/-- info: 'SkewRestorationClock.Compensation.ref_congruence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.ref_congruence

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.rotate_mate_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.rotate_mate_cells

-- Compensation.Comp2PairSrcRef
/-- info: 'SkewRestorationClock.Compensation.source_refs_of_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.source_refs_of_initial

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.span_mate_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.span_mate_of_chart

-- Compensation.Comp2PairCornerRoot
/-- info: 'SkewRestorationClock.Compensation.spanning_corner_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.spanning_corner_root

-- Compensation.Comp2PairProdCond
/-- info: 'SkewRestorationClock.Compensation.spanning_head_residue_grad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.spanning_head_residue_grad
/-- info: 'SkewRestorationClock.Compensation.spanning_head_residue_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.spanning_head_residue_prod

-- Compensation.Comp2PairStop
/-- info: 'SkewRestorationClock.Compensation.stop_forms_of_npr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.stop_forms_of_npr

-- Compensation.Comp2PairProd
/-- info: 'SkewRestorationClock.Compensation.sum_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.sum_placed
/-- info: 'SkewRestorationClock.Compensation.sum_placed_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.sum_placed_gen
/-- info: 'SkewRestorationClock.Compensation.sum_toeplitz_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.sum_toeplitz_root

-- Compensation.Comp2PairProdCond
/-- info: 'SkewRestorationClock.Compensation.trunc_mul_congr_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.trunc_mul_congr_two
/-- info: 'SkewRestorationClock.Compensation.trunc_prod_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.trunc_prod_eq

-- Compensation.Comp2PairFinal
/-- info: 'SkewRestorationClock.Compensation.twoSpanningProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.twoSpanningProd

-- Compensation.Comp2PairLemma
/-- info: 'SkewRestorationClock.Compensation.window_le_span_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.window_le_span_of_chart

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.windowsAgree_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.windowsAgree_rotate

-- Compensation.Comp2PairMarkChoice
/-- info: 'SkewRestorationClock.Compensation.windowsAgree_rotate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.windowsAgree_rotate_iff

-- Compensation.Comp2PairResidue
/-- info: 'SkewRestorationClock.Compensation.wordHeight_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.wordHeight_eq_card

-- Compensation.Comp2PairZeroCases
/-- info: 'SkewRestorationClock.Compensation.zeroCornerDevWin_of_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.zeroCornerDevWin_of_cases
/-- info: 'SkewRestorationClock.Compensation.zeroCornerDevWin_of_freeZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.zeroCornerDevWin_of_freeZero

-- Compensation.Comp2PairCoveredTurned
/-- info: 'SkewRestorationClock.Compensation.zeroCorner_projCorners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.zeroCorner_projCorners

-- Compensation.Comp2PairCompanion
/-- info: 'SkewRestorationClock.Compensation.eq_corner_of_off_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.eq_corner_of_off_support
/-- info: 'SkewRestorationClock.Compensation.kBlock_diff_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.kBlock_diff_corner
/-- info: 'SkewRestorationClock.Compensation.companion_native_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.companion_native_alg

-- Compensation.Comp2PairBothNeutral
/-- info: 'SkewRestorationClock.Compensation.neutral_nesting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.neutral_nesting
/-- info: 'SkewRestorationClock.Compensation.neutral_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.neutral_decomp

-- Compensation.Comp2PairBoth
/-- info: 'SkewRestorationClock.Compensation.native_pair_companion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.native_pair_companion
/-- info: 'SkewRestorationClock.Compensation.native_pair_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.native_pair_both

-- Compensation.Comp2PairExact
/-- info: 'SkewRestorationClock.Compensation.paired_sum_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.paired_sum_cross
/-- info: 'SkewRestorationClock.Compensation.native_pair_exact_projections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.native_pair_exact_projections

-- Compensation.Comp2PairZeroCorner
/-- info: 'SkewRestorationClock.Compensation.det_eq_of_adjugate_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.det_eq_of_adjugate_zero
/-- info: 'SkewRestorationClock.Compensation.affineHead_det_const_of_cofactor_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.affineHead_det_const_of_cofactor_zero
/-- info: 'SkewRestorationClock.Compensation.corner_zero_head_residue_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.corner_zero_head_residue_zero

-- Compensation.Comp2PairNativeFree
/-- info: 'SkewRestorationClock.Compensation.native_pair_spanning_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.native_pair_spanning_free
/-- info: 'SkewRestorationClock.Compensation.native_pair_both_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.native_pair_both_free

-- Compensation.Comp2PairChart
/-- info: 'SkewRestorationClock.Compensation.cuts_pair_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.cuts_pair_of_heights
/-- info: 'SkewRestorationClock.Compensation.cuts_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.cuts_of_chart
/-- info: 'SkewRestorationClock.Compensation.first_window_blocks_eq_of_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.first_window_blocks_eq_of_words
/-- info: 'SkewRestorationClock.Compensation.native_pair_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.native_pair_chart
/-- info: 'SkewRestorationClock.Compensation.exists_neutral_padded_images' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.exists_neutral_padded_images
/-- info: 'SkewRestorationClock.Compensation.neutral_nesting_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.neutral_nesting_initial
/-- info: 'SkewRestorationClock.Compensation.headDev_zero_of_native_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headDev_zero_of_native_window
/-- info: 'SkewRestorationClock.Compensation.native_pair_chart_headDev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.native_pair_chart_headDev

-- Compensation.Comp2PairOne
/-- info: 'SkewRestorationClock.Compensation.hprod_of_corner_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.hprod_of_corner_zero
/-- info: 'SkewRestorationClock.Compensation.native_pair_chart_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.native_pair_chart_one

-- Compensation.Comp2PairFreeDev
/-- info: 'SkewRestorationClock.Compensation.words_eq_of_windowsAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.words_eq_of_windowsAgree
/-- info: 'SkewRestorationClock.Compensation.cap_initial_of_headLists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.cap_initial_of_headLists
/-- info: 'SkewRestorationClock.Compensation.cap_terminal_of_headLists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.cap_terminal_of_headLists
/-- info: 'SkewRestorationClock.Compensation.slotHead_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.slotHead_one_one
/-- info: 'SkewRestorationClock.Compensation.hbal_of_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.hbal_of_neutral
/-- info: 'SkewRestorationClock.Compensation.freeHead_dev_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.freeHead_dev_of_chart

-- Compensation.Comp2PairKBridge
/-- info: 'SkewRestorationClock.Compensation.coframeTensor_mul_toeplitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coframeTensor_mul_toeplitz
/-- info: 'SkewRestorationClock.Compensation.hasClearedLiveMatrix_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.hasClearedLiveMatrix_mul_right
/-- info: 'SkewRestorationClock.Compensation.map_powerSeriesToeplitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.map_powerSeriesToeplitz
/-- info: 'SkewRestorationClock.Compensation.cleared_tensor_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.cleared_tensor_mul_right

-- Compensation.Comp2HeadSeries
/-- info: 'SkewRestorationClock.Compensation.spanning_live_pole_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.spanning_live_pole_series
/-- info: 'SkewRestorationClock.Compensation.spanning_head_residue_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.spanning_head_residue_series

-- Compensation.Comp2HeadSupport
/-- info: 'SkewRestorationClock.Compensation.placedAnchorOutput_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.placedAnchorOutput_apply
/-- info: 'SkewRestorationClock.Compensation.placedAnchorOutput_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.placedAnchorOutput_of_not_mem
/-- info: 'SkewRestorationClock.Compensation.placedAnchorOutput_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.placedAnchorOutput_inl
/-- info: 'SkewRestorationClock.Compensation.placedAnchorInput_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.placedAnchorInput_apply
/-- info: 'SkewRestorationClock.Compensation.placedAnchorInput_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.placedAnchorInput_of_not_mem
/-- info: 'SkewRestorationClock.Compensation.placedAnchorInput_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.placedAnchorInput_inl
/-- info: 'SkewRestorationClock.Compensation.trunc_eq_of_inv_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.trunc_eq_of_inv_mul
/-- info: 'SkewRestorationClock.Compensation.coframeTensor_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coframeTensor_corner
/-- info: 'SkewRestorationClock.Compensation.coframeTensor_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coframeTensor_ne_zero
/-- info: 'SkewRestorationClock.Compensation.affineHeadRaw_col_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.affineHeadRaw_col_zero
/-- info: 'SkewRestorationClock.Compensation.affineHeadRaw_row_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.affineHeadRaw_row_last
/-- info: 'SkewRestorationClock.Compensation.eval_coeff_headCreation_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.eval_coeff_headCreation_inl
/-- info: 'SkewRestorationClock.Compensation.eval_coeff_headCreation_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.eval_coeff_headCreation_not_mem
/-- info: 'SkewRestorationClock.Compensation.eval_coeff_headTerminal_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.eval_coeff_headTerminal_inl
/-- info: 'SkewRestorationClock.Compensation.eval_coeff_headTerminal_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.eval_coeff_headTerminal_not_mem

-- Compensation.Comp2PairColumns
/-- info: 'SkewRestorationClock.Compensation.const_inv_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.const_inv_unit
/-- info: 'SkewRestorationClock.Compensation.coe_liveGauge_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coe_liveGauge_inv
/-- info: 'SkewRestorationClock.Compensation.pair_residue_series_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pair_residue_series_eq

-- Compensation.Comp2PairIncl
/-- info: 'SkewRestorationClock.Compensation.exists_gauge_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.exists_gauge_lift
/-- info: 'SkewRestorationClock.Compensation.pair_head_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pair_head_upper

-- Compensation.Comp2PairLower
/-- info: 'SkewRestorationClock.Compensation.evaluated_V_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.evaluated_V_zero
/-- info: 'SkewRestorationClock.Compensation.coeff_mul_eq_of_trunc_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coeff_mul_eq_of_trunc_eq
/-- info: 'SkewRestorationClock.Compensation.pair_head_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pair_head_lower

-- Compensation.Comp2PairNative
/-- info: 'SkewRestorationClock.Compensation.zero_not_mem_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.zero_not_mem_rows
/-- info: 'SkewRestorationClock.Compensation.pair_head_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pair_head_native

-- Compensation.Comp2PairConverse
/-- info: 'SkewRestorationClock.Compensation.trunc_mul_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.trunc_mul_congr
/-- info: 'SkewRestorationClock.Compensation.coframeTensor_congr_trunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.coframeTensor_congr_trunc
/-- info: 'SkewRestorationClock.Compensation.headResidueNative_of_series_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headResidueNative_of_series_eq

-- Compensation.Comp2PairWitnessN20
/-- info: 'SkewRestorationClock.Compensation.headCreation_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headCreation_of_isEmpty
/-- info: 'SkewRestorationClock.Compensation.headTerminal_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headTerminal_of_isEmpty
/-- info: 'SkewRestorationClock.Compensation.trunc_map_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.trunc_map_eq_one
/-- info: 'SkewRestorationClock.Compensation.cell_gauge_trunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.cell_gauge_trunc
/-- info: 'SkewRestorationClock.Compensation.pairMate_head_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pairMate_head_native

-- Compensation.Comp2PairSource
/-- info: 'SkewRestorationClock.Compensation.common_G_of_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.common_G_of_schur_eq
/-- info: 'SkewRestorationClock.Compensation.mulMat_inv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.mulMat_inv_eq
/-- info: 'SkewRestorationClock.Compensation.gauge_pair_matrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.gauge_pair_matrix_eq
/-- info: 'SkewRestorationClock.Compensation.K_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.K_sum_eq
/-- info: 'SkewRestorationClock.Compensation.headResidueNative_of_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headResidueNative_of_sum

-- Compensation.Comp2PairReflect
/-- info: 'SkewRestorationClock.Compensation.antiT_kBoard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.antiT_kBoard
/-- info: 'SkewRestorationClock.Compensation.blk_kBoard_antiT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.blk_kBoard_antiT
/-- info: 'SkewRestorationClock.Compensation.blk_kBoard_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.blk_kBoard_eq

-- Compensation.Comp2PairNonspan
/-- info: 'SkewRestorationClock.Compensation.nonspanning_K_residue_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.nonspanning_K_residue_zero

-- Compensation.Comp2PairDiagram
/-- info: 'SkewRestorationClock.Compensation.inv_eq_zero_of_zero_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.inv_eq_zero_of_zero_block
/-- info: 'SkewRestorationClock.Compensation.flag_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.flag_connected
/-- info: 'SkewRestorationClock.Compensation.exists_flagDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.exists_flagDiagram
/-- info: 'SkewRestorationClock.Compensation.exists_flagData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.exists_flagData
/-- info: 'SkewRestorationClock.Compensation.head_flags_nonvanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.head_flags_nonvanishing
/-- info: 'SkewRestorationClock.Compensation.FlagData.coframeNonvanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.FlagData.coframeNonvanishing

-- Compensation.Comp2PairFirstRow
/-- info: 'SkewRestorationClock.Compensation.cleared_residue_entry_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.cleared_residue_entry_eq
/-- info: 'SkewRestorationClock.Compensation.cleared_residue_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.cleared_residue_vanishes
/-- info: 'SkewRestorationClock.Compensation.kMatrix_firstRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.kMatrix_firstRow
/-- info: 'SkewRestorationClock.Compensation.headResidueNative_of_inclusions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headResidueNative_of_inclusions

-- Compensation.Comp2PairAssembly
/-- info: 'SkewRestorationClock.Compensation.headResidueNative_of_native_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headResidueNative_of_native_sum
/-- info: 'SkewRestorationClock.Compensation.unitPole_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.unitPole_K
/-- info: 'SkewRestorationClock.Compensation.pole_dichotomy_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pole_dichotomy_K
/-- info: 'SkewRestorationClock.Compensation.spanning_head_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.spanning_head_native

-- Compensation.Comp2PairProfile
/-- info: 'SkewRestorationClock.Compensation.properPairing_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.properPairing_mono
/-- info: 'SkewRestorationClock.Compensation.properPairing_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.properPairing_weak
/-- info: 'SkewRestorationClock.Compensation.proj_block_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.proj_block_two_sided
/-- info: 'SkewRestorationClock.Compensation.K_sum_of_boards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.K_sum_of_boards
/-- info: 'SkewRestorationClock.Compensation.K_sum_of_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.K_sum_of_profiles

-- Compensation.Comp2PairNativeFinal
/-- info: 'SkewRestorationClock.Compensation.window_diff_of_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.window_diff_of_incl
/-- info: 'SkewRestorationClock.Compensation.headResidueNative_of_boards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.headResidueNative_of_boards
/-- info: 'SkewRestorationClock.Compensation.native_pair_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.native_pair_spanning
/-- info: 'SkewRestorationClock.Compensation.hprod_of_omit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.hprod_of_omit

-- Grid.FreeActionLocChart
/-- info: 'SkewRestorationClock.Grid.locSeries_left_of_border' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_left_of_border
/-- info: 'SkewRestorationClock.Grid.locSeries_right_of_border' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_right_of_border
/-- info: 'SkewRestorationClock.Grid.normalBorder_loc_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.normalBorder_loc_chart_source

-- Grid.FreeActionHeightsT2
/-- info: 'SkewRestorationClock.Grid.t2Src_head1_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.t2Src_head1_free
/-- info: 'SkewRestorationClock.Grid.heightB_t2OuterM_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.heightB_t2OuterM_one

-- Grid.FreeActionChiDef
/-- info: 'SkewRestorationClock.Grid.chi_ne_of_vars_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.chi_ne_of_vars_lt
/-- info: 'SkewRestorationClock.Grid.vars_coeff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.vars_coeff_le
/-- info: 'SkewRestorationClock.Grid.chi_ne_properPadded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.chi_ne_properPadded

-- Grid.FreeActionDirComp
/-- info: 'SkewRestorationClock.Grid.pderiv_of_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.pderiv_of_form
/-- info: 'SkewRestorationClock.Grid.chi_properPadded_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.chi_properPadded_eq
/-- info: 'SkewRestorationClock.Grid.hD_of_gridded_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hD_of_gridded_comp
/-- info: 'SkewRestorationClock.Grid.direction_of_strip_gridded_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.direction_of_strip_gridded_comp

-- Grid.FreeActionTermAction3
/-- info: 'SkewRestorationClock.Grid.actionR0_of_free_action_strip_tm3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_free_action_strip_tm3

-- Grid.FreeActionTermChart3
/-- info: 'SkewRestorationClock.Grid.actionR0_of_chart_free_head_tm3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_chart_free_head_tm3

-- Grid.FreeActionGridQ
/-- info: 'SkewRestorationClock.Grid.gridded_G_endData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.gridded_G_endData
/-- info: 'SkewRestorationClock.Grid.gridded_G_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.gridded_G_comp

-- Grid.FreeActionMarkChoice
/-- info: 'SkewRestorationClock.Grid.gammaPair_rotate_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.gammaPair_rotate_compose
/-- info: 'SkewRestorationClock.Grid.gammaPair_ratio_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.gammaPair_ratio_one
/-- info: 'SkewRestorationClock.Grid.hY_of_endData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hY_of_endData

-- Grid.FreeActionStripReg
/-- info: 'SkewRestorationClock.Grid.entries_floc_of_properMinor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.entries_floc_of_properMinor
/-- info: 'SkewRestorationClock.Grid.floc_coeff_diagU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.floc_coeff_diagU
/-- info: 'SkewRestorationClock.Grid.floc_coeff_gammaPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.floc_coeff_gammaPair
/-- info: 'SkewRestorationClock.Grid.stripGammaReg_of_minors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.stripGammaReg_of_minors
/-- info: 'SkewRestorationClock.Grid.stripGammaReg_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.stripGammaReg_strip

-- Grid.FreeActionStripMinor
/-- info: 'SkewRestorationClock.Grid.stripMinor_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.stripMinor_not_mem
/-- info: 'SkewRestorationClock.Strip.det_jtMatrix_mem_range_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.det_jtMatrix_mem_range_of_cuts
/-- info: 'SkewRestorationClock.Strip.le_iff_of_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.le_iff_of_card_eq
/-- info: 'SkewRestorationClock.Strip.balance_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.balance_of_height
/-- info: 'SkewRestorationClock.Strip.lowLetters_vars_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Strip.lowLetters_vars_le

-- Grid.FreeActionT2Swap
/-- info: 'SkewRestorationClock.Grid.t2SwapChart_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.t2SwapChart_proper
/-- info: 'SkewRestorationClock.Grid.t2Src_hKwin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.t2Src_hKwin
/-- info: 'SkewRestorationClock.Grid.t2Src_hIH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.t2Src_hIH
/-- info: 'SkewRestorationClock.Grid.t2_swap_normalBorder_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.t2_swap_normalBorder_loc
/-- info: 'SkewRestorationClock.Grid.t2_swap_a1_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.t2_swap_a1_layout

-- Grid.FreeActionT2Chain
/-- info: 'SkewRestorationClock.Grid.t2_swap_free_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.t2_swap_free_action

-- Grid.FreeActionLocChart
/-- info: 'SkewRestorationClock.Grid.span_outer_of_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.span_outer_of_occ

-- Grid.FreeActionA1
/-- info: 'SkewRestorationClock.Grid.lem_free_action_a1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_a1

-- Grid.FreeActionA1Rot
/-- info: 'SkewRestorationClock.Grid.lem_free_action_a1_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_a1_rot

-- Grid.FreeActionDirComp
/-- info: 'SkewRestorationClock.Grid.chi_properPadded_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.chi_properPadded_eq_zero

-- Grid.FreeActionAt
/-- info: 'SkewRestorationClock.Grid.lem_free_action_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_at

-- Grid.FreeActionAtEnds
/-- info: 'SkewRestorationClock.Grid.exists_end_row_of_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_end_row_of_case
/-- info: 'SkewRestorationClock.Grid.exists_end_row_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_end_row_kind
/-- info: 'SkewRestorationClock.Grid.hkappa_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hkappa_of_dvd
/-- info: 'SkewRestorationClock.Grid.dvd_schur_rotate_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.dvd_schur_rotate_compose

-- Grid.FreeActionClosedLoc
/-- info: 'SkewRestorationClock.Grid.free_action_final_strip_closed_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.free_action_final_strip_closed_loc
/-- info: 'SkewRestorationClock.Grid.hdir_of_variation_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hdir_of_variation_loc

-- Grid.FreeActionCombined
/-- info: 'SkewRestorationClock.Grid.lem_free_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action

-- Grid.FreeActionAtRot
/-- info: 'SkewRestorationClock.Grid.lem_free_action_at_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_at_rot

-- Grid.FreeActionGriddedS
/-- info: 'SkewRestorationClock.Grid.lem_free_action_gridded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_gridded
/-- info: 'SkewRestorationClock.Grid.lem_calibration_chart_source_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_chart_source_ext
/-- info: 'SkewRestorationClock.Grid.ratioM_eq_ratioP_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.ratioM_eq_ratioP_rotate
/-- info: 'SkewRestorationClock.Grid.extends_of_freeNative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.extends_of_freeNative

-- Grid.FreeActionCombined
/-- info: 'SkewRestorationClock.Grid.FreeHeadAction.congr_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.FreeHeadAction.congr_width

-- Grid.FreeActionAll
/-- info: 'SkewRestorationClock.Grid.lem_free_action_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_fwd
/-- info: 'SkewRestorationClock.Grid.lem_free_action_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_all

-- Grid.FreeActionAllTurn
/-- info: 'SkewRestorationClock.Grid.lem_free_action_all_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_all_turn

-- Grid.FreeActionNativeWords
/-- info: 'SkewRestorationClock.Grid.exists_outer_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_outer_bits
/-- info: 'SkewRestorationClock.Grid.slot_pair_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.slot_pair_sub
/-- info: 'SkewRestorationClock.Grid.freeNative_of_headLists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.freeNative_of_headLists

-- Grid.FreeActionNativeRows
/-- info: 'SkewRestorationClock.Grid.freeHead_lists_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.freeHead_lists_native
/-- info: 'SkewRestorationClock.Grid.freeNative_of_action_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.freeNative_of_action_dev
/-- info: 'SkewRestorationClock.Grid.freeNative_of_action_dev_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.freeNative_of_action_dev_w

-- Grid.FreeActionA1
/-- info: 'SkewRestorationClock.Grid.lem_free_action_a1_tied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_a1_tied

-- Grid.FreeActionA1Rot
/-- info: 'SkewRestorationClock.Grid.lem_free_action_a1_rot_tied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_a1_rot_tied

-- Grid.FreeActionAt
/-- info: 'SkewRestorationClock.Grid.lem_free_action_at_tied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_at_tied

-- Grid.FreeActionAtRot
/-- info: 'SkewRestorationClock.Grid.lem_free_action_at_rot_tied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_at_rot_tied

-- Grid.FreeActionTied
/-- info: 'SkewRestorationClock.Grid.lem_free_action_tied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_tied
/-- info: 'SkewRestorationClock.Grid.lem_free_action_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_native

-- Grid.FreeActionNativeAll
/-- info: 'SkewRestorationClock.Grid.lem_free_action_native_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_native_all

-- Grid.FreeActionNativeN20
/-- info: 'SkewRestorationClock.Grid.n20_free_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_free_native

-- Grid.FreeActionNativeClosed
/-- info: 'SkewRestorationClock.Grid.lem_free_action_native_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_native_closed

-- Grid.FreeActionNativeN20
/-- info: 'SkewRestorationClock.Grid.n20_free_native_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_free_native_closed

-- Grid.FreeActionNativeN11
/-- info: 'SkewRestorationClock.Grid.n11_no_large_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n11_no_large_comp

-- Grid.FreeActionCoveredOpp
/-- info: 'SkewRestorationClock.Grid.mirror_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.mirror_covered
/-- info: 'SkewRestorationClock.Grid.freeHead_bound_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.freeHead_bound_cuts
/-- info: 'SkewRestorationClock.Grid.lem_free_action_native_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_native_fwd
/-- info: 'SkewRestorationClock.Grid.lem_free_action_native_of_coveredOpp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_native_of_coveredOpp
/-- info: 'SkewRestorationClock.Grid.n20_head1_opposite_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_head1_opposite_covered

-- Grid.FreeActionPairedDev
/-- info: 'SkewRestorationClock.Grid.headDev_zero_iff_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.headDev_zero_iff_rows
/-- info: 'SkewRestorationClock.Grid.headDev_zero_of_pairedSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.headDev_zero_of_pairedSum
/-- info: 'SkewRestorationClock.Grid.lem_free_action_native_of_pairedSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_native_of_pairedSum

-- Grid.FreeActionSourceDev
/-- info: 'SkewRestorationClock.Grid.source_headDev_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.source_headDev_zero

-- Grid.FreeActionPairedAuto
/-- info: 'SkewRestorationClock.Grid.blk_projOp_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.blk_projOp_cast
/-- info: 'SkewRestorationClock.Grid.pairedSumAt_of_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.pairedSumAt_of_profiles
/-- info: 'SkewRestorationClock.Grid.lem_free_action_native_of_turned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_native_of_turned

-- Grid.FreeActionTurnedCell
/-- info: 'SkewRestorationClock.Grid.headDev_turned_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.headDev_turned_of_cell
/-- info: 'SkewRestorationClock.Grid.lem_free_action_native_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_native_of_cell
/-- info: 'SkewRestorationClock.Grid.n20_free_native_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_free_native_of_cell

-- Grid.FreeActionComponentFlags
/-- info: 'SkewRestorationClock.Grid.flags_of_window_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.flags_of_window_words
/-- info: 'SkewRestorationClock.Grid.component_flags_of_childData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.component_flags_of_childData
/-- info: 'SkewRestorationClock.Grid.lem_free_action_native_of_oneCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_native_of_oneCell
/-- info: 'SkewRestorationClock.Grid.n20_free_native_of_oneCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_free_native_of_oneCell

-- Grid.FreeActionMirrorEnd
/-- info: 'SkewRestorationClock.Grid.largeComp_end_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.largeComp_end_lt
/-- info: 'SkewRestorationClock.Grid.mirror_end_of_a1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.mirror_end_of_a1
/-- info: 'SkewRestorationClock.Grid.lem_free_action_native_a1_oneCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_native_a1_oneCell

-- Grid.CompStartGen
/-- info: 'SkewRestorationClock.Grid.isCut_compInv_of_board_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.isCut_compInv_of_board_gen
/-- info: 'SkewRestorationClock.Grid.first_head_rows_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.first_head_rows_gen
/-- info: 'SkewRestorationClock.Grid.properP_block_eq_initial_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.properP_block_eq_initial_gen
/-- info: 'SkewRestorationClock.Grid.start_rows_initial_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.start_rows_initial_gen

-- Grid.FreeActionTurnedComp
/-- info: 'SkewRestorationClock.Grid.headDev_turned_of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.headDev_turned_of_comp

-- Grid.FreeActionNativeEnd
/-- info: 'SkewRestorationClock.Grid.lem_free_action_native_of_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_native_of_end
/-- info: 'SkewRestorationClock.Grid.lem_free_action_native_a1_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_native_a1_covered

-- Grid.FreeActionNativeEndT2
/-- info: 'SkewRestorationClock.Grid.t2_free_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.t2_free_native

-- Grid.CoveredTurnedEnd
/-- info: 'SkewRestorationClock.Grid.component_flags_of_windowsAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.component_flags_of_windowsAgree
/-- info: 'SkewRestorationClock.Grid.windowsAgree_component_of_childData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.windowsAgree_component_of_childData
/-- info: 'SkewRestorationClock.Grid.coveredTurnedDevEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.coveredTurnedDevEnd
/-- info: 'SkewRestorationClock.Grid.coveredTurnedDev_of_end_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.coveredTurnedDev_of_end_rest

-- Grid.CoveredTurnedEndIH
/-- info: 'SkewRestorationClock.Grid.coveredTurnedDevEndIH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.coveredTurnedDevEndIH

-- Grid.TwistRows
/-- info: 'SkewRestorationClock.Grid.twist_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.twist_rows

-- Grid.InteriorRows
/-- info: 'SkewRestorationClock.Grid.head_rows_eq_properP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.head_rows_eq_properP
/-- info: 'SkewRestorationClock.Grid.properP_eq_twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.properP_eq_twist
/-- info: 'SkewRestorationClock.Grid.interior_rows_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.interior_rows_of_inputs

-- Grid.FreeActionTurnedInterior
/-- info: 'SkewRestorationClock.Grid.headDev_turned_interior_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.headDev_turned_interior_of_inputs

-- Grid.CoveredTurnedInd
/-- info: 'SkewRestorationClock.Grid.coveredTurnedDevInd_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.coveredTurnedDevInd_end
/-- info: 'SkewRestorationClock.Grid.coveredTurnedDevInd_of_end_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.coveredTurnedDevInd_of_end_rest

-- Grid.CompInvBoard
/-- info: 'SkewRestorationClock.Grid.blk_compInv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.blk_compInv_eq

-- Grid.ChildProjWindow
/-- info: 'SkewRestorationClock.Grid.childProj_left_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.childProj_left_zero
/-- info: 'SkewRestorationClock.Grid.childProj_right_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.childProj_right_zero
/-- info: 'SkewRestorationClock.Grid.blk_childProj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.blk_childProj_eq

-- Grid.ChildProjTurn
/-- info: 'SkewRestorationClock.Grid.blk_blk_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.blk_blk_sub
/-- info: 'SkewRestorationClock.Grid.compInv_antiT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.compInv_antiT
/-- info: 'SkewRestorationClock.Grid.child_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.child_facts

-- Grid.ChartSourceAny
/-- info: 'SkewRestorationClock.Grid.chart_rows_initial_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.chart_rows_initial_any
/-- info: 'SkewRestorationClock.Grid.chart_noLaterRows_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.chart_noLaterRows_any

-- Grid.FreeActionTurnedChild
/-- info: 'SkewRestorationClock.Grid.headDev_turned_interior_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.headDev_turned_interior_of_chart

-- Grid.GriddedQuotient
/-- info: 'SkewRestorationClock.Grid.constantCoeff_turnedUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.constantCoeff_turnedUnit
/-- info: 'SkewRestorationClock.Grid.gridded_quotient_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.gridded_quotient_of_strip

-- Grid.FreeActionTurnedFinal
/-- info: 'SkewRestorationClock.Grid.headDev_turned_interior_of_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.headDev_turned_interior_of_trial

-- Grid.CoveredTurnedInterior
/-- info: 'SkewRestorationClock.Grid.eq_translate_of_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.eq_translate_of_words
/-- info: 'SkewRestorationClock.Grid.coveredTurnedDevInd_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.coveredTurnedDevInd_interior

-- Grid.CoveredTurnedCases
/-- info: 'SkewRestorationClock.Grid.coveredTurnedDevIndCov_of_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.coveredTurnedDevIndCov_of_start

-- Grid.CoveredTurnedCov
/-- info: 'SkewRestorationClock.Grid.cuts_of_no_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.cuts_of_no_large
/-- info: 'SkewRestorationClock.Grid.coveredTurnedDevInd_of_cov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.coveredTurnedDevInd_of_cov
/-- info: 'SkewRestorationClock.Grid.coveredTurnedDevInd_of_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.coveredTurnedDevInd_of_start

-- Grid.FreeActionTermKappa
/-- info: 'SkewRestorationClock.Grid.termKappa_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.termKappa_small
/-- info: 'SkewRestorationClock.Grid.exists_termDataStrip_of_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_termDataStrip_of_schur
/-- info: 'SkewRestorationClock.Grid.not_termKappa_small_of_span_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.not_termKappa_small_of_span_one
/-- info: 'SkewRestorationClock.Grid.locSeries_termChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_termChild
/-- info: 'SkewRestorationClock.Grid.locSeries_diagU_of_span_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_diagU_of_span_le
/-- info: 'SkewRestorationClock.Grid.fLoc_of_derivation_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.fLoc_of_derivation_zero
/-- info: 'SkewRestorationClock.Grid.valueV_top_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.valueV_top_small
/-- info: 'SkewRestorationClock.Grid.not_dvd_of_der_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.not_dvd_of_der_eq
/-- info: 'SkewRestorationClock.Grid.termStrip_alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.termStrip_alpha
/-- info: 'SkewRestorationClock.Grid.properDet_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.properDet_not_dvd
/-- info: 'SkewRestorationClock.Grid.locSeries_unitU_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_unitU_proper
/-- info: 'SkewRestorationClock.Grid.coeff_span_one_coarse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.coeff_span_one_coarse
/-- info: 'SkewRestorationClock.Grid.hasPhases_fst_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hasPhases_fst_unique
/-- info: 'SkewRestorationClock.Grid.LetterFree.floc_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.LetterFree.floc_inv
/-- info: 'SkewRestorationClock.Grid.schur_cellProfile_of_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.schur_cellProfile_of_translate
/-- info: 'SkewRestorationClock.Grid.schur_dvd_of_cells_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.schur_dvd_of_cells_translate
/-- info: 'SkewRestorationClock.Grid.schur_dvd_occ_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.schur_dvd_occ_composite

-- Grid.FreeActionTermReg
/-- info: 'SkewRestorationClock.Grid.reg_terminalFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.reg_terminalFactor
/-- info: 'SkewRestorationClock.Grid.floc_termL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.floc_termL
/-- info: 'SkewRestorationClock.Grid.locSeries_diagU_rowStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_diagU_rowStrip
/-- info: 'SkewRestorationClock.Grid.termStrip_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.termStrip_grid
/-- info: 'SkewRestorationClock.Grid.properDet_mem_supported_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.properDet_mem_supported_of_heights
/-- info: 'SkewRestorationClock.Grid.not_dvd_of_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.not_dvd_of_supported

-- Grid.FreeActionLfExtend
/-- info: 'SkewRestorationClock.Grid.mulVec_eq_zero_of_letterFree_lamVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.mulVec_eq_zero_of_letterFree_lamVec

-- Grid.FreeActionStripFree
/-- info: 'SkewRestorationClock.Grid.neutralHead_letterFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.neutralHead_letterFree
/-- info: 'SkewRestorationClock.Grid.rho_ratio_strip_letterFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.rho_ratio_strip_letterFree

-- Grid.FreeActionClosedLf
/-- info: 'SkewRestorationClock.Grid.free_action_of_strip_lf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.free_action_of_strip_lf
/-- info: 'SkewRestorationClock.Grid.free_action_final_strip_closed_lf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.free_action_final_strip_closed_lf

-- Grid.FreeActionChartLf
/-- info: 'SkewRestorationClock.Grid.actionR0_of_free_action_strip_lf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_free_action_strip_lf

-- Grid.FreeActionLocSeries
/-- info: 'SkewRestorationClock.Grid.locSeries_unitU_of_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_unitU_of_cut
/-- info: 'SkewRestorationClock.Grid.locSeries_board_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_board_head
/-- info: 'SkewRestorationClock.Grid.locSeries_diagU_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_diagU_head
/-- info: 'SkewRestorationClock.Grid.hloc_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hloc_of_heights

-- Grid.FreeActionLowEnds
/-- info: 'SkewRestorationClock.Grid.lowEnds_of_headLists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lowEnds_of_headLists
/-- info: 'SkewRestorationClock.Grid.lowEnds_of_windowsAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lowEnds_of_windowsAgree
/-- info: 'SkewRestorationClock.Grid.headLists_ends_compose_of_windowsAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.headLists_ends_compose_of_windowsAgree

-- Grid.FreeActionInlLf
/-- info: 'SkewRestorationClock.Grid.actionR0_of_free_action_strip_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_free_action_strip_inl

-- Grid.FreeActionEndData
/-- info: 'SkewRestorationClock.Grid.exists_endData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_endData
/-- info: 'SkewRestorationClock.Grid.EndData.exists_turn_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.EndData.exists_turn_inverse

-- Grid.FreeActionGridThrough
/-- info: 'SkewRestorationClock.Grid.gridded_through_S_both_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.gridded_through_S_both_reads
/-- info: 'SkewRestorationClock.Grid.gridded_through_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.gridded_through_of_free

-- Grid.FreeActionNeutralPair
/-- info: 'SkewRestorationClock.Grid.neutral_pair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.neutral_pair_eq

-- Grid.FreeActionNative
/-- info: 'SkewRestorationClock.Grid.hnat_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hnat_core

-- Grid.FreeActionChildLf
/-- info: 'SkewRestorationClock.Grid.actionR0_of_free_action_strip_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_free_action_strip_child

-- Grid.FreeActionInrLf
/-- info: 'SkewRestorationClock.Grid.actionR0_of_free_action_strip_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_free_action_strip_inr

-- Grid.FreeActionEndData
/-- info: 'SkewRestorationClock.Grid.exists_termDataStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_termDataStrip

-- Grid.FreeActionNbChart
/-- info: 'SkewRestorationClock.Grid.normalBorder_chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.normalBorder_chart_source

-- Grid.FreeActionSumsEr
/-- info: 'SkewRestorationClock.Grid.hsum_unequal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hsum_unequal
/-- info: 'SkewRestorationClock.Grid.neutralHead_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.neutralHead_zero_eq
/-- info: 'SkewRestorationClock.Grid.neutralHeadTurn_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.neutralHeadTurn_zero_eq

-- Grid.FreeActionClosedEr
/-- info: 'SkewRestorationClock.Grid.free_action_final_strip_closed_er' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.free_action_final_strip_closed_er

-- Grid.FreeActionChildEr
/-- info: 'SkewRestorationClock.Grid.actionR0_of_free_action_strip_child_er' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_free_action_strip_child_er

-- Grid.FreeActionPrefix
/-- info: 'SkewRestorationClock.Grid.locSeries_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_prefix
/-- info: 'SkewRestorationClock.Grid.locSeries_prefix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_prefix_le
/-- info: 'SkewRestorationClock.Grid.locSeries_diagU_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_diagU_prefix

-- Grid.FreeActionChartAssembly
/-- info: 'SkewRestorationClock.Grid.exists_endData_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_endData_row
/-- info: 'SkewRestorationClock.Grid.actionR0_of_chart_free_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_chart_free_head
/-- info: 'SkewRestorationClock.Grid.hlocY_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hlocY_of_heights

-- Grid.FreeActionA1Layout
/-- info: 'SkewRestorationClock.Grid.a1_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.a1_layout

-- Grid.FreeActionGammaLow
/-- info: 'SkewRestorationClock.Grid.low_eq_of_gridded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.low_eq_of_gridded
/-- info: 'SkewRestorationClock.Grid.hWL_of_gridded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hWL_of_gridded

-- Grid.FreeActionSumsSwap
/-- info: 'SkewRestorationClock.Grid.hsum_swapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hsum_swapped

-- Grid.FreeActionClosedEr2
/-- info: 'SkewRestorationClock.Grid.free_action_final_strip_closed_er2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.free_action_final_strip_closed_er2

-- Grid.FreeActionChildEr2
/-- info: 'SkewRestorationClock.Grid.actionR0_of_free_action_strip_child_er2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_free_action_strip_child_er2

-- Grid.FreeActionTermClosed2
/-- info: 'SkewRestorationClock.Grid.free_action_final_strip_closed_tm2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.free_action_final_strip_closed_tm2

-- Grid.FreeActionTermAction2
/-- info: 'SkewRestorationClock.Grid.actionR0_of_free_action_strip_tm2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_free_action_strip_tm2

-- Grid.FreeActionTurnedLoc
/-- info: 'SkewRestorationClock.Grid.diagU_rotate_compose_turned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.diagU_rotate_compose_turned
/-- info: 'SkewRestorationClock.Grid.locSeries_prefix_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_prefix_turn
/-- info: 'SkewRestorationClock.Grid.locSeries_diagU_prefix_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_diagU_prefix_turn
/-- info: 'SkewRestorationClock.Grid.locSeries_compProfile_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_compProfile_unit
/-- info: 'SkewRestorationClock.Grid.locSeries_compProfile_unit_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_compProfile_unit_turn
/-- info: 'SkewRestorationClock.Grid.locSeries_diagU_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_diagU_comp
/-- info: 'SkewRestorationClock.Grid.locSeries_diagU_comp_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_diagU_comp_turn

-- Grid.FreeActionTermEnds
/-- info: 'SkewRestorationClock.Grid.childStrip_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.childStrip_rotate
/-- info: 'SkewRestorationClock.Grid.free_action_of_strip_lf_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.free_action_of_strip_lf_small
/-- info: 'SkewRestorationClock.Grid.free_action_of_child_lf_tm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.free_action_of_child_lf_tm
/-- info: 'SkewRestorationClock.Grid.hYL_of_endData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hYL_of_endData
/-- info: 'SkewRestorationClock.Grid.hYR_of_endData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hYR_of_endData

-- Grid.FreeActionTermClosed
/-- info: 'SkewRestorationClock.Grid.hdir_of_variation_tm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hdir_of_variation_tm
/-- info: 'SkewRestorationClock.Grid.free_action_final_strip_closed_tm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.free_action_final_strip_closed_tm

-- Grid.FreeActionTermAction
/-- info: 'SkewRestorationClock.Grid.hD_of_gridded_tm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hD_of_gridded_tm
/-- info: 'SkewRestorationClock.Grid.actionR0_of_free_action_strip_tm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_free_action_strip_tm

-- Grid.FreeActionTermDir
/-- info: 'SkewRestorationClock.Grid.endDir_child_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.endDir_child_gen
/-- info: 'SkewRestorationClock.Grid.hY_inr_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hY_inr_gen

-- Grid.FreeActionTermChart
/-- info: 'SkewRestorationClock.Grid.exists_termDataStrip_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_termDataStrip_row
/-- info: 'SkewRestorationClock.Grid.exists_end_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_end_row
/-- info: 'SkewRestorationClock.Grid.hnb_of_ends_tm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hnb_of_ends_tm
/-- info: 'SkewRestorationClock.Grid.hloc_of_signals_tm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hloc_of_signals_tm
/-- info: 'SkewRestorationClock.Grid.actionR0_of_chart_free_head_tm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_chart_free_head_tm

-- Grid.FreeActionTermEnds
/-- info: 'SkewRestorationClock.Grid.direction_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.direction_mono

-- Grid.FreeActionTermAction
/-- info: 'SkewRestorationClock.Grid.direction_of_strip_gridded_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.direction_of_strip_gridded_ext

-- Grid.FreeActionTermKinds
/-- info: 'SkewRestorationClock.Grid.dir_of_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.dir_of_kind
/-- info: 'SkewRestorationClock.Grid.hY_of_kinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hY_of_kinds

-- Grid.FreeActionTermSpanOne
/-- info: 'SkewRestorationClock.Grid.not_fsmall_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.not_fsmall_one
/-- info: 'SkewRestorationClock.Grid.not_termData_span_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.not_termData_span_one
/-- info: 'SkewRestorationClock.Grid.not_termDataStrip_span_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.not_termDataStrip_span_one
/-- info: 'SkewRestorationClock.Grid.n20_child_not_termData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_child_not_termData

-- Grid.FreeActionTermKinds
/-- info: 'SkewRestorationClock.Grid.hY_of_kinds_lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hY_of_kinds_lam

-- Grid.FreeActionTermCell
/-- info: 'SkewRestorationClock.Grid.dlog_own_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.dlog_own_terminal

-- Grid.FreeActionStripEndClosed
/-- info: 'SkewRestorationClock.Grid.free_action_final_strip_closed_se' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.free_action_final_strip_closed_se
/-- info: 'SkewRestorationClock.Grid.hdir_of_variation_se' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hdir_of_variation_se

-- Grid.FreeActionStripEndAction
/-- info: 'SkewRestorationClock.Grid.hD_of_gridded_se' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hD_of_gridded_se
/-- info: 'SkewRestorationClock.Grid.actionR0_of_free_action_strip_se' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_free_action_strip_se

-- Grid.FreeActionStripEndChart
/-- info: 'SkewRestorationClock.Grid.hnb_of_ends_se' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hnb_of_ends_se
/-- info: 'SkewRestorationClock.Grid.hloc_of_signals_se' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hloc_of_signals_se
/-- info: 'SkewRestorationClock.Grid.actionR0_of_chart_free_head_se' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.actionR0_of_chart_free_head_se

-- Grid.FreeActionStripEnd
/-- info: 'SkewRestorationClock.Grid.StripEnd.facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.StripEnd.facts
/-- info: 'SkewRestorationClock.Grid.StripEnd.rotate_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.StripEnd.rotate_phases
/-- info: 'SkewRestorationClock.Grid.StripEnd.constantCoeff_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.StripEnd.constantCoeff_U

-- Grid.FreeActionTermCell
/-- info: 'SkewRestorationClock.Grid.ownChild_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.ownChild_dir

-- Grid.FreeActionNested
/-- info: 'SkewRestorationClock.Grid.nested_padded_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.nested_padded_inverse

-- Grid.FreeActionNestedUnit
/-- info: 'SkewRestorationClock.Grid.extM_padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.extM_padded
/-- info: 'SkewRestorationClock.Grid.truncM_padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.truncM_padded
/-- info: 'SkewRestorationClock.Grid.nested_unit_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.nested_unit_diff

-- Unlocated
/-- info: 'SkewRestorationClock.Grid.StripEnd.ofTerminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.StripEnd.ofTerminal

-- Grid.FreeActionCellRegular
/-- info: 'SkewRestorationClock.Grid.letterFree_padded_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.letterFree_padded_lt
/-- info: 'SkewRestorationClock.Grid.fsmall_chidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.fsmall_chidef

-- Grid.FreeActionNestedUnit
/-- info: 'SkewRestorationClock.Grid.coeff_unitU_trunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.coeff_unitU_trunc

-- Grid.FreeActionNestWords
/-- info: 'SkewRestorationClock.Grid.mem_image_properCol_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.mem_image_properCol_word
/-- info: 'SkewRestorationClock.Grid.mem_image_properRow_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.mem_image_properRow_word
/-- info: 'SkewRestorationClock.Grid.nesting_of_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.nesting_of_words

-- Grid.FreeActionN20Nesting
/-- info: 'SkewRestorationClock.Grid.n20_span_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_span_cell
/-- info: 'SkewRestorationClock.Grid.n20_span_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_span_strip
/-- info: 'SkewRestorationClock.Grid.n20_nesting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_nesting
/-- info: 'SkewRestorationClock.Grid.n20_span_cell_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_span_cell_rot
/-- info: 'SkewRestorationClock.Grid.n20_span_strip_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_span_strip_rot
/-- info: 'SkewRestorationClock.Grid.n20_nesting_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_nesting_rot
/-- info: 'SkewRestorationClock.Grid.hφ_of_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hφ_of_component

-- Grid.FreeActionN20Child
/-- info: 'SkewRestorationClock.Grid.n20_pairCell_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_pairCell_cells
/-- info: 'SkewRestorationClock.Grid.n20_pairCell_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_pairCell_pos
/-- info: 'SkewRestorationClock.Grid.n20_terminalChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_terminalChild
/-- info: 'SkewRestorationClock.Grid.n20_pairCellRot_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_pairCellRot_cells
/-- info: 'SkewRestorationClock.Grid.n20_terminalChild_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_terminalChild_rot

-- Grid.FreeActionStripEndReg
/-- info: 'SkewRestorationClock.Grid.StripEnd.stripGammaReg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.StripEnd.stripGammaReg

-- Grid.FreeActionN20Layout
/-- info: 'SkewRestorationClock.Grid.n20_layout_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_layout_cuts
/-- info: 'SkewRestorationClock.Grid.n20_loc_board' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_loc_board
/-- info: 'SkewRestorationClock.Grid.locSeries_diagU_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.locSeries_diagU_terminal

-- Grid.FreeActionCellNesting
/-- info: 'SkewRestorationClock.Grid.slotHead_cell_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.slotHead_cell_strip
/-- info: 'SkewRestorationClock.Grid.cell_word_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.cell_word_facts
/-- info: 'SkewRestorationClock.Grid.cell_nesting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.cell_nesting

-- Grid.FreeActionT1Layout
/-- info: 'SkewRestorationClock.Grid.t1_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.t1_layout

-- Grid.FreeActionCellComp
/-- info: 'SkewRestorationClock.Grid.compProfile_schur_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.compProfile_schur_occ
/-- info: 'SkewRestorationClock.Grid.hφ_of_component_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hφ_of_component_sign
/-- info: 'SkewRestorationClock.Grid.hφ_of_component_sign_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hφ_of_component_sign_rot

-- Grid.FreeActionCellEnds
/-- info: 'SkewRestorationClock.Grid.exists_cellEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_cellEnd
/-- info: 'SkewRestorationClock.Grid.exists_parentEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_parentEnd
/-- info: 'SkewRestorationClock.Grid.exists_end_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_end_kind

-- Grid.FreeActionCellGrid
/-- info: 'SkewRestorationClock.Grid.gridded_G_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.gridded_G_cell

-- Grid.FreeActionCell
/-- info: 'SkewRestorationClock.Grid.span_occ_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.span_occ_comp
/-- info: 'SkewRestorationClock.Grid.lem_free_action_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_cell

-- Grid.FreeActionCellN20
/-- info: 'SkewRestorationClock.Grid.pairMate_head1_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.pairMate_head1_free
/-- info: 'SkewRestorationClock.Grid.n20_free_action_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_free_action_cell

-- Grid.FreeActionSwap
/-- info: 'SkewRestorationClock.Grid.swap_padded_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.swap_padded_inverse
/-- info: 'SkewRestorationClock.Grid.unit_diff_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.unit_diff_of_rel
/-- info: 'SkewRestorationClock.Grid.swap_unit_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.swap_unit_diff

-- Grid.FreeActionCellSwap
/-- info: 'SkewRestorationClock.Grid.slotHead_cell_strip_ac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.slotHead_cell_strip_ac
/-- info: 'SkewRestorationClock.Grid.cell_word_facts_ac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.cell_word_facts_ac
/-- info: 'SkewRestorationClock.Grid.eq_unit_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.eq_unit_diff
/-- info: 'SkewRestorationClock.Grid.swap_of_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.swap_of_words
/-- info: 'SkewRestorationClock.Grid.eq_of_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.eq_of_words
/-- info: 'SkewRestorationClock.Grid.cell_unit_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.cell_unit_rel

-- Unlocated
/-- info: 'SkewRestorationClock.Grid.cellChildU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.cellChildU

-- Grid.FreeActionCellU
/-- info: 'SkewRestorationClock.Grid.cellChildU_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.cellChildU_regular

-- Grid.FreeActionCellN20Rot
/-- info: 'SkewRestorationClock.Grid.pair_hIH_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.pair_hIH_any
/-- info: 'SkewRestorationClock.Grid.pairRotChart_chartOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.pairRotChart_chartOf
/-- info: 'SkewRestorationClock.Grid.pairMate_rot_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.pairMate_rot_windows
/-- info: 'SkewRestorationClock.Grid.n20_free_action_cell_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.n20_free_action_cell_rot

-- Grid.FreeActionCellW0
/-- info: 'SkewRestorationClock.Probes.w0S_comp_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.w0S_comp_unique
/-- info: 'SkewRestorationClock.Probes.w0_free_action_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Probes.w0_free_action_cell

-- Grid.FreeActionCell
/-- info: 'SkewRestorationClock.Grid.lem_free_action_cell_core_tied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_cell_core_tied
/-- info: 'SkewRestorationClock.Grid.lem_free_action_cell_tied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_cell_tied

-- Cell.AdmCellEitherFinalK
/-- info: 'SkewRestorationClock.Cell.prop_admission_cell_either_final'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.prop_admission_cell_either_final'

-- Cell.OneStartN2
/-- info: 'SkewRestorationClock.Cell.p4K'_windowsAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4K'_windowsAgree
/-- info: 'SkewRestorationClock.Cell.p4K'_Kwin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4K'_Kwin

-- Cell.CornerChi
/-- info: 'SkewRestorationClock.Cell.corner_inv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.corner_inv_eq
/-- info: 'SkewRestorationClock.Cell.corner_eq_of_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.corner_eq_of_schur_eq

-- Cell.CellCorner
/-- info: 'SkewRestorationClock.Cell.source_comp_to_mate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.source_comp_to_mate
/-- info: 'SkewRestorationClock.Cell.hκ_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hκ_of_cells
/-- info: 'SkewRestorationClock.Cell.cellBlocksCount_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.cellBlocksCount_of_cells

-- Cell.LemCellBlocksPaper
/-- info: 'SkewRestorationClock.Cell.lem_cell_blocks_paper_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_cell_blocks_paper_all

-- Cell.StartsInstanceP4
/-- info: 'SkewRestorationClock.Cell.p4_cell_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4_cell_corner
/-- info: 'SkewRestorationClock.Cell.p4_cellBlocksCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4_cellBlocksCount

-- Cell.FreeFirstExist
/-- info: 'SkewRestorationClock.Cell.hFreeP_of_exists_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hFreeP_of_exists_cell
/-- info: 'SkewRestorationClock.Cell.hFreeT_of_exists_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hFreeT_of_exists_cell

-- Cell.LemCellBlocksPaperFinal
/-- info: 'SkewRestorationClock.Cell.lem_cell_blocks_paper_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_cell_blocks_paper_final

-- Cell.BothFreeHeights
/-- info: 'SkewRestorationClock.Cell.both_free_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.both_free_heights

-- Cell.OneStartExist
/-- info: 'SkewRestorationClock.Cell.p4_hFreeT_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4_hFreeT_exists
/-- info: 'SkewRestorationClock.Cell.p4_hFreeP_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4_hFreeP_exists

-- Cell.BothFreeSource
/-- info: 'SkewRestorationClock.Cell.bfSrc_classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.bfSrc_classify

-- Cell.BothFreeCell
/-- info: 'SkewRestorationClock.Cell.bfSrc_Kwin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.bfSrc_Kwin
/-- info: 'SkewRestorationClock.Cell.bfSrc_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.bfSrc_words
/-- info: 'SkewRestorationClock.Cell.p4K'_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.p4K'_cuts

-- Cell.BothFreeInstance
/-- info: 'SkewRestorationClock.Cell.bf_lem_cell_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.bf_lem_cell_blocks

-- Cell.BothFreeParts
/-- info: 'SkewRestorationClock.Cell.bf_freeFirst_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.bf_freeFirst_plus
/-- info: 'SkewRestorationClock.Cell.bf_freeFirst_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.bf_freeFirst_minus
/-- info: 'SkewRestorationClock.Cell.bf_cellBlocksAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.bf_cellBlocksAt
/-- info: 'SkewRestorationClock.Cell.bf_freeHeadCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.bf_freeHeadCuts
/-- info: 'SkewRestorationClock.Cell.bf_cellBlocksCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.bf_cellBlocksCount
/-- info: 'SkewRestorationClock.Cell.bf_source_cellBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.bf_source_cellBlocks

-- Cell.PrivateCellCalibration
/-- info: 'SkewRestorationClock.Grid.hIH_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.hIH_of_cells
/-- info: 'SkewRestorationClock.Grid.privateCalibrationInputs_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.privateCalibrationInputs_of_cells
/-- info: 'SkewRestorationClock.Grid.privateReturnFinal_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.privateReturnFinal_of_cells
/-- info: 'SkewRestorationClock.Grid.privateReturnFinalW_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.privateReturnFinalW_of_cells

-- Cell.PrivateReturnInd
/-- info: 'SkewRestorationClock.Grid.adm_of_propAdmissionInd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.adm_of_propAdmissionInd
/-- info: 'SkewRestorationClock.Grid.privateReturnFinal_of_cells_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.privateReturnFinal_of_cells_ind
/-- info: 'SkewRestorationClock.Grid.privateReturnFinalW_of_cells_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.privateReturnFinalW_of_cells_ind

-- Cell.ExtensionCalibrationInd
/-- info: 'SkewRestorationClock.Grid.lem_extension_of_cells_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_extension_of_cells_ind
/-- info: 'SkewRestorationClock.Grid.lem_calibration_of_cells_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_calibration_of_cells_ind

-- Compensation.Comp2PairZeroCorner
/-- info: 'SkewRestorationClock.Compensation.nonspanning_flags_residue_zero'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.nonspanning_flags_residue_zero'
/-- info: 'SkewRestorationClock.Compensation.nonspanning_K_residue_zero'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.nonspanning_K_residue_zero'
/-- info: 'SkewRestorationClock.Compensation.pole_dichotomy_K'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.pole_dichotomy_K'

-- Grid.FreeActionSourceDev
/-- info: 'SkewRestorationClock.Grid.lem_free_action_native_of_pairedSum'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.lem_free_action_native_of_pairedSum'

-- Unlocated
/-- info: 'SkewRestorationClock.Grid.cellChild'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.cellChild'

-- Grid.FreeActionCellRegular
/-- info: 'SkewRestorationClock.Grid.cellChild'_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.cellChild'_regular

-- Unlocated
/-- info: 'SkewRestorationClock.Grid.StripEnd.ofTerminal'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.StripEnd.ofTerminal'
/-- info: 'SkewRestorationClock.Grid.StripEnd.ofTerminalU'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.StripEnd.ofTerminalU'

-- Compensation.Comp2PairProd, Comp2PairReflect (no choice principle used)
/-- info: 'SkewRestorationClock.Compensation.der_toeplitz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.der_toeplitz
/-- info: 'SkewRestorationClock.Compensation.toeplitzLower_entry_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.toeplitzLower_entry_map
/-- info: 'SkewRestorationClock.Compensation.toeplitzLower_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.toeplitzLower_map
/-- info: 'SkewRestorationClock.Compensation.eq_unit_of_firstRow_antiT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.eq_unit_of_firstRow_antiT

-- Cell.SourceHeadLast
/-- info: 'SkewRestorationClock.Cell.hFreeP_of_border_data'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.hFreeP_of_border_data'

-- Cell.TotalsClosed
/-- info: 'SkewRestorationClock.Cell.propAdmission_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.propAdmission_unconditional

-- Compensation.TwoMarkEnterChart
/-- info: 'SkewRestorationClock.Compensation.entering_edge_of_selected_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.entering_edge_of_selected_layout

-- HeadlineProofs
/-- info: 'SkewRestorationClock.Domino.lem_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_ceiling
/-- info: 'SkewRestorationClock.Domino.lem_component_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_component_copy
/-- info: 'SkewRestorationClock.Domino.lem_component_copy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_component_copy_bound
/-- info: 'SkewRestorationClock.Domino.lem_fixed_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_fixed_cost
/-- info: 'SkewRestorationClock.Domino.lem_joint_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_joint_transfer
/-- info: 'SkewRestorationClock.Domino.lem_lift_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_lift_horizon
/-- info: 'SkewRestorationClock.Domino.lem_order_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_order_two
/-- info: 'SkewRestorationClock.Domino.lem_ordered_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_ordered_step
/-- info: 'SkewRestorationClock.Domino.lem_red_supply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_red_supply
/-- info: 'SkewRestorationClock.Domino.lem_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_signed
/-- info: 'SkewRestorationClock.Domino.lem_smaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_smaller

-- Grid.TwoMarkGlue
/-- info: 'SkewRestorationClock.Grid.exists_mark_of_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.exists_mark_of_induction

-- Grid.TwoMarkNativeFinal
/-- info: 'SkewRestorationClock.Grid.freeHeadIsNative_twoMark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.freeHeadIsNative_twoMark

-- Grid.TwoMarkFirstDriver
/-- info: 'SkewRestorationClock.Grid.full_driver_agrees_of_trial_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.full_driver_agrees_of_trial_prefixes

-- Grid.TwoMarkGreatestRestore
/-- info: 'SkewRestorationClock.Grid.greatest_zero_native_and_gridded_of_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.greatest_zero_native_and_gridded_of_trial

-- Grid.TwoMarkGreatestStop
/-- info: 'SkewRestorationClock.Grid.greatest_zero_run_stop_of_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.greatest_zero_run_stop_of_trial

-- Grid.TwoMarkSettleTrial
/-- info: 'SkewRestorationClock.Grid.gridded_through_greatest_of_selected_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.gridded_through_greatest_of_selected_trial

-- Grid.TwoMarkTrialPrefixes
/-- info: 'SkewRestorationClock.Grid.selectedTrialPrefixes_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.selectedTrialPrefixes_of_chart

-- Grid.TwoMarkSinglyFreeSelected
/-- info: 'SkewRestorationClock.Grid.singly_free_native_of_selected_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.singly_free_native_of_selected_trial
/-- info: 'SkewRestorationClock.Grid.singly_free_turned_native_of_selected_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Grid.singly_free_turned_native_of_selected_trial

-- HeadlineProofs
/-- info: 'SkewRestorationClock.cor_two_slot_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.cor_two_slot_criterion
/-- info: 'SkewRestorationClock.prop_domino_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.prop_domino_minimum
/-- info: 'SkewRestorationClock.thm_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.thm_fiber
/-- info: 'SkewRestorationClock.thm_pitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.thm_pitch
/-- info: 'SkewRestorationClock.thm_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.thm_prime

-- HeadlineProofs
/-- info: 'SkewRestorationClock.fiber_factor_areas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.fiber_factor_areas
/-- info: 'SkewRestorationClock.fiber_of_source_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.fiber_of_source_minimal

-- Domino.CanonicalColors
/-- info: 'SkewRestorationClock.Domino.exists_canonical_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.exists_canonical_read
/-- info: 'SkewRestorationClock.Domino.register_iff_of_canonical_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.register_iff_of_canonical_reads

-- Domino.SmallerSource
/-- info: 'SkewRestorationClock.Domino.lem_smaller_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Domino.lem_smaller_source

-- Cell.FreeStopEarlier
/-- info: 'SkewRestorationClock.Cell.lem_free_stop_at_earlier_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Cell.lem_free_stop_at_earlier_zero

-- Ribbon.WindowMonic
/-- info: 'SkewRestorationClock.Ribbon.window_paired_det_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.window_paired_det_eq

-- Ribbon.EnergyDriver
/-- info: 'SkewRestorationClock.Ribbon.energy_sum_common_arbitrary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Ribbon.energy_sum_common_arbitrary

-- Operators.UniqueEndUnitHeads
/-- info: 'SkewRestorationClock.Operators.unique_end_unit_headDev_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Operators.unique_end_unit_headDev_zero

-- Windows.BordersSigned
/-- info: 'SkewRestorationClock.Windows.retained_corner_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.retained_corner_coefficient
/-- info: 'SkewRestorationClock.Windows.retained_border_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.retained_border_product
/-- info: 'SkewRestorationClock.Windows.retained_parent_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.retained_parent_numerator

-- Compensation.PrivatePeriod18
/-- info: 'SkewRestorationClock.Compensation.private_period18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.private_period18
/-- info: 'SkewRestorationClock.Compensation.private_period18_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Compensation.private_period18_chart

-- Windows.BorderProfileMonic
/-- info: 'SkewRestorationClock.Windows.ProfileOcc.signed_border_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.ProfileOcc.signed_border_identity
/-- info: 'SkewRestorationClock.Windows.ProfileOcc.signed_border_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.ProfileOcc.signed_border_reduction

-- Windows.BorderLocalMonic
/-- info: 'SkewRestorationClock.Windows.appended_local_monic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.appended_local_monic
/-- info: 'SkewRestorationClock.Windows.border_parent_cleared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRestorationClock.Windows.border_parent_cleared
