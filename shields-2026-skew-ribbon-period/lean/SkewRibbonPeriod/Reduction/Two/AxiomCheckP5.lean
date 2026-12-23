/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Reduction.Two.CoprimeCutsCommon
import SkewRibbonPeriod.Reduction.Two.TwoCoincidentLineFromBands
import SkewRibbonPeriod.Reduction.Two.TwoBandClauses
import SkewRibbonPeriod.Reduction.Two.TwoCoincidentLineReduced
import SkewRibbonPeriod.Reduction.Two.TwoSeamStepDistinct
import SkewRibbonPeriod.Reduction.Two.CounterpartSplitExit

/-- info: 'SkewRibbonPeriod.ribbon_chart_empty_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_chart_empty_w

/-- info: 'SkewRibbonPeriod.coprime_cuts_whole_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coprime_cuts_whole_zero

/-- info: 'SkewRibbonPeriod.twoCoincidentLine_of_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.twoCoincidentLine_of_geometry

/-- info: 'SkewRibbonPeriod.counterpartRibbonLineTwo_of_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpartRibbonLineTwo_of_geometry

/-- info: 'SkewRibbonPeriod.twoCoincidentBandGeometry_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.twoCoincidentBandGeometry_of

/-- info: 'SkewRibbonPeriod.twoCoincidentLine_of_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.twoCoincidentLine_of_clauses

/-- info: 'SkewRibbonPeriod.counterpartRibbonLineTwo_of_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpartRibbonLineTwo_of_clauses

/-- info: 'SkewRibbonPeriod.twoClassPeriodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.twoClassPeriodic

/-- info: 'SkewRibbonPeriod.two_counterpart_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.two_counterpart_parts

/-- info: 'SkewRibbonPeriod.twoCounterpartBands_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.twoCounterpartBands_of

/-- info: 'SkewRibbonPeriod.twoCoincidentLine_of_seams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.twoCoincidentLine_of_seams

/-- info: 'SkewRibbonPeriod.counterpartRibbonLineTwo_of_seams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpartRibbonLineTwo_of_seams

/-- info: 'SkewRibbonPeriod.coprime_cuts_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coprime_cuts_common

/-- info: 'SkewRibbonPeriod.outerLineSplit_of_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.outerLineSplit_of_word

/-- info: 'SkewRibbonPeriod.outerLineSplit_of_word_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.outerLineSplit_of_word_col

/-- info: 'SkewRibbonPeriod.wordA_eq_one_of_mem_ribbonCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wordA_eq_one_of_mem_ribbonCuts

/-- info: 'SkewRibbonPeriod.twoSide_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.twoSide_split

/-- info: 'SkewRibbonPeriod.twoCoincidentLine_of_stepClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.twoCoincidentLine_of_stepClass

/-- info: 'SkewRibbonPeriod.coinFrame_seam_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coinFrame_seam_shift

/-- info: 'SkewRibbonPeriod.twoSeamStep_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.twoSeamStep_same

/-- info: 'SkewRibbonPeriod.twoSeamStepClass_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.twoSeamStepClass_of

/-- info: 'SkewRibbonPeriod.twoCoincidentLine_of_stepDistinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.twoCoincidentLine_of_stepDistinct

/-- info: 'SkewRibbonPeriod.twoSeamStepDistinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.twoSeamStepDistinct

/-- info: 'SkewRibbonPeriod.twoCoincidentLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.twoCoincidentLine

/-- info: 'SkewRibbonPeriod.nonline_outer_exit_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.nonline_outer_exit_swap

/-- info: 'SkewRibbonPeriod.counterpartRibbonLineTwo_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpartRibbonLineTwo_of
