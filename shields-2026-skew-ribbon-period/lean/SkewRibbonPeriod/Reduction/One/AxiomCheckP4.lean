/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Reduction.One.OneLineTop
import SkewRibbonPeriod.Reduction.One.GeometryBands
import SkewRibbonPeriod.Reduction.One.PairHeights
import SkewRibbonPeriod.Reduction.One.LinePrimeProof
import SkewRibbonPeriod.Reduction.One.BandSingleOne
import SkewRibbonPeriod.Reduction.One.BandGeometryND
import SkewRibbonPeriod.Reduction.One.WideShiftOne

/-!
# Axiom guard for the one-coincident reductions

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.oneCoincidentLine_of_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.oneCoincidentLine_of_geometry
/-- info: 'SkewRibbonPeriod.oneCoincidentFrame_of_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.oneCoincidentFrame_of_geometry
/-- info: 'SkewRibbonPeriod.coin_source_band_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coin_source_band_single
/-- info: 'SkewRibbonPeriod.coincidentBandGeometry_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincidentBandGeometry_of
/-- info: 'SkewRibbonPeriod.oneCoincidentLine_of_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.oneCoincidentLine_of_clauses
/-- info: 'SkewRibbonPeriod.descentChain_heights_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.descentChain_heights_pair
/-- info: 'SkewRibbonPeriod.heights_of_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.heights_of_frame
/-- info: 'SkewRibbonPeriod.counterpartHeightsOne_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpartHeightsOne_of
/-- info: 'SkewRibbonPeriod.linePrimeHeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.linePrimeHeights
/-- info: 'SkewRibbonPeriod.LinePrimeHeights.hasP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.LinePrimeHeights.hasP
/-- info: 'SkewRibbonPeriod.counterpartHeightsOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpartHeightsOne
/-- info: 'SkewRibbonPeriod.step_eq_of_hasP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.step_eq_of_hasP
/-- info: 'SkewRibbonPeriod.counterpartBandSingleOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpartBandSingleOne
/-- info: 'SkewRibbonPeriod.oneCoincidentLine_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.oneCoincidentLine_of_shift
/-- info: 'SkewRibbonPeriod.coincidentBandGeometryND_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincidentBandGeometryND_of_shift
/-- info: 'SkewRibbonPeriod.counterpartShiftOne_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpartShiftOne_of
/-- info: 'SkewRibbonPeriod.row_phase_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.row_phase_shift
/-- info: 'SkewRibbonPeriod.bandTwo_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.bandTwo_compose
/-- info: 'SkewRibbonPeriod.heights_of_frame_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.heights_of_frame_two
