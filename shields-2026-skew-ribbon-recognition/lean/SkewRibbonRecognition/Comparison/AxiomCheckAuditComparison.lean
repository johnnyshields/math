/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.ClippedCurrent
import SkewRibbonRecognition.Comparison.ClippedRecord
import SkewRibbonRecognition.Comparison.ClippedWaveColumns
import SkewRibbonRecognition.Comparison.ClippedWaveCurrent
import SkewRibbonRecognition.Comparison.ClippedWaveLanding
import SkewRibbonRecognition.Comparison.ClippedWaveWiring
import SkewRibbonRecognition.Comparison.FractionDerivation
import SkewRibbonRecognition.Comparison.MixedChartCoeffs

/-!
# Axiom footprint: the headline declarations of the Comparison modules

Each documented theorem (or the last theorem of a module with no documented one) must
depend on no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

/-- info: 'SkewRibbonRecognition.Comparison.schur_record_clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.schur_record_clip
/-- info: 'SkewRibbonRecognition.Comparison.source_trace_clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.source_trace_clip
/-- info: 'SkewRibbonRecognition.Comparison.keyed_field_current_clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.keyed_field_current_clip
/-- info: 'SkewRibbonRecognition.Comparison.coeff_X_pow_mul_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.coeff_X_pow_mul_record
/-- info: 'SkewRibbonRecognition.Comparison.record_sum_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.record_sum_full
/-- info: 'SkewRibbonRecognition.Comparison.clipped_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.clipped_record
/-- info: 'SkewRibbonRecognition.Comparison.clipped_record_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.clipped_record_below
/-- info: 'SkewRibbonRecognition.Comparison.den_wave_beyond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.den_wave_beyond
/-- info: 'SkewRibbonRecognition.Comparison.den_wave_column' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.den_wave_column
/-- info: 'SkewRibbonRecognition.Comparison.fix_row_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.fix_row_le
/-- info: 'SkewRibbonRecognition.Comparison.waveG_shiftCoeff_coarse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.waveG_shiftCoeff_coarse
/-- info: 'SkewRibbonRecognition.Comparison.wave_field_current_clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.wave_field_current_clip
/-- info: 'SkewRibbonRecognition.Comparison.landing_den_wave_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landing_den_wave_current
/-- info: 'SkewRibbonRecognition.Comparison.denWaveCurrent_of_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.denWaveCurrent_of_empty
/-- info: 'SkewRibbonRecognition.Comparison.denWaveCurrent_of_baseline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.denWaveCurrent_of_baseline
/-- info: 'SkewRibbonRecognition.Comparison.WaveTransportsRot.toWaveTransports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.WaveTransportsRot.toWaveTransports
/-- info: 'SkewRibbonRecognition.Comparison.WaveTransportsRot.toEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.WaveTransportsRot.toEmpty
/-- info: 'SkewRibbonRecognition.Comparison.empty_landingGradientEq_of_baselineJ_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.empty_landingGradientEq_of_baselineJ_rot
/-- info: 'SkewRibbonRecognition.Comparison.empty_landingGradientEq_of_firstSplice_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.empty_landingGradientEq_of_firstSplice_rot
/-- info: 'SkewRibbonRecognition.Comparison.ordinaryShape_of_landing_signfree_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.ordinaryShape_of_landing_signfree_rot
/-- info: 'SkewRibbonRecognition.Comparison.emptyShape_of_landing_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.emptyShape_of_landing_rot
/-- info: 'SkewRibbonRecognition.Comparison.ordinaryShape_of_landing_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.ordinaryShape_of_landing_rot
/-- info: 'SkewRibbonRecognition.Comparison.empty_cutoffEquations_of_baselineJ_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.empty_cutoffEquations_of_baselineJ_rot
/-- info: 'SkewRibbonRecognition.Comparison.landingGradientEq_of_halfTurn_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingGradientEq_of_halfTurn_rot
/-- info: 'SkewRibbonRecognition.Comparison.landingGradientEq_of_firstSplice_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingGradientEq_of_firstSplice_rot
/-- info: 'SkewRibbonRecognition.Comparison.landingGradientEq_general_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingGradientEq_general_rot
/-- info: 'SkewRibbonRecognition.Comparison.landingGradientEq_of_someCutoff_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingGradientEq_of_someCutoff_rot
/-- info: 'SkewRibbonRecognition.Comparison.landingGradientEq_general'_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingGradientEq_general'_rot
/-- info: 'SkewRibbonRecognition.Comparison.landingGradientEq_of_baselineJ_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingGradientEq_of_baselineJ_rot
/-- info: 'SkewRibbonRecognition.Comparison.cutoffEquations_of_baselineJ_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.cutoffEquations_of_baselineJ_rot
/-- info: 'SkewRibbonRecognition.Comparison.fracDer_algebraMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.fracDer_algebraMap
/-- info: 'SkewRibbonRecognition.coeff_landingBaseG_block_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.coeff_landingBaseG_block_mixed
/-- info: 'SkewRibbonRecognition.coeff_landingBaseG_tblock_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.coeff_landingBaseG_tblock_mixed
