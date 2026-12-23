/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.LandingWave2Const

/-!
# Axiom guard for the cutoff equations of both kinds at a landing

Each declaration of `LandingWave2Cross`, `LandingWave2Base`, `LandingWave2Landing`,
`LandingWave2Range`, `LandingWave2Cutoff` and `LandingWave2Const` depends on `propext`, `Classical.choice` and
`Quot.sound` only.

Sorry-free.
-/

#print axioms SkewRibbonRecognition.Comparison.den_pulse_entry_returned
#print axioms SkewRibbonRecognition.Comparison.actual_den_crossing_returned
#print axioms SkewRibbonRecognition.Comparison.der_rowRecordAt_shift_den
#print axioms SkewRibbonRecognition.Comparison.mvSerDer_coeff_waveG
#print axioms SkewRibbonRecognition.Comparison.base_wave_den_orientation
#print axioms SkewRibbonRecognition.Comparison.landing_wave_denominator_orientation
#print axioms SkewRibbonRecognition.Comparison.landing_wave_denominator_range
#print axioms SkewRibbonRecognition.Comparison.landing_cutoff_denominator
#print axioms SkewRibbonRecognition.Comparison.cutoffEquations_of_baselineJ
#print axioms SkewRibbonRecognition.Comparison.partialField_landingEv
#print axioms SkewRibbonRecognition.Comparison.partialField_evalOne
#print axioms SkewRibbonRecognition.Comparison.partialField_landingArray
#print axioms SkewRibbonRecognition.Comparison.partialField_landingR
#print axioms SkewRibbonRecognition.Comparison.partialField_landingJacobi
#print axioms SkewRibbonRecognition.Comparison.landingJacobi_one
