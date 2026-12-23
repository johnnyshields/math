/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.LandingWaveRange

/-!
# Axiom guard for the numerator cutoff equation at a landing

Each declaration of `LandingWaveCross`, `LandingWaveCurrent`, `LandingWaveBase`,
`LandingWaveLanding`, `LandingWaveCutoff` and `LandingWaveRange` depends on `propext`,
`Classical.choice` and `Quot.sound` only.

Sorry-free.
-/

#print axioms SkewRibbonRecognition.Comparison.pulse_entry_returned
#print axioms SkewRibbonRecognition.Comparison.pulse_rhs_eq
#print axioms SkewRibbonRecognition.Comparison.actual_pulse_crossing_returned
#print axioms SkewRibbonRecognition.Comparison.der_rowRecordAt_shift
#print axioms SkewRibbonRecognition.Comparison.wave_field_current
#print axioms SkewRibbonRecognition.Comparison.wave_premises_returned
#print axioms SkewRibbonRecognition.Comparison.raised_returned
#print axioms SkewRibbonRecognition.Comparison.base_wave_orientation
#print axioms SkewRibbonRecognition.Comparison.landing_wave_numerator_orientation
#print axioms SkewRibbonRecognition.Comparison.respPart_rotate_reindex
#print axioms SkewRibbonRecognition.Comparison.cutoff_of_orientations
#print axioms SkewRibbonRecognition.Comparison.jacobi_shift_eq
#print axioms SkewRibbonRecognition.Comparison.sum_fin_ranges
#print axioms SkewRibbonRecognition.Comparison.landing_wave_numerator_range
#print axioms SkewRibbonRecognition.Comparison.respPart_map
#print axioms SkewRibbonRecognition.Comparison.landing_cutoff_numerator
