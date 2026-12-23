/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Boundary.MixedEmptyProofsElimData
import SkewRibbonRecognition.Boundary.MixedEmptyProofsElimKernel

/-!
# Axiom footprint of the fixed-block elimination

Pins the axioms of `rt:mixed-source-normalization` and `rt:mixed-terminal-reader` in sorted form:
the footprint is `[propext, Classical.choice, Quot.sound]`.
-/

/-- info: 'SkewRibbonRecognition.toep_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.toep_mul

/-- info: 'SkewRibbonRecognition.det_toep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_toep

/-- info: 'SkewRibbonRecognition.det_toep_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_toep_schur

/-- info: 'SkewRibbonRecognition.det_ordMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_ordMat

/-- info: 'SkewRibbonRecognition.det_elim_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_elim_core

/-- info: 'SkewRibbonRecognition.det_virtual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_virtual

/-- info: 'SkewRibbonRecognition.det_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_actual

/-- info: 'SkewRibbonRecognition.mixed_elim_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_elim_sorted

/-- info: 'SkewRibbonRecognition.rows_iff_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rows_iff_src

/-- info: 'SkewRibbonRecognition.cols_iff_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cols_iff_src

/-- info: 'SkewRibbonRecognition.mixed_elim_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_elim_actual

/-- info: 'SkewRibbonRecognition.Comparison.mixed_cols_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixed_cols_iff

/-- info: 'SkewRibbonRecognition.exists_elim_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.exists_elim_data

/-- info: 'SkewRibbonRecognition.mixed_elim_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_elim_source

/-- info: 'SkewRibbonRecognition.schur_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.schur_mulVec

/-- info: 'SkewRibbonRecognition.cyclic_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cyclic_kernel

/-- info: 'SkewRibbonRecognition.mixed_terminal_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_terminal_reader
