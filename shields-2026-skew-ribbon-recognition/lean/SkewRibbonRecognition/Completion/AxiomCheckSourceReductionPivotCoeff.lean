/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionPivotTri

/-!
# Axiom footprint of the row-`k` coefficient

The derivative of the row-`k` probe along the pivot letter is `ε_k B^{k-1} C^k 𝒲`, and the pivot
letters enter the probes triangularly.

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.rowk_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rowk_det

/-- info: 'SkewRibbonRecognition.dh_native_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.dh_native_zero

/-- info: 'SkewRibbonRecognition.rowk_dh_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rowk_dh_G

/-- info: 'SkewRibbonRecognition.rowk_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rowk_coeff

/-- info: 'SkewRibbonRecognition.pivot_row_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pivot_row_coeff

/-- info: 'SkewRibbonRecognition.dh_insG_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.dh_insG_zero

/-- info: 'SkewRibbonRecognition.dh_rowk_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.dh_rowk_coeff_zero

/-- info: 'SkewRibbonRecognition.pivot_remainder_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pivot_remainder_zero

/-- info: 'SkewRibbonRecognition.pivot_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pivot_affine

/-- info: 'SkewRibbonRecognition.pivot_remainder_zero_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pivot_remainder_zero_ord

/-- info: 'SkewRibbonRecognition.pivot_affine_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pivot_affine_ord
