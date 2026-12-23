/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionWeightOrd
import SkewRibbonRecognition.Completion.SourceReductionWeightTop

/-!
# Axiom footprint of the weighted pivot framework

The potential bound on a determinant, its leading form, the pivot coordinates, and the bound
`deg_f z_k ≤ k`.

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.WDeg.aeval_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.WDeg.aeval_alg

/-- info: 'SkewRibbonRecognition.ZDeg.det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ZDeg.det

/-- info: 'SkewRibbonRecognition.pot_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pot_mono

/-- info: 'SkewRibbonRecognition.pot_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pot_pivot

/-- info: 'SkewRibbonRecognition.entry_zdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.entry_zdeg

/-- info: 'SkewRibbonRecognition.rowMat_zdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rowMat_zdeg

/-- info: 'SkewRibbonRecognition.insG_zdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.insG_zdeg

/-- info: 'SkewRibbonRecognition.exists_solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.exists_solve

/-- info: 'SkewRibbonRecognition.vars_of_dh_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.vars_of_dh_zero

/-- info: 'SkewRibbonRecognition.coord_eq_cst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coord_eq_cst

/-- info: 'SkewRibbonRecognition.coord_varsLt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coord_varsLt

/-- info: 'SkewRibbonRecognition.coord_wdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coord_wdeg

/-- info: 'SkewRibbonRecognition.wsig_le_pivW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.wsig_le_pivW

/-- info: 'SkewRibbonRecognition.ord_coeff_noPivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ord_coeff_noPivot

/-- info: 'SkewRibbonRecognition.ord_coeff_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ord_coeff_ne_zero

/-- info: 'SkewRibbonRecognition.ord_remainder_vars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ord_remainder_vars

/-- info: 'SkewRibbonRecognition.ord_remainder_wdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ord_remainder_wdeg

/-- info: 'SkewRibbonRecognition.pivot_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pivot_coordinates

/-- info: 'SkewRibbonRecognition.ztop_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ztop_mul

/-- info: 'SkewRibbonRecognition.ztop_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ztop_det

/-- info: 'SkewRibbonRecognition.ztop_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ztop_X

/-- info: 'SkewRibbonRecognition.ztop_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ztop_one
