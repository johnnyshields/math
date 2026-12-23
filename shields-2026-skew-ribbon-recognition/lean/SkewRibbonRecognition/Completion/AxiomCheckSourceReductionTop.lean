/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionTopBridge

/-!
# Axiom footprint of the top part of the row probes

The block triangular reduction of a sorted determinant, the leading form of `G_k`
(`Top_k G_k = a_k z_k + C^k Ψ_k^<`), and the coefficient budget `A^{|ν|} C^{-k} O_A`.

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.det_lab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_lab

/-- info: 'SkewRibbonRecognition.jtDetGen_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.jtDetGen_blocks

/-- info: 'SkewRibbonRecognition.ztop_jtDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ztop_jtDet

/-- info: 'SkewRibbonRecognition.topEntry_key_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.topEntry_key_zero

/-- info: 'SkewRibbonRecognition.fiber_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.fiber_eq

/-- info: 'SkewRibbonRecognition.C_pow_dvd_ztop_insG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.C_pow_dvd_ztop_insG

/-- info: 'SkewRibbonRecognition.pderiv_ztop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pderiv_ztop

/-- info: 'SkewRibbonRecognition.ztop_mul_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ztop_mul_zero

/-- info: 'SkewRibbonRecognition.pivotCoeff_zdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pivotCoeff_zdeg

/-- info: 'SkewRibbonRecognition.ztop_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ztop_pivot

/-- info: 'SkewRibbonRecognition.top_insG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.top_insG

/-- info: 'SkewRibbonRecognition.GoodAt.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.GoodAt.mul

/-- info: 'SkewRibbonRecognition.GoodAt.subst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.GoodAt.subst

/-- info: 'SkewRibbonRecognition.good_of_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.good_of_homogeneous

/-- info: 'SkewRibbonRecognition.good_psi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.good_psi
