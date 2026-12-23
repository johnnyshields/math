/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Boundary.MixedEmptyProofsStepProfile

/-!
# Axiom footprint of the discharge of the terminal reader's hypotheses

Pins the axioms of the nonvanishing of `det D_0`, `G_0`, `A_0` and of `rt:mixed-terminal-reader`
at the generic letters: the footprint is `[propext, Classical.choice, Quot.sound]`.
-/

/-- info: 'SkewRibbonRecognition.det_labeled_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_labeled_ne_zero

/-- info: 'SkewRibbonRecognition.coeff0_elimSchur_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coeff0_elimSchur_mul

/-- info: 'SkewRibbonRecognition.width_mem_markRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.width_mem_markRows

/-- info: 'SkewRibbonRecognition.mixed_consts_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_consts_ne_zero

/-- info: 'SkewRibbonRecognition.mixed_terminal_reader_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_terminal_reader_F

/-- info: 'SkewRibbonRecognition.sum_adj_asc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.sum_adj_asc
