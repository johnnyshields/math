/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Boundary.MixedEmptyProofsKernel

/-!
# Axiom footprint of the window kernel lemma

Guards `signedMinor_vecMul` and `leftKernel_prop` (`rt:mixed-window-cofactor`).

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.signedMinor_vecMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.signedMinor_vecMul

/-- info: 'SkewRibbonRecognition.leftKernel_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.leftKernel_prop
