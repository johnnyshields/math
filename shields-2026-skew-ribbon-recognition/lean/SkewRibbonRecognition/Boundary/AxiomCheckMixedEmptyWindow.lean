/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Boundary.MixedEmptyProofsWindow

/-!
# Axiom footprint of the window cofactor

Guards `window_det_ne_zero`, `window_leftKernel` and `window_cofactor`
(`rt:mixed-window-cofactor`).

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.window_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.window_det_ne_zero

/-- info: 'SkewRibbonRecognition.window_leftKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.window_leftKernel

/-- info: 'SkewRibbonRecognition.window_cofactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.window_cofactor
