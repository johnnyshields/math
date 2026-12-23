/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Boundary.MixedEmptyProofsWire

/-!
# Axiom footprint of the window of the actual diagram

Guards `mixed_E_span`, `mixed_E_last_words`, `mixed_E_last_card`, `mixed_window_wire` and
`mixed_window_cofactor_E` (`rt:mixed-window-cofactor` on `E = V ∘_μ J`).

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.mixed_E_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_E_span

/-- info: 'SkewRibbonRecognition.mixed_E_last_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_E_last_words

/-- info: 'SkewRibbonRecognition.mixed_E_last_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_E_last_card

/-- info: 'SkewRibbonRecognition.mixed_window_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_window_wire

/-- info: 'SkewRibbonRecognition.mixed_window_cofactor_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_window_cofactor_E
