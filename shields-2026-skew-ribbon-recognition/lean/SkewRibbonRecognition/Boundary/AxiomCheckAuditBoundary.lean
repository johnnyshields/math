/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Boundary.MixedEmptyProofsElimLabel
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastPencil
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastSets
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastSubst
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastTerms
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastWin
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastWire

/-!
# Axiom footprint: the headline declarations of the Boundary modules

Each documented theorem (or the last theorem of a module with no documented one) must
depend on no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

/-- info: 'SkewRibbonRecognition.toep_Lmat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.toep_Lmat
/-- info: 'SkewRibbonRecognition.label_eq_big' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.label_eq_big
/-- info: 'SkewRibbonRecognition.det_kept_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.det_kept_removed
/-- info: 'SkewRibbonRecognition.shiftClosedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.shiftClosedG
/-- info: 'SkewRibbonRecognition.mixedG_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixedG_pencil
/-- info: 'SkewRibbonRecognition.rows_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.rows_mem
/-- info: 'SkewRibbonRecognition.subst_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.subst_general
/-- info: 'SkewRibbonRecognition.obs_mem_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.obs_mem_window
/-- info: 'SkewRibbonRecognition.window_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.window_agree
/-- info: 'SkewRibbonRecognition.mixedG_E_last_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixedG_E_last_words
/-- info: 'SkewRibbonRecognition.mixedG_E_last_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixedG_E_last_card
/-- info: 'SkewRibbonRecognition.mixedG_window_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixedG_window_wire
/-- info: 'SkewRibbonRecognition.mixedG_window_cofactor_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixedG_window_cofactor_E
