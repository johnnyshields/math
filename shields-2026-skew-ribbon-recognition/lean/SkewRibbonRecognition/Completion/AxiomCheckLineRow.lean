/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.LineRowProofsSchur

/-!
# Axiom guard for the row companion

Pins the axiom footprint of `lineRowMarks`, the companion identity, the column companion's Schur
function, `lineRowSchur` and `lineRowCompanion_proved`.

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.rowMark_case_of_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rowMark_case_of_lift

/-- info: 'SkewRibbonRecognition.lineRowMarks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.lineRowMarks

/-- info: 'SkewRibbonRecognition.det_colMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_colMatrix

/-- info: 'SkewRibbonRecognition.cellSchur_colCopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cellSchur_colCopy

/-- info: 'SkewRibbonRecognition.companion_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.companion_identity

/-- info: 'SkewRibbonRecognition.lineRowSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.lineRowSchur

/-- info: 'SkewRibbonRecognition.lineRowCompanion_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.lineRowCompanion_proved
