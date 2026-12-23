/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionBridgeRev

/-!
# Axiom footprint of the bridge to the composed source

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.jtDet_rev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.jtDet_rev

/-- info: 'SkewRibbonRecognition.jtMatrix_eq_jtMatDesc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.jtMatrix_eq_jtMatDesc

/-- info: 'SkewRibbonRecognition.profile_schur_eq_jtDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.profile_schur_eq_jtDet
