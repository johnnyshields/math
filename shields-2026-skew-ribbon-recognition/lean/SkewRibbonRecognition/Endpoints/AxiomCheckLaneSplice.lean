/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Endpoints.PinchesFull
import SkewRibbonRecognition.Endpoints.SpliceTail

/-!
# Axiom check for the pinches in every orientation and the endpoint tail expansion

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.Endpoints.pinches_orientation_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.pinches_orientation_free

/-- info: 'SkewRibbonRecognition.Endpoints.not_lt_widthZ_of_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.not_lt_widthZ_of_empty

/-- info: 'SkewRibbonRecognition.Endpoints.pinches_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.pinches_anti

/-- info: 'SkewRibbonRecognition.Endpoints.coeff_numerator_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.coeff_numerator_cross
