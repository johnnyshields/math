/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.SplCoframeConv

/-!
# Axiom footprint: the coframe polynomials over the letters of `Λ`
-/

/-- info: 'SkewRibbonRecognition.fracLetters_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.fracLetters_eq
/-- info: 'SkewRibbonRecognition.letterOf_fracLetters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.letterOf_fracLetters
/-- info: 'SkewRibbonRecognition.coframeVecOf_fracLetters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.coframeVecOf_fracLetters
/-- info: 'SkewRibbonRecognition.coeff_coframeOf_eq_gfullK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.coeff_coframeOf_eq_gfullK
