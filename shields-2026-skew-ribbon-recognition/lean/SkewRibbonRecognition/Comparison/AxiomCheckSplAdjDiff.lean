/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.SplAdjDiff
import SkewRibbonRecognition.Comparison.SplMatrixPowersSum

/-!
# Axiom footprint: the boundary entries of the neutral adjugate
-/

/-- info: 'SkewRibbonRecognition.adjugate_last_zero_eq_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.adjugate_last_zero_eq_corner

/-- info: 'SkewRibbonRecognition.eval_cohCorner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.eval_cohCorner

/-- info: 'SkewRibbonRecognition.corner_eq_of_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.corner_eq_of_schur_eq

/-- info: 'SkewRibbonRecognition.rowEntry_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.rowEntry_eq

/-- info: 'SkewRibbonRecognition.colEntry_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.colEntry_eq

/-- info: 'SkewRibbonRecognition.rowEntry_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.rowEntry_diff

/-- info: 'SkewRibbonRecognition.colEntry_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.colEntry_diff

/-- info: 'SkewRibbonRecognition.sum_equation_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.sum_equation_of_boundary
