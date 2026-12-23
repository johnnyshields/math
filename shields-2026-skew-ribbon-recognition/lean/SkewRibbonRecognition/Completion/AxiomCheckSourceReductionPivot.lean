/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionPivotPrime

/-!
# Axiom footprint of the pivot discharge of `not_dvd_wronskian`

The lower copy `W` of an ordinary finer has flags `X_W = B₊ ∪ {s}`, `Y_W = C₊ ∪ {t}`, so `A = s_W`
is prime and does not divide the Wronskian of the local mark.

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.pivot_betaX_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pivot_betaX_W

/-- info: 'SkewRibbonRecognition.pivot_betaY_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pivot_betaY_W

/-- info: 'SkewRibbonRecognition.pivot_A_eq_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pivot_A_eq_schur

/-- info: 'SkewRibbonRecognition.pivot_A_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pivot_A_prime

/-- info: 'SkewRibbonRecognition.pivot_not_dvd_wronskian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pivot_not_dvd_wronskian
