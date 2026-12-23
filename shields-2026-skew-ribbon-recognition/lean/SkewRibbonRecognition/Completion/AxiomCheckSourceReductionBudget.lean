/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionBudgetLocal

/-!
# Axiom footprint of the pivot budget

Leading forms under substitution, the homogeneous equation for the top parts of the pivots, and
the coefficient budget of `rt:principal-pivot-budget`.

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.ztop_aeval_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ztop_aeval_alg

/-- info: 'SkewRibbonRecognition.budget_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.budget_equation

/-- info: 'SkewRibbonRecognition.pivot_top_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pivot_top_good

/-- info: 'SkewRibbonRecognition.ord_pivot_top_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ord_pivot_top_good

/-- info: 'SkewRibbonRecognition.ord_pivot_top_good_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ord_pivot_top_good_local
