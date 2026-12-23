/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionGoodSupport

/-!
# Axiom footprint of the positive-budget support lemmas

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.GoodAt.one_le_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.GoodAt.one_le_degree

/-- info: 'SkewRibbonRecognition.GoodAt.coeff_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.GoodAt.coeff_mem
