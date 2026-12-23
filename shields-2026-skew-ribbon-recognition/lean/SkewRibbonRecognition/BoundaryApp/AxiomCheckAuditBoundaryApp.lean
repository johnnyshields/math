/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.BoundaryApp.CoprimeCycle
import SkewRibbonRecognition.BoundaryApp.EmptyRootOuter
import SkewRibbonRecognition.BoundaryApp.RectangleWords
import SkewRibbonRecognition.BoundaryApp.ResidueCycles
import SkewRibbonRecognition.BoundaryApp.UpperCharges
import SkewRibbonRecognition.BoundaryApp.WideCoprime
import SkewRibbonRecognition.BoundaryApp.WideFold
import SkewRibbonRecognition.BoundaryApp.WideMixed
import SkewRibbonRecognition.BoundaryApp.ZeroClass

/-!
# Axiom footprint: the headline declarations of the BoundaryApp modules

Each documented theorem (or the last theorem of a module with no documented one) must
depend on no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

/-- info: 'SkewRibbonRecognition.ResidueCycles.path_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ResidueCycles.path_step
/-- info: 'SkewRibbonRecognition.ResidueCycles.exists_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ResidueCycles.exists_descent
/-- info: 'SkewRibbonRecognition.emptyWords_exists_root_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.emptyWords_exists_root_outer
/-- info: 'SkewRibbonRecognition.RectangleWords.block_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.RectangleWords.block_sum
/-- info: 'SkewRibbonRecognition.RectangleWords.blocks_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.RectangleWords.blocks_sum
/-- info: 'SkewRibbonRecognition.RectangleWords.height_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.RectangleWords.height_formula
/-- info: 'SkewRibbonRecognition.ResidueCycles.eq_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ResidueCycles.eq_generic
/-- info: 'SkewRibbonRecognition.ResidueCycles.exists_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ResidueCycles.exists_steps
/-- info: 'SkewRibbonRecognition.ResidueCycles.iter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ResidueCycles.iter_le
/-- info: 'SkewRibbonRecognition.ResidueCycles.eq_of_upper_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ResidueCycles.eq_of_upper_le
/-- info: 'SkewRibbonRecognition.ResidueCycles.le_of_upper_le_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ResidueCycles.le_of_upper_le_zero
/-- info: 'SkewRibbonRecognition.ResidueCycles.class_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ResidueCycles.class_eq
/-- info: 'SkewRibbonRecognition.dLo_dHi_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.dLo_dHi_mono
/-- info: 'SkewRibbonRecognition.wordA_upper_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.wordA_upper_le
/-- info: 'SkewRibbonRecognition.wordB_upper_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.wordB_upper_le
/-- info: 'SkewRibbonRecognition.flux_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.flux_ends
/-- info: 'SkewRibbonRecognition.charge_contra' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.charge_contra
/-- info: 'SkewRibbonRecognition.const_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.const_of_steps
/-- info: 'SkewRibbonRecognition.rep_eq_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.rep_eq_self
/-- info: 'SkewRibbonRecognition.path_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.path_dichotomy
/-- info: 'SkewRibbonRecognition.coprime_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.coprime_row
/-- info: 'SkewRibbonRecognition.fold_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.fold_score
/-- info: 'SkewRibbonRecognition.wordB_rep_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.wordB_rep_zero
/-- info: 'SkewRibbonRecognition.wide_ordinary_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.wide_ordinary_a
/-- info: 'SkewRibbonRecognition.class_full_or_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.class_full_or_empty
/-- info: 'SkewRibbonRecognition.wide_mixed_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.wide_mixed_d
/-- info: 'SkewRibbonRecognition.wide_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.wide_mixed
/-- info: 'SkewRibbonRecognition.ResidueCycles.zero_class_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ResidueCycles.zero_class_dichotomy
/-- info: 'SkewRibbonRecognition.ResidueCycles.zero_class_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ResidueCycles.zero_class_sum
