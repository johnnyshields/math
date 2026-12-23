/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.Classification
import SkewRibbonThickening.Erosion

/-! # Axiom guards for the endpoint theorem and its principal inputs -/

namespace SkewRibbonThickening

/-- info: 'SkewRibbonThickening.endpoint_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_threshold

/-- info: 'SkewRibbonThickening.strict_drop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_drop_iff

/-- info: 'SkewRibbonThickening.wordSchur_eq_iff_below_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wordSchur_eq_iff_below_endpoint

/-- info: 'SkewRibbonThickening.canonical_marked_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonical_marked_fiber

/-- info: 'SkewRibbonThickening.fixed_inner_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_inner_inverse

/-- info: 'SkewRibbonThickening.BoundaryBoard.cellSchur_parent_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BoundaryBoard.cellSchur_parent_complement

/-- info: 'SkewRibbonThickening.elementarySkew_iterate_thickening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms elementarySkew_iterate_thickening

end SkewRibbonThickening
