/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionTagOrd
import SkewRibbonRecognition.Completion.SourceReductionMaskAdj
import SkewRibbonRecognition.Completion.SourceReductionMaskRaised

/-!
# Axiom footprint of the tag bound

The cost of a tag entry, the derivative of a determinant along a costly letter, the extension of
`∂_n` to the fraction field, the compensated chain rule, and the second bound of
`rt:principal-pivot-budget`.

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.tag_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.tag_cost

/-- info: 'SkewRibbonRecognition.dh_det_zdeg_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.dh_det_zdeg_tag

/-- info: 'SkewRibbonRecognition.rowMat_dh_tag_zdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rowMat_dh_tag_zdeg

/-- info: 'SkewRibbonRecognition.insG_dh_tag_zdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.insG_dh_tag_zdeg

/-- info: 'SkewRibbonRecognition.dK_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.dK_mul

/-- info: 'SkewRibbonRecognition.dD_aeval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.dD_aeval

/-- info: 'SkewRibbonRecognition.dD_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.dD_coord

/-- info: 'SkewRibbonRecognition.dD_tag_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.dD_tag_bound

/-- info: 'SkewRibbonRecognition.ord_tag_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ord_tag_bound

/-- info: 'SkewRibbonRecognition.ZDeg.adjugate_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ZDeg.adjugate_entry

/-- info: 'SkewRibbonRecognition.ZDeg.inv_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ZDeg.inv_entry

/-- info: 'SkewRibbonRecognition.raised_entry_zdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.raised_entry_zdeg

/-- info: 'SkewRibbonRecognition.raised_cost_neg_example' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.raised_cost_neg_example
