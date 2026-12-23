-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/RibbonImage/AxiomCheckA3r.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.RibbonImage.RibbonImage

/-!
# Exact axiom footprint guards for the ribbon image projection

Each guarded declaration depends on exactly the listed axioms.
-/

/-- info: 'SkewRibbonPeriod.coarseSpec_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coarseSpec_complete

/-- info: 'SkewRibbonPeriod.coarseSpec_ribQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coarseSpec_ribQ

/-- info: 'SkewRibbonPeriod.scaleTwist_ribQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.scaleTwist_ribQ

/-- info: 'SkewRibbonPeriod.scaleTwist_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.scaleTwist_injective

/-- info: 'SkewRibbonPeriod.ribbon_image_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_image_core

/-- info: 'SkewRibbonPeriod.ribbonDet_eq_ribQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbonDet_eq_ribQ

/-- info: 'SkewRibbonPeriod.ribbonBoundary_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbonBoundary_strictMono

/-- info: 'SkewRibbonPeriod.profile_schur_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.profile_schur_ribbon

/-- info: 'SkewRibbonPeriod.sameRow_cells_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.sameRow_cells_iff

/-- info: 'SkewRibbonPeriod.noSameRow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.noSameRow_iff

/-- info: 'SkewRibbonPeriod.ribbonCuts_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbonCuts_translate

/-- info: 'SkewRibbonPeriod.ribbonCuts_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbonCuts_cells

/-- info: 'SkewRibbonPeriod.IsRibbon.exists_gap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.IsRibbon.exists_gap_zero

/-- info: 'SkewRibbonPeriod.cellSchur_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellSchur_ribbon

/-- info: 'SkewRibbonPeriod.isRibbon_of_card_eq_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isRibbon_of_card_eq_span

/-- info: 'SkewRibbonPeriod.emptyMark_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.emptyMark_period

/-- info: 'SkewRibbonPeriod.mem_rowComposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_rowComposite

/-- info: 'SkewRibbonPeriod.rowComposite_minContent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowComposite_minContent

/-- info: 'SkewRibbonPeriod.rowComposite_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowComposite_card

/-- info: 'SkewRibbonPeriod.rowComposite_isRibbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowComposite_isRibbon

/-- info: 'SkewRibbonPeriod.rowComposite_numRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowComposite_numRows

/-- info: 'SkewRibbonPeriod.rowComposite_noCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowComposite_noCut

/-- info: 'SkewRibbonPeriod.coarseSpec_fineRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coarseSpec_fineRow

/-- info: 'SkewRibbonPeriod.ribbon_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_image

/-- info: 'SkewRibbonPeriod.isRibbon_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isRibbon_antitranspose

/-- info: 'SkewRibbonPeriod.compositionMap_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compositionMap_anti

/-- info: 'SkewRibbonPeriod.ribbon_image_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_image_vertical
