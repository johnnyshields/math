-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/AxiomCheckE3.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.CellCut.Saturation.Core.Gaps
import SkewRibbonPeriod.CellCut.Saturation.Core.StripRecords
import SkewRibbonPeriod.CellCut.Saturation.Core.TransportCount
import SkewRibbonPeriod.CellCut.Saturation.Core.VertexCount
import SkewRibbonPeriod.CellCut.Saturation.Core.DegreeBound
import SkewRibbonPeriod.CellCut.Saturation.Core.ProfileChild
import SkewRibbonPeriod.CellCut.Saturation.Core.BridgeSaturation
import SkewRibbonPeriod.CellCut.Saturation.Core.CellCutFinal
import SkewRibbonPeriod.CellCut.Saturation.Core.TransportSigned
import SkewRibbonPeriod.CellCut.Saturation.Core.ProfileCut
import SkewRibbonPeriod.CellCut.Saturation.Core.GapCount

/-!
# Axiom guard for the saturation core, gap lane

Pins the axiom footprint of the gap and interval-cycle results of `app:cell-cut`.

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.boardDet_gapForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardDet_gapForm

/-- info: 'SkewRibbonPeriod.gaps_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.gaps_zero_one

/-- info: 'SkewRibbonPeriod.profile_hessenberg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.profile_hessenberg

/-- info: 'SkewRibbonPeriod.profile_gapForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.profile_gapForm

/-- info: 'SkewRibbonPeriod.cell_cut_of_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cell_cut_of_records
/-- info: 'SkewRibbonPeriod.hone_of_one_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hone_of_one_strip
/-- info: 'SkewRibbonPeriod.jump_zero_of_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.jump_zero_of_bits

/-- info: 'SkewRibbonPeriod.degrees_constant_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.degrees_constant_of_dvd
/-- info: 'SkewRibbonPeriod.unit_transport_of_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.unit_transport_of_constant

/-- info: 'SkewRibbonPeriod.live_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.live_window

/-- info: 'SkewRibbonPeriod.physCut_ordDegLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.physCut_ordDegLe
/-- info: 'SkewRibbonPeriod.card_windowRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_windowRows
/-- info: 'SkewRibbonPeriod.hessenberg_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hessenberg_chain

/-- info: 'SkewRibbonPeriod.term_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.term_top_iff

/-- info: 'SkewRibbonPeriod.psi_profile_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.psi_profile_child

/-- info: 'SkewRibbonPeriod.bridge_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.bridge_sets
/-- info: 'SkewRibbonPeriod.board_bead_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.board_bead_sets
/-- info: 'SkewRibbonPeriod.one_strip_f0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.one_strip_f0
/-- info: 'SkewRibbonPeriod.cell_cut_of_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cell_cut_of_saturation

/-- info: 'SkewRibbonPeriod.thm_cell_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.thm_cell_cut
/-- info: 'SkewRibbonPeriod.hdiv_of_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hdiv_of_weight
/-- info: 'SkewRibbonPeriod.zeroEdge_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeroEdge_transport
/-- info: 'SkewRibbonPeriod.card_gapOne_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_gapOne_eq

/-- info: 'SkewRibbonPeriod.hconst_of_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hconst_of_signed
/-- info: 'SkewRibbonPeriod.one_strip_f1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.one_strip_f1
/-- info: 'SkewRibbonPeriod.profile_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.profile_frame

/-- info: 'SkewRibbonPeriod.thm_cell_cut_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.thm_cell_cut_profile
/-- info: 'SkewRibbonPeriod.thm_cell_cut_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.thm_cell_cut_signed
/-- info: 'SkewRibbonPeriod.board_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.board_live
