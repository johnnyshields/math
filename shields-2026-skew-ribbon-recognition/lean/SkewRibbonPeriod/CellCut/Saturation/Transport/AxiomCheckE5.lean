-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/AxiomCheckE5.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.CellCut.Saturation.Transport.ShavedTop
import SkewRibbonPeriod.CellCut.Saturation.Transport.Gate
import SkewRibbonPeriod.CellCut.Saturation.Transport.RibbonBridge
import SkewRibbonPeriod.CellCut.Saturation.Transport.BoardSaturation
import SkewRibbonPeriod.CellCut.Saturation.Transport.TransportLeastCost
import SkewRibbonPeriod.CellCut.Saturation.Transport.TransportFamilies
import SkewRibbonPeriod.CellCut.Saturation.Transport.TransportCutTop
import SkewRibbonPeriod.CellCut.Saturation.Transport.Endpoints
import SkewRibbonPeriod.CellCut.Saturation.Transport.LiveWindow
import SkewRibbonPeriod.CellCut.ConsumerForm
import SkewRibbonPeriod.CellCut.Saturation.Core.CellCutTheorem

/-!
# Axiom footprint guards for the ribbon vertex-saturation development
-/

/-- info: 'SkewRibbonPeriod.ribQ_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribQ_succ

/-- info: 'SkewRibbonPeriod.vertDer_ribQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.vertDer_ribQ

/-- info: 'SkewRibbonPeriod.vertexW_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.vertexW_closed

/-- info: 'SkewRibbonPeriod.vertexW_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.vertexW_live

/-- info: 'SkewRibbonPeriod.vertDer_ribQ_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.vertDer_ribQ_live

/-- info: 'SkewRibbonPeriod.ribCost_le_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribCost_le_lt

/-- info: 'SkewRibbonPeriod.coeff_ribQ_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coeff_ribQ_min

/-- info: 'SkewRibbonPeriod.coeff_ribQ_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coeff_ribQ_top

/-- info: 'SkewRibbonPeriod.equal_cost_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.equal_cost_of_dvd

/-- info: 'SkewRibbonPeriod.segCuts_succ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.segCuts_succ_eq

/-- info: 'SkewRibbonPeriod.mask_of_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mask_of_live

/-- info: 'SkewRibbonPeriod.vertex_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.vertex_saturation

/-- info: 'SkewRibbonPeriod.gate_of_pderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.gate_of_pderiv

/-- info: 'SkewRibbonPeriod.ribQ_image_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribQ_image_eq

/-- info: 'SkewRibbonPeriod.board_vertex_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.board_vertex_saturation

/-- info: 'SkewRibbonPeriod.ribbonDet_eq_ribQ_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbonDet_eq_ribQ_shift

/-- info: 'SkewRibbonPeriod.pderiv_psi_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pderiv_psi_top

/-- info: 'SkewRibbonPeriod.coeff_pderiv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coeff_pderiv_zero

/-- info: 'SkewRibbonPeriod.unit_transport_least_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.unit_transport_least_cost

/-- info: 'SkewRibbonPeriod.unit_transport_families' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.unit_transport_families

/-- info: 'SkewRibbonPeriod.unit_transport_cut_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.unit_transport_cut_top

/-- info: 'SkewRibbonPeriod.CutTopSigned.leastCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.CutTopSigned.leastCost

/-- info: 'SkewRibbonPeriod.vertexW_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.vertexW_ne_zero_iff

/-- info: 'SkewRibbonPeriod.vertexW_zero_blind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.vertexW_zero_blind

/-- info: 'SkewRibbonPeriod.vertexW_top_blind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.vertexW_top_blind

/-- info: 'SkewRibbonPeriod.physCut_zero_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.physCut_zero_outside

/-- info: 'SkewRibbonPeriod.hdiv_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hdiv_live

/-- info: 'SkewRibbonPeriod.windowRows_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.windowRows_const

/-- info: 'SkewRibbonPeriod.cell_cut_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cell_cut_consumer

/-- info: 'SkewRibbonPeriod.cutTopSigned_of_shaved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cutTopSigned_of_shaved

/-- info: 'SkewRibbonPeriod.topCut_eq_physCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.topCut_eq_physCut

/-- info: 'SkewRibbonPeriod.topCut_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.topCut_succ

/-- info: 'SkewRibbonPeriod.CostDom.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.CostDom.mul

/-- info: 'SkewRibbonPeriod.CostDom.coeff_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.CostDom.coeff_mul

/-- info: 'SkewRibbonPeriod.block_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.block_cost

/-- info: 'SkewRibbonPeriod.merge_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.merge_lt

/-- info: 'SkewRibbonPeriod.topD_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.topD_dom

/-- info: 'SkewRibbonPeriod.marked_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.marked_cost

/-- info: 'SkewRibbonPeriod.topCut_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.topCut_dom

/-- info: 'SkewRibbonPeriod.gCount_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.gCount_window

/-- info: 'SkewRibbonPeriod.cofC_eq_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cofC_eq_window

/-- info: 'SkewRibbonPeriod.shaved_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.shaved_col

/-- info: 'SkewRibbonPeriod.shavedTopSigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.shavedTopSigned

/-- info: 'SkewRibbonPeriod.signed_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.signed_live

/-- info: 'SkewRibbonPeriod.thm_cell_cut_board' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.thm_cell_cut_board

/-- info: 'SkewRibbonPeriod.thm_cell_cut_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.thm_cell_cut_full

/-- info: 'SkewRibbonPeriod.board_m_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.board_m_nonneg

/-- info: 'SkewRibbonPeriod.thm_cell_cut_board_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.thm_cell_cut_board_int

/-- info: 'SkewRibbonPeriod.thm_cell_cut_full_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.thm_cell_cut_full_int
