-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/AxiomCheckE.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/

import SkewRibbonPeriod.CellCut.Operators
import SkewRibbonPeriod.CellCut.CutTelescope
import SkewRibbonPeriod.CellCut.SlotCount
import SkewRibbonPeriod.CellCut.HessenbergRecurrence
import SkewRibbonPeriod.CellCut.BoardMatrix
import SkewRibbonPeriod.CellCut.StripDifference
import SkewRibbonPeriod.CellCut.JumpRemainder
import SkewRibbonPeriod.CellCut.BlockSplit
import SkewRibbonPeriod.CellCut.TopSign
import SkewRibbonPeriod.CellCut.CellCutAssembly
import SkewRibbonPeriod.Empty.SeamArithmetic
import SkewRibbonPeriod.Empty.Defs
import SkewRibbonPeriod.Empty.RowCount
import SkewRibbonPeriod.Empty.RibbonDerivative
import SkewRibbonPeriod.Empty.WeightedPeeling
import SkewRibbonPeriod.Empty.KappaLead
import SkewRibbonPeriod.Empty.ExitCases
import SkewRibbonPeriod.Empty.CornerKappa
import SkewRibbonPeriod.Empty.ContactEval
import SkewRibbonPeriod.Empty.Bodies
import SkewRibbonPeriod.Empty.FineWilf
import SkewRibbonPeriod.Empty.WittCurrent
import SkewRibbonPeriod.Empty.CoframeRestrict
import SkewRibbonPeriod.Empty.WittEval
import SkewRibbonPeriod.Empty.ContactDet
import SkewRibbonPeriod.Empty.WittAnnihilator
import SkewRibbonPeriod.Empty.SeamArithmetic
import SkewRibbonPeriod.Empty.Defs
import SkewRibbonPeriod.Empty.RowCount
import SkewRibbonPeriod.Empty.RibbonDerivative

import SkewRibbonPeriod.Empty.FourSum
import SkewRibbonPeriod.Empty.FourSumCoherent
import SkewRibbonPeriod.Empty.LabelCoframes
import SkewRibbonPeriod.Empty.WindowMatch
import SkewRibbonPeriod.Empty.SrcAnnihilator
import SkewRibbonPeriod.Empty.RowPower
import SkewRibbonPeriod.Empty.ExitOne
import SkewRibbonPeriod.Empty.ExitAssembly
import SkewRibbonPeriod.Empty.ExitFactors
import SkewRibbonPeriod.Empty.ResidueTop
import SkewRibbonPeriod.Empty.ExitRows
import SkewRibbonPeriod.Empty.SeamBands
import SkewRibbonPeriod.Empty.SeamTop
import SkewRibbonPeriod.Empty.SeamHeights
import SkewRibbonPeriod.Empty.SeamWords
import SkewRibbonPeriod.Empty.SeamClass
import SkewRibbonPeriod.Empty.SeamFloor
import SkewRibbonPeriod.Empty.SeamSample
import SkewRibbonPeriod.Empty.SeamExit
import SkewRibbonPeriod.Empty.ZeroRemainderWindows
import SkewRibbonPeriod.Empty.ZeroRemainderFrame
import SkewRibbonPeriod.Empty.CoincidentRowFrame
import SkewRibbonPeriod.Empty.MixedCoreOffset
import SkewRibbonPeriod.Empty.CoincidentFrameLine
import SkewRibbonPeriod.Empty.IndicatorGeneral
import SkewRibbonPeriod.Empty.CoprimeCutsLine
import SkewRibbonPeriod.Empty.CoincidentLineIndicator
/-!
# Exact axiom footprint guards for the cell-cut and empty-overlap modules

Each guarded declaration depends on exactly the listed axioms.
-/

/-- info: 'SkewRibbonPeriod.hallDer_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hallDer_X

/-- info: 'SkewRibbonPeriod.weightDer_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.weightDer_X

/-- info: 'SkewRibbonPeriod.hallDer_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hallDer_complete

/-- info: 'SkewRibbonPeriod.weightDer_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.weightDer_complete

/-- info: 'SkewRibbonPeriod.wittDer_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wittDer_complete

/-- info: 'SkewRibbonPeriod.wittDer_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wittDer_bracket

/-- info: 'SkewRibbonPeriod.wittDer_add_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wittDer_add_eq_zero

/-- info: 'SkewRibbonPeriod.wittDer_comb_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wittDer_comb_eq_zero

/-- info: 'SkewRibbonPeriod.exists_inverse_residue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_inverse_residue

/-- info: 'SkewRibbonPeriod.exists_cofactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_cofactor

/-- info: 'SkewRibbonPeriod.index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.index_eq

/-- info: 'SkewRibbonPeriod.column_rows_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.column_rows_gt

/-- info: 'SkewRibbonPeriod.mul_dvd_of_coprime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mul_dvd_of_coprime

/-- info: 'SkewRibbonPeriod.cut_eq_of_jumps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cut_eq_of_jumps

/-- info: 'SkewRibbonPeriod.sum_cuts_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.sum_cuts_eq

/-- info: 'SkewRibbonPeriod.remainder_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.remainder_eq

/-- info: 'SkewRibbonPeriod.vertex_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.vertex_count

/-- info: 'SkewRibbonPeriod.card_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_split

/-- info: 'SkewRibbonPeriod.slot_loss' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_loss

/-- info: 'SkewRibbonPeriod.cut_sign' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cut_sign

/-- info: 'SkewRibbonPeriod.leadDet_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.leadDet_zero

/-- info: 'SkewRibbonPeriod.det_hessMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_hessMat

/-- info: 'SkewRibbonPeriod.derivation_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.derivation_prod

/-- info: 'SkewRibbonPeriod.derivation_det_eq_sum_updateCol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.derivation_det_eq_sum_updateCol

/-- info: 'SkewRibbonPeriod.det_updateCol_eq_sum_cof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_updateCol_eq_sum_cof

/-- info: 'SkewRibbonPeriod.derivation_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.derivation_det

/-- info: 'SkewRibbonPeriod.hallDer_boardDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hallDer_boardDet

/-- info: 'SkewRibbonPeriod.weightDer_boardDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.weightDer_boardDet

/-- info: 'SkewRibbonPeriod.weight_eq_sum_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.weight_eq_sum_cut

/-- info: 'SkewRibbonPeriod.weightDer_boardDet_eq_sum_physCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.weightDer_boardDet_eq_sum_physCut

/-- info: 'SkewRibbonPeriod.hh_eq_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hh_eq_complete

/-- info: 'SkewRibbonPeriod.boardDet_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardDet_profile

/-- info: 'SkewRibbonPeriod.boardQ_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardQ_profile

/-- info: 'SkewRibbonPeriod.derivation_det_eq_sum_updateRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.derivation_det_eq_sum_updateRow

/-- info: 'SkewRibbonPeriod.cof_eq_updateRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cof_eq_updateRow

/-- info: 'SkewRibbonPeriod.det_updateRow_eq_sum_cof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_updateRow_eq_sum_cof

/-- info: 'SkewRibbonPeriod.rowRep_eq_det_updateRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowRep_eq_det_updateRow

/-- info: 'SkewRibbonPeriod.colRep_eq_det_updateCol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.colRep_eq_det_updateCol

/-- info: 'SkewRibbonPeriod.hallDer_boardDet_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hallDer_boardDet_rows

/-- info: 'SkewRibbonPeriod.hallDer_boardDet_cols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hallDer_boardDet_cols

/-- info: 'SkewRibbonPeriod.weightDer_boardDet_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.weightDer_boardDet_rep

/-- info: 'SkewRibbonPeriod.sum_rowRep_eq_sum_colRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.sum_rowRep_eq_sum_colRep

/-- info: 'SkewRibbonPeriod.colRep_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.colRep_eq_sum

/-- info: 'SkewRibbonPeriod.rowRep_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowRep_eq_sum

/-- info: 'SkewRibbonPeriod.physCut_succ_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.physCut_succ_sub

/-- info: 'SkewRibbonPeriod.weightDer_boardDet_of_jumps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.weightDer_boardDet_of_jumps

/-- info: 'SkewRibbonPeriod.remainder_of_jumps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.remainder_of_jumps

/-- info: 'SkewRibbonPeriod.boardDet_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardDet_split

/-- info: 'SkewRibbonPeriod.det_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_split

/-- info: 'SkewRibbonPeriod.boardDet_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardDet_connected

/-- info: 'SkewRibbonPeriod.boardDet_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardDet_components

/-- info: 'SkewRibbonPeriod.pderiv_list_prod_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pderiv_list_prod_eq_zero

/-- info: 'SkewRibbonPeriod.degreeOf_list_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.degreeOf_list_prod

/-- info: 'SkewRibbonPeriod.schur_eq_X_one_of_dvd_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.schur_eq_X_one_of_dvd_pow

/-- info: 'SkewRibbonPeriod.pderiv_schur_eq_zero_of_span_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pderiv_schur_eq_zero_of_span_lt

/-- info: 'SkewRibbonPeriod.top_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.top_component

/-- info: 'SkewRibbonPeriod.degreeOf_boardDet_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.degreeOf_boardDet_le_one

/-- info: 'SkewRibbonPeriod.boardDet_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardDet_factorization

/-- info: 'SkewRibbonPeriod.pderiv_top_schur_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pderiv_top_schur_sign

/-- info: 'SkewRibbonPeriod.cell_cut_connected_predecessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cell_cut_connected_predecessor

/-- info: 'SkewRibbonPeriod.boardDet_row_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardDet_row_perm

/-- info: 'SkewRibbonPeriod.boardDet_col_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardDet_col_perm

/-- info: 'SkewRibbonPeriod.boardDet_eq_zero_of_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardDet_eq_zero_of_row

/-- info: 'SkewRibbonPeriod.boardDet_eq_zero_of_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardDet_eq_zero_of_col

/-- info: 'SkewRibbonPeriod.exists_sort_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_sort_strictAnti

/-- info: 'SkewRibbonPeriod.boardDet_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardDet_sorted

/-- info: 'SkewRibbonPeriod.cell_cut_assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cell_cut_assembly

/-- info: 'SkewRibbonPeriod.degreeOf_le_one_of_pderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.degreeOf_le_one_of_pderiv

/-- info: 'SkewRibbonPeriod.degreeOf_span_schur_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.degreeOf_span_schur_ne_zero

/-- info: 'SkewRibbonPeriod.top_component_of_vars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.top_component_of_vars

/-- info: 'SkewRibbonPeriod.degreeOf_eq_zero_of_mem_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.degreeOf_eq_zero_of_mem_supported

/-- info: 'SkewRibbonPeriod.rowRep_eq_zero_of_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowRep_eq_zero_of_row

/-- info: 'SkewRibbonPeriod.colRep_eq_zero_of_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.colRep_eq_zero_of_col

/-- info: 'SkewRibbonPeriod.jumpAt_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.jumpAt_inner

/-- info: 'SkewRibbonPeriod.jumpAt_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.jumpAt_outer

/-- info: 'SkewRibbonPeriod.injective_update_of_not_mem' does not depend on any axioms -/
#guard_msgs in
#print axioms SkewRibbonPeriod.injective_update_of_not_mem

/-- info: 'SkewRibbonPeriod.jumpAt_single_board' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.jumpAt_single_board

/-- info: 'SkewRibbonPeriod.boardDet_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardDet_eq_zero_of_lt

/-- info: 'SkewRibbonPeriod.empty_seams_integers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.empty_seams_integers

/-- info: 'SkewRibbonPeriod.IsRibbon.content_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.IsRibbon.content_injOn

/-- info: 'SkewRibbonPeriod.card_compose_empty_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_compose_empty_ribbon

/-- info: 'SkewRibbonPeriod.IsRibbon.card_eq_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.IsRibbon.card_eq_span

/-- info: 'SkewRibbonPeriod.translate_card'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.translate_card'

/-- info: 'SkewRibbonPeriod.chart_parent_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chart_parent_facts

/-- info: 'SkewRibbonPeriod.empty_seams_integer_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.empty_seams_integer_clause

/-- info: 'SkewRibbonPeriod.mem_rowSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_rowSet_iff

/-- info: 'SkewRibbonPeriod.rowSet_eq_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowSet_eq_Icc

/-- info: 'SkewRibbonPeriod.numRows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.numRows_eq

/-- info: 'SkewRibbonPeriod.biUnion_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.biUnion_windows

/-- info: 'SkewRibbonPeriod.IsRibbon.row_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.IsRibbon.row_eq

/-- info: 'SkewRibbonPeriod.IsRibbon.diagHi_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.IsRibbon.diagHi_eq

/-- info: 'SkewRibbonPeriod.compose_empty_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compose_empty_eq

/-- info: 'SkewRibbonPeriod.numRows_compose_empty_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.numRows_compose_empty_ribbon

/-- info: 'SkewRibbonPeriod.cof_top_right_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cof_top_right_ribbon

/-- info: 'SkewRibbonPeriod.weightDer_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.weightDer_ribbon

/-- info: 'SkewRibbonPeriod.IsRibbon.rowOverlap_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.IsRibbon.rowOverlap_le_one

/-- info: 'SkewRibbonPeriod.IsRibbon.exists_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.IsRibbon.exists_profile

/-- info: 'SkewRibbonPeriod.weightDer_cellSchur_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.weightDer_cellSchur_ribbon

/-- info: 'SkewRibbonPeriod.wDeriv_eq_weightDer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wDeriv_eq_weightDer

/-- info: 'SkewRibbonPeriod.compose_singleton_emptyMark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compose_singleton_emptyMark

/-- info: 'SkewRibbonPeriod.fullNormalizer_empty_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fullNormalizer_empty_ribbon

/-- info: 'SkewRibbonPeriod.period_emptyMarkH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_emptyMarkH

/-- info: 'SkewRibbonPeriod.weighted_peeling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.weighted_peeling

/-- info: 'SkewRibbonPeriod.peeling_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.peeling_cancel

/-- info: 'SkewRibbonPeriod.cellSchur_vars_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellSchur_vars_le

/-- info: 'SkewRibbonPeriod.pDeriv_eq_pderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pDeriv_eq_pderiv

/-- info: 'SkewRibbonPeriod.derivation_C_mul'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.derivation_C_mul'

/-- info: 'SkewRibbonPeriod.QN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.QN

/-- info: 'SkewRibbonPeriod.neg_one_pow_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.neg_one_pow_congr

/-- info: 'SkewRibbonPeriod.weighted_peeling_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.weighted_peeling_Q

/-- info: 'SkewRibbonPeriod.LeadC.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.LeadC.mul

/-- info: 'SkewRibbonPeriod.LeadC.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.LeadC.add

/-- info: 'SkewRibbonPeriod.leadC_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.leadC_one

/-- info: 'SkewRibbonPeriod.LeadC.pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.LeadC.pow

/-- info: 'SkewRibbonPeriod.LeadC.coeff_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.LeadC.coeff_ne_zero

/-- info: 'SkewRibbonPeriod.eq_of_pow_eq_of_leadC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.eq_of_pow_eq_of_leadC

/-- info: 'SkewRibbonPeriod.pderiv_schur_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pderiv_schur_top

/-- info: 'SkewRibbonPeriod.leadC_betaDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.leadC_betaDet

/-- info: 'SkewRibbonPeriod.kappa_leadC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.kappa_leadC

/-- info: 'SkewRibbonPeriod.kappa_eq_of_pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.kappa_eq_of_pow_eq

/-- info: 'SkewRibbonPeriod.leadC_cellSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.leadC_cellSchur

/-- info: 'SkewRibbonPeriod.eq_of_eq_sign_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.eq_of_eq_sign_mul

/-- info: 'SkewRibbonPeriod.exit_mu_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exit_mu_ge_two

/-- info: 'SkewRibbonPeriod.kappa_eq_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.kappa_eq_interior

/-- info: 'SkewRibbonPeriod.diagramInterior_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.diagramInterior_ribbon

/-- info: 'SkewRibbonPeriod.interior_compose_empty_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.interior_compose_empty_ribbon

/-- info: 'SkewRibbonPeriod.exit_mu_ge_two_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exit_mu_ge_two_derived

/-- info: 'SkewRibbonPeriod.letterOf_hLetters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.letterOf_hLetters

/-- info: 'SkewRibbonPeriod.properMatrixOf_hLetters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.properMatrixOf_hLetters

/-- info: 'SkewRibbonPeriod.topVecOf_hLetters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.topVecOf_hLetters

/-- info: 'SkewRibbonPeriod.coframe_row_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coframe_row_eq

/-- info: 'SkewRibbonPeriod.nearConcat_nil_right' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.nearConcat_nil_right

/-- info: 'SkewRibbonPeriod.nearConcat_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.nearConcat_eq

/-- info: 'SkewRibbonPeriod.sum_nearConcat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.sum_nearConcat

/-- info: 'SkewRibbonPeriod.length_nearConcat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.length_nearConcat

/-- info: 'SkewRibbonPeriod.nearConcat_ne_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.nearConcat_ne_nil

/-- info: 'SkewRibbonPeriod.nearConcat_assoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.nearConcat_assoc

/-- info: 'SkewRibbonPeriod.window_eq_of_const' does not depend on any axioms -/
#guard_msgs in
#print axioms SkewRibbonPeriod.window_eq_of_const

/-- info: 'SkewRibbonPeriod.fine_wilf_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fine_wilf_step

/-- info: 'SkewRibbonPeriod.fine_wilf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fine_wilf

/-- info: 'SkewRibbonPeriod.rightContactVec_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rightContactVec_last

/-- info: 'SkewRibbonPeriod.rightContactVec_castSucc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rightContactVec_castSucc

/-- info: 'SkewRibbonPeriod.rightContactVec_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rightContactVec_row

/-- info: 'SkewRibbonPeriod.rightContactVec_supp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rightContactVec_supp

/-- info: 'SkewRibbonPeriod.leftCoframe_col_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.leftCoframe_col_eq

/-- info: 'SkewRibbonPeriod.leftContactVec_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.leftContactVec_zero

/-- info: 'SkewRibbonPeriod.leftContactVec_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.leftContactVec_succ

/-- info: 'SkewRibbonPeriod.leftContactVec_supp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.leftContactVec_supp

/-- info: 'SkewRibbonPeriod.leftContactVec_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.leftContactVec_col

/-- info: 'SkewRibbonPeriod.Response.wittK_iota_hh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.wittK_iota_hh

/-- info: 'SkewRibbonPeriod.Response.wittK_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.wittK_coeff_zero

/-- info: 'SkewRibbonPeriod.Response.derivation_srcF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.derivation_srcF

/-- info: 'SkewRibbonPeriod.Response.sum_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.sum_indicator

/-- info: 'SkewRibbonPeriod.Response.wittK_srcF_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.wittK_srcF_eq_sum

/-- info: 'SkewRibbonPeriod.Response.wittK_srcF_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.wittK_srcF_current

/-- info: 'SkewRibbonPeriod.coframe_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coframe_restrict

/-- info: 'SkewRibbonPeriod.leftCoframe_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.leftCoframe_restrict

/-- info: 'SkewRibbonPeriod.Response.inv_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.inv_map_eq

/-- info: 'SkewRibbonPeriod.Response.evU_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.evU_eq

/-- info: 'SkewRibbonPeriod.Response.evV_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.evV_eq

/-- info: 'SkewRibbonPeriod.Response.evR_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.evR_eq

/-- info: 'SkewRibbonPeriod.Response.evL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.evL_eq

/-- info: 'SkewRibbonPeriod.Response.evSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.evSum_eq

/-- info: 'SkewRibbonPeriod.Response.evSum_iota_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.evSum_iota_eq

/-- info: 'SkewRibbonPeriod.Response.evSum_eq_zero_of_witt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.evSum_eq_zero_of_witt

/-- info: 'SkewRibbonPeriod.det_properMatrix_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_properMatrix_ribbon

/-- info: 'SkewRibbonPeriod.Response.fourSum_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.fourSum_smul

/-- info: 'SkewRibbonPeriod.Response.fourSum_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.fourSum_comp

/-- info: 'SkewRibbonPeriod.Response.wittK_srcF_eq_fourSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.wittK_srcF_eq_fourSum

/-- info: 'SkewRibbonPeriod.Response.fourSum_eq_zero_of_witt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.fourSum_eq_zero_of_witt

/-- info: 'SkewRibbonPeriod.Response.nuEval_hh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.nuEval_hh

/-- info: 'SkewRibbonPeriod.Response.fourSum_hSeries_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.fourSum_hSeries_eq_zero

/-- info: 'SkewRibbonPeriod.exists_right_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_right_contact

/-- info: 'SkewRibbonPeriod.exists_left_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_left_contact

/-- info: 'SkewRibbonPeriod.coframeR_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coframeR_row

/-- info: 'SkewRibbonPeriod.coframeL_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coframeL_col

/-- info: 'SkewRibbonPeriod.fourSum_eq_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fourSum_eq_double

/-- info: 'SkewRibbonPeriod.contact_rigidity_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.contact_rigidity_ex

/-- info: 'SkewRibbonPeriod.heights_proper_feas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.heights_proper_feas

/-- info: 'SkewRibbonPeriod.restR_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.restR_row

/-- info: 'SkewRibbonPeriod.restL_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.restL_col

/-- info: 'SkewRibbonPeriod.fourSum_eq_neg_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fourSum_eq_neg_balanced

/-- info: 'SkewRibbonPeriod.window_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.window_match

/-- info: 'SkewRibbonPeriod.Response.clockDer_eq_wittDer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.clockDer_eq_wittDer

/-- info: 'SkewRibbonPeriod.Response.commutator_pderiv_witt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.commutator_pderiv_witt

/-- info: 'SkewRibbonPeriod.Response.pderiv_det_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.pderiv_det_top

/-- info: 'SkewRibbonPeriod.Response.witt_kappa_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.witt_kappa_eq_zero

/-- info: 'SkewRibbonPeriod.Response.iota_det_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.iota_det_eq

/-- info: 'SkewRibbonPeriod.Response.wittK_srcF_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.wittK_srcF_eq_zero

/-- info: 'SkewRibbonPeriod.clockDer_eq_wDeriv_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clockDer_eq_wDeriv_sub

/-- info: 'SkewRibbonPeriod.row_power_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.row_power_clock

/-- info: 'SkewRibbonPeriod.kappa_ne_zero_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.kappa_ne_zero_profile

/-- info: 'SkewRibbonPeriod.heights_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.heights_profile

/-- info: 'SkewRibbonPeriod.empty_exit_witt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.empty_exit_witt

/-- info: 'SkewRibbonPeriod.srcF_desc_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.srcF_desc_eq

/-- info: 'SkewRibbonPeriod.empty_exit_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.empty_exit_windows

/-- info: 'SkewRibbonPeriod.empty_exit_windows_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.empty_exit_windows_of_rows

/-- info: 'SkewRibbonPeriod.eq_emptyMarkH_of_markKind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.eq_emptyMarkH_of_markKind

/-- info: 'SkewRibbonPeriod.span_eq_period_of_markKind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.span_eq_period_of_markKind

/-- info: 'SkewRibbonPeriod.compose_emptyMarkH_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compose_emptyMarkH_assoc

/-- info: 'SkewRibbonPeriod.span_compose_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.span_compose_line

/-- info: 'SkewRibbonPeriod.period_eq_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_eq_of_lower

/-- info: 'SkewRibbonPeriod.Comparison.inner_not_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Comparison.inner_not_line

/-- info: 'SkewRibbonPeriod.schur_regrouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.schur_regrouped

/-- info: 'SkewRibbonPeriod.empty_exit_of_outer_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.empty_exit_of_outer_factors

/-- info: 'SkewRibbonPeriod.compose_emptyMarkH_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compose_emptyMarkH_singleton

/-- info: 'SkewRibbonPeriod.empty_exit_of_native_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.empty_exit_of_native_factor

/-- info: 'SkewRibbonPeriod.emptyExit_of_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.emptyExit_of_factors

/-- info: 'SkewRibbonPeriod.bandTop_boardDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.bandTop_boardDet

/-- info: 'SkewRibbonPeriod.bandAbove_boardDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.bandAbove_boardDet

/-- info: 'SkewRibbonPeriod.residueTopMat_det_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.residueTopMat_det_blocks

/-- info: 'SkewRibbonPeriod.isRibbon_of_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isRibbon_of_interior

/-- info: 'SkewRibbonPeriod.outerLineSplit_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.outerLineSplit_of_rows

/-- info: 'SkewRibbonPeriod.span_emptyMarkH_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.span_emptyMarkH_compose

/-- info: 'SkewRibbonPeriod.span_parent_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.span_parent_empty

/-- info: 'SkewRibbonPeriod.span_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.span_of_split

/-- info: 'SkewRibbonPeriod.empty_exit_of_splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.empty_exit_of_splits

/-- info: 'SkewRibbonPeriod.empty_exit_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.empty_exit_of_rows

/-- info: 'SkewRibbonPeriod.residueTopMat_det_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.residueTopMat_det_keys

/-- info: 'SkewRibbonPeriod.bandTop_boardDet_bands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.bandTop_boardDet_bands

/-- info: 'SkewRibbonPeriod.eq_C_mul_of_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.eq_C_mul_of_mul_eq

/-- info: 'SkewRibbonPeriod.boardDet_ne_zero_of_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardDet_ne_zero_of_count

/-- info: 'SkewRibbonPeriod.boardDet_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardDet_scale

/-- info: 'SkewRibbonPeriod.schur_eq_of_eq_C_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.schur_eq_of_eq_C_mul

/-- info: 'SkewRibbonPeriod.native_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.native_chain

/-- info: 'SkewRibbonPeriod.emptyNatives_hasPHeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.emptyNatives_hasPHeights

/-- info: 'SkewRibbonPeriod.mem_xi_iff_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_xi_iff_word

/-- info: 'SkewRibbonPeriod.mem_zeta_iff_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_zeta_iff_word

/-- info: 'SkewRibbonPeriod.gridFlat_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.gridFlat_compose

/-- info: 'SkewRibbonPeriod.samples_xi_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.samples_xi_iff

/-- info: 'SkewRibbonPeriod.samples_zeta_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.samples_zeta_iff

/-- info: 'SkewRibbonPeriod.band_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.band_dom

/-- info: 'SkewRibbonPeriod.band_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.band_eq

/-- info: 'SkewRibbonPeriod.bot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.bot_eq

/-- info: 'SkewRibbonPeriod.samples_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.samples_top

/-- info: 'SkewRibbonPeriod.samples_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.samples_schur_eq

/-- info: 'SkewRibbonPeriod.samples_sampleOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.samples_sampleOf

/-- info: 'SkewRibbonPeriod.height_sampleOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.height_sampleOf

/-- info: 'SkewRibbonPeriod.GridFlat.of_hasPHeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.GridFlat.of_hasPHeights

/-- info: 'SkewRibbonPeriod.sample_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.sample_ribbon

/-- info: 'SkewRibbonPeriod.samples_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.samples_compose

/-- info: 'SkewRibbonPeriod.seam_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seam_schur_eq

/-- info: 'SkewRibbonPeriod.competing_outer_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.competing_outer_ribbon

/-- info: 'SkewRibbonPeriod.coprime_charts_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coprime_charts_axis

/-- info: 'SkewRibbonPeriod.rows_dvd_of_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rows_dvd_of_seam

/-- info: 'SkewRibbonPeriod.seam_outers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seam_outers

/-- info: 'SkewRibbonPeriod.window_standing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.window_standing

/-- info: 'SkewRibbonPeriod.nativeLineFactor_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.nativeLineFactor_of_shift

/-- info: 'SkewRibbonPeriod.window_data_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.window_data_of_rows

/-- info: 'SkewRibbonPeriod.emptySeamsFactors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.emptySeamsFactors

/-- info: 'SkewRibbonPeriod.emptyExit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.emptyExit

/-- info: 'SkewRibbonPeriod.eq_rowFactor_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.eq_rowFactor_of_shift

/-- info: 'SkewRibbonPeriod.line_factor_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.line_factor_cases

/-- info: 'SkewRibbonPeriod.false_of_row_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.false_of_row_factor

/-- info: 'SkewRibbonPeriod.zeroRemainderOneEmpty_of_bodies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeroRemainderOneEmpty_of_bodies

/-- info: 'SkewRibbonPeriod.zeroRemainderLines_of_bodies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeroRemainderLines_of_bodies

/-- info: 'SkewRibbonPeriod.words_shift_of_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.words_shift_of_clock

/-- info: 'SkewRibbonPeriod.rowFactor_of_clocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowFactor_of_clocks

/-- info: 'SkewRibbonPeriod.zeroRemainderBodies_of_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeroRemainderBodies_of_frame

/-- info: 'SkewRibbonPeriod.zeroRemainderOneEmpty_of_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeroRemainderOneEmpty_of_frame

/-- info: 'SkewRibbonPeriod.zeroRemainderLines_of_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeroRemainderLines_of_frame

/-- info: 'SkewRibbonPeriod.zeroRemainderFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeroRemainderFrame

/-- info: 'SkewRibbonPeriod.zeroRemainderOneEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeroRemainderOneEmpty

/-- info: 'SkewRibbonPeriod.zeroRemainderLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeroRemainderLines

/-- info: 'SkewRibbonPeriod.zeroRemainderHeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeroRemainderHeights

/-- info: 'SkewRibbonPeriod.zeroRemainderGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeroRemainderGrid

/-- info: 'SkewRibbonPeriod.zeroRemainderClocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeroRemainderClocks

/-- info: 'SkewRibbonPeriod.grid_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.grid_uniform

/-- info: 'SkewRibbonPeriod.any_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.any_sample

/-- info: 'SkewRibbonPeriod.pos_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pos_sample

/-- info: 'SkewRibbonPeriod.grid_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.grid_eq

/-- info: 'SkewRibbonPeriod.clock_of_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clock_of_grid

/-- info: 'SkewRibbonPeriod.hasP_both_of_core_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hasP_both_of_core_line

/-- info: 'SkewRibbonPeriod.hasT_both_of_descentChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hasT_both_of_descentChain

/-- info: 'SkewRibbonPeriod.isLine_outer_of_hasT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isLine_outer_of_hasT

/-- info: 'SkewRibbonPeriod.exists_core_chart_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_core_chart_line

/-- info: 'SkewRibbonPeriod.isRowDiagram_coreDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isRowDiagram_coreDiagram

/-- info: 'SkewRibbonPeriod.HasPHeights.hasP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.HasPHeights.hasP

/-- info: 'SkewRibbonPeriod.ribbon_chart_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_chart_ord

/-- info: 'SkewRibbonPeriod.ribbon_chart_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_chart_mix

/-- info: 'SkewRibbonPeriod.ribbon_chart_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_chart_empty

/-- info: 'SkewRibbonPeriod.Response.OrdBits.confine_row_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.OrdBits.confine_row_zero

/-- info: 'SkewRibbonPeriod.Response.MixBits.confine_row_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.MixBits.confine_row_zero

/-- info: 'SkewRibbonPeriod.coin_row_frame_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coin_row_frame_a

/-- info: 'SkewRibbonPeriod.dual_isPhases_coin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.dual_isPhases_coin

/-- info: 'SkewRibbonPeriod.isSourceMinimal_anti_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isSourceMinimal_anti_of

/-- info: 'SkewRibbonPeriod.exists_chart_anti_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_chart_anti_score

/-- info: 'SkewRibbonPeriod.coincident_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincident_data

/-- info: 'SkewRibbonPeriod.mixed_core_offset_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mixed_core_offset_d

/-- info: 'SkewRibbonPeriod.mixed_core_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mixed_core_offset

/-- info: 'SkewRibbonPeriod.IsTransportOf.of_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.IsTransportOf.of_anti

/-- info: 'SkewRibbonPeriod.coin_row_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coin_row_frame

/-- info: 'SkewRibbonPeriod.counterpart_core_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpart_core_chart

/-- info: 'SkewRibbonPeriod.coin_reader_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coin_reader_frame

/-- info: 'SkewRibbonPeriod.markKind_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.markKind_distinct

/-- info: 'SkewRibbonPeriod.oneCoincidentFrame_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.oneCoincidentFrame_of_line

/-- info: 'SkewRibbonPeriod.classCuts_ribQ_of_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.classCuts_ribQ_of_top

/-- info: 'SkewRibbonPeriod.counterpart_core_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpart_core_any

/-- info: 'SkewRibbonPeriod.coin_frame_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coin_frame_data

/-- info: 'SkewRibbonPeriod.row_eq_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.row_eq_compose

/-- info: 'SkewRibbonPeriod.line_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.line_factor

/-- info: 'SkewRibbonPeriod.twoCoincidentSplit_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.twoCoincidentSplit_of_line

/-- info: 'SkewRibbonPeriod.emptyMarkH_translate_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.emptyMarkH_translate_compose

/-- info: 'SkewRibbonPeriod.lineSplit_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lineSplit_normal

/-- info: 'SkewRibbonPeriod.gcd_cofactors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.gcd_cofactors

/-- info: 'SkewRibbonPeriod.ribbonCuts_cutRibbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbonCuts_cutRibbon

/-- info: 'SkewRibbonPeriod.numRows_cutRibbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.numRows_cutRibbon

/-- info: 'SkewRibbonPeriod.eval_ribQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.eval_ribQ

/-- info: 'SkewRibbonPeriod.card_cuts_eq_of_ribQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_cuts_eq_of_ribQ

/-- info: 'SkewRibbonPeriod.cellSchur_cutRibbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellSchur_cutRibbon

/-- info: 'SkewRibbonPeriod.cellSchur_cutRibbon_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellSchur_cutRibbon_eq

/-- info: 'SkewRibbonPeriod.periodic_ribbon_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.periodic_ribbon_row

/-- info: 'SkewRibbonPeriod.coprime_ribbons_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coprime_ribbons_line

/-- info: 'SkewRibbonPeriod.coprime_cuts_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coprime_cuts_whole

/-- info: 'SkewRibbonPeriod.CoinRowFrame.toCoinFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.CoinRowFrame.toCoinFrame

/-- info: 'SkewRibbonPeriod.coin_ribbon_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coin_ribbon_frame

/-- info: 'SkewRibbonPeriod.coin_frame_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coin_frame_arith

/-- info: 'SkewRibbonPeriod.coin_side_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coin_side_line

/-- info: 'SkewRibbonPeriod.oneCoincidentLine_of_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.oneCoincidentLine_of_indicator

/-- info: 'SkewRibbonPeriod.oneCoincidentFrame_of_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.oneCoincidentFrame_of_indicator
