/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Reduction.RegroupAssemble
import SkewRibbonPeriod.Reduction.RegroupDiag
import SkewRibbonPeriod.Reduction.RegroupDiagCol
import SkewRibbonPeriod.Reduction.RegroupFull
import SkewRibbonPeriod.Reduction.RegroupIdentity
import SkewRibbonPeriod.Reduction.RegroupLegal
import SkewRibbonPeriod.Reduction.RegroupLegalAnti
import SkewRibbonPeriod.Reduction.RegroupLegalCol
import SkewRibbonPeriod.Reduction.RegroupLegalLine
import SkewRibbonPeriod.Reduction.RegroupLower
import SkewRibbonPeriod.Reduction.RegroupMixed
import SkewRibbonPeriod.Reduction.RegroupRow
import SkewRibbonPeriod.Reduction.RegroupSlotGeom

/-!
# Axiom guards for the regrouping modules

Pins the axiom footprint of every theorem of the `SkewRibbonPeriod.Reduction.Regroup*` modules not
already pinned in `AxiomCheckB`, the proof of `lem:regroup` (`regroupStatement`) among them.

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.cell_eq_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cell_eq_sub

/-- info: 'SkewRibbonPeriod.chainHi'_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chainHi'_small

/-- info: 'SkewRibbonPeriod.chainHi'_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chainHi'_top

/-- info: 'SkewRibbonPeriod.chainHi_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chainHi_small

/-- info: 'SkewRibbonPeriod.chainHi_top' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chainHi_top

/-- info: 'SkewRibbonPeriod.chainIdx_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chainIdx_cases

/-- info: 'SkewRibbonPeriod.chainIdx_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chainIdx_pred

/-- info: 'SkewRibbonPeriod.chainIdx_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chainIdx_small

/-- info: 'SkewRibbonPeriod.chainIdx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chainIdx_spec

/-- info: 'SkewRibbonPeriod.chainIdx_top' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chainIdx_top

/-- info: 'SkewRibbonPeriod.chainLo'_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chainLo'_small

/-- info: 'SkewRibbonPeriod.chainLo'_top' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chainLo'_top

/-- info: 'SkewRibbonPeriod.chainLo_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chainLo_small

/-- info: 'SkewRibbonPeriod.chainLo_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chainLo_top

/-- info: 'SkewRibbonPeriod.chain_diagSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chain_diagSet

/-- info: 'SkewRibbonPeriod.chain_diagSet'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chain_diagSet'

/-- info: 'SkewRibbonPeriod.chain_lowerCopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chain_lowerCopy

/-- info: 'SkewRibbonPeriod.chain_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chain_mem_iff

/-- info: 'SkewRibbonPeriod.chain_mem_iff'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chain_mem_iff'

/-- info: 'SkewRibbonPeriod.chain_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chain_range

/-- info: 'SkewRibbonPeriod.chain_slotGeom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chain_slotGeom

/-- info: 'SkewRibbonPeriod.chain_slotGeom'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chain_slotGeom'

/-- info: 'SkewRibbonPeriod.chain_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chain_step

/-- info: 'SkewRibbonPeriod.chain_step'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chain_step'

/-- info: 'SkewRibbonPeriod.content_lat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.content_lat

/-- info: 'SkewRibbonPeriod.content_vH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.content_vH

/-- info: 'SkewRibbonPeriod.diagHi_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.diagHi_normalize

/-- info: 'SkewRibbonPeriod.diagLo_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.diagLo_normalize

/-- info: 'SkewRibbonPeriod.ediv_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ediv_pred

/-- info: 'SkewRibbonPeriod.emptyMarkH_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.emptyMarkH_rotate

/-- info: 'SkewRibbonPeriod.lat_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lat_anti

/-- info: 'SkewRibbonPeriod.lat_col' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lat_col

/-- info: 'SkewRibbonPeriod.line_data_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.line_data_col

/-- info: 'SkewRibbonPeriod.line_data_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.line_data_row

/-- info: 'SkewRibbonPeriod.lowerCopy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lowerCopy_iff

/-- info: 'SkewRibbonPeriod.mem_compose_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_compose_col

/-- info: 'SkewRibbonPeriod.mi_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mi_ext

/-- info: 'SkewRibbonPeriod.profile_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.profile_ends

/-- info: 'SkewRibbonPeriod.regroupInst_of_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroupInst_of_legal

/-- info: 'SkewRibbonPeriod.regroupMarkMixed_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroupMarkMixed_rotate

/-- info: 'SkewRibbonPeriod.regroupMark_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroupMark_anti

/-- info: 'SkewRibbonPeriod.regroupMark_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroupMark_empty

/-- info: 'SkewRibbonPeriod.regroupMixed_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroupMixed_compose

/-- info: 'SkewRibbonPeriod.regroupMixed_compose_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroupMixed_compose_d

/-- info: 'SkewRibbonPeriod.regroupMixed_disp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroupMixed_disp

/-- info: 'SkewRibbonPeriod.regroupMixed_isLegal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroupMixed_isLegal

/-- info: 'SkewRibbonPeriod.regroupMixed_isLegal_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroupMixed_isLegal_d

/-- info: 'SkewRibbonPeriod.regroupMixed_mixFoldDiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroupMixed_mixFoldDiag

/-- info: 'SkewRibbonPeriod.regroupOrd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroupOrd

/-- info: 'SkewRibbonPeriod.regroupStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroupStatement

/-- info: 'SkewRibbonPeriod.regroup_isLegal_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroup_isLegal_col

/-- info: 'SkewRibbonPeriod.regroup_isLegal_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroup_isLegal_line

/-- info: 'SkewRibbonPeriod.regroup_isLegal_of_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroup_isLegal_of_anti

/-- info: 'SkewRibbonPeriod.regroup_isLegal_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroup_isLegal_ord

/-- info: 'SkewRibbonPeriod.regroup_isLegal_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.regroup_isLegal_row

/-- info: 'SkewRibbonPeriod.slotGeom_of_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slotGeom_of_legal

/-- info: 'SkewRibbonPeriod.slot_capB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_capB

/-- info: 'SkewRibbonPeriod.slot_dHi_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_dHi_eq

/-- info: 'SkewRibbonPeriod.slot_dLo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_dLo_eq

/-- info: 'SkewRibbonPeriod.slot_ehi_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_ehi_ge

/-- info: 'SkewRibbonPeriod.slot_ehi_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_ehi_lt

/-- info: 'SkewRibbonPeriod.slot_elo_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_elo_ge

/-- info: 'SkewRibbonPeriod.slot_elo_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_elo_lt

/-- info: 'SkewRibbonPeriod.slot_hcapW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_hcapW

/-- info: 'SkewRibbonPeriod.slot_lowerH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_lowerH

/-- info: 'SkewRibbonPeriod.slot_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_phases

/-- info: 'SkewRibbonPeriod.slot_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_pos

/-- info: 'SkewRibbonPeriod.slot_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_shape

/-- info: 'SkewRibbonPeriod.slot_sing_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_sing_q

/-- info: 'SkewRibbonPeriod.slot_sing_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_sing_w

/-- info: 'SkewRibbonPeriod.slot_upperH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_upperH

/-- info: 'SkewRibbonPeriod.slot_w_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_w_lt

/-- info: 'SkewRibbonPeriod.slot_w_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_w_pos
