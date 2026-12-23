/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Reduction.CounterpartShiftTwo

/-!
# Axiom guard: the seam form and the two-coincident counterpart

Pins the axiom footprint of `topSeamForm` (`TopSeamForm`), of the two-coincident halves of
`CounterpartHeights`, `CounterpartBandSingle` and `CounterpartShift`, of `classSeamEquality_two`,
and of the modules they are assembled from: `SeamDet`, `SeamEntries`, `SeamJT`, `SeamBeta`,
`SeamLabels`, `SeamFibers`, `SeamBlock`, `SeamSource`, `SeamTop`, `SeamAssemble`, `TopSeamProof`,
`CounterpartHeights`, `CounterpartBand` and `CounterpartShiftTwo`.
-/

/-- info: 'SkewRibbonPeriod.topSeamForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.topSeamForm

/-- info: 'SkewRibbonPeriod.classSeamPorts_of_counterpart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.classSeamPorts_of_counterpart

/-- info: 'SkewRibbonPeriod.indicatorSeamEquality_of_counterpart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.indicatorSeamEquality_of_counterpart

/-- info: 'SkewRibbonPeriod.top_seam_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.top_seam_split

/-- info: 'SkewRibbonPeriod.det_seamBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_seamBlock

/-- info: 'SkewRibbonPeriod.det_seamBlockP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_seamBlockP

/-- info: 'SkewRibbonPeriod.seamCol_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seamCol_spec

/-- info: 'SkewRibbonPeriod.block_cellSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.block_cellSchur

/-- info: 'SkewRibbonPeriod.block_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.block_ne_zero

/-- info: 'SkewRibbonPeriod.jtMat_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.jtMat_det_ne_zero

/-- info: 'SkewRibbonPeriod.jtMat_port' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.jtMat_port

/-- info: 'SkewRibbonPeriod.fine_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fine_card_eq

/-- info: 'SkewRibbonPeriod.seam_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seam_pairing

/-- info: 'SkewRibbonPeriod.fine_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fine_window

/-- info: 'SkewRibbonPeriod.topE_zero_of_lab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.topE_zero_of_lab

/-- info: 'SkewRibbonPeriod.source_seamHeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.source_seamHeights

/-- info: 'SkewRibbonPeriod.source_ports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.source_ports

/-- info: 'SkewRibbonPeriod.source_top_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.source_top_eval

/-- info: 'SkewRibbonPeriod.topDegreeL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.topDegreeL_eq

/-- info: 'SkewRibbonPeriod.win_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.win_dom

/-- info: 'SkewRibbonPeriod.map_inv_of_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.map_inv_of_field

/-- info: 'SkewRibbonPeriod.evalHn_complete_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.evalHn_complete_low

/-- info: 'SkewRibbonPeriod.topE_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.topE_split

/-- info: 'SkewRibbonPeriod.coincident_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincident_ordinary

/-- info: 'SkewRibbonPeriod.coin_core_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coin_core_chart

/-- info: 'SkewRibbonPeriod.coreChain_of_coin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreChain_of_coin

/-- info: 'SkewRibbonPeriod.counterpart_heights_coin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpart_heights_coin

/-- info: 'SkewRibbonPeriod.band_single_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.band_single_of_heights

/-- info: 'SkewRibbonPeriod.coin_block_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coin_block_two

/-- info: 'SkewRibbonPeriod.counterpart_parts_coin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpart_parts_coin

/-- info: 'SkewRibbonPeriod.counterpart_parts_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpart_parts_two

/-- info: 'SkewRibbonPeriod.counterpartHeights_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpartHeights_of

/-- info: 'SkewRibbonPeriod.counterpartBandSingle_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpartBandSingle_of

/-- info: 'SkewRibbonPeriod.indicatorSeamEquality_of_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.indicatorSeamEquality_of_one

/-- info: 'SkewRibbonPeriod.ShiftOn.of_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ShiftOn.of_transport

/-- info: 'SkewRibbonPeriod.counterpart_shift_coin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpart_shift_coin

/-- info: 'SkewRibbonPeriod.counterpart_shift_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpart_shift_two

/-- info: 'SkewRibbonPeriod.counterpartShift_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.counterpartShift_of

/-- info: 'SkewRibbonPeriod.indicatorSeamEquality_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.indicatorSeamEquality_of_parts

/-- info: 'SkewRibbonPeriod.classSeamEquality_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.classSeamEquality_two
