/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Coincident.Entry.CapWindows
import SkewRibbonPeriod.Coincident.Entry.BandPorts
import SkewRibbonPeriod.Coincident.Entry.BandMinors
import SkewRibbonPeriod.Coincident.Entry.CapResidue
import SkewRibbonPeriod.Coincident.Entry.BandChart
import SkewRibbonPeriod.Coincident.Entry.MarkedChart

/-!
# Axiom guards: the cap frame of the coincident source

Pins the axiom footprint of `Entry.CapFrame`, `Entry.CapWindows`, `Entry.BandPorts`,
`Entry.BandMinors` and `Entry.CapResidue` (`lem:coincident-reader`: "Put `B_0 = B_L = B_*`"; the
cap windows carry the lists of an internal band, bordered by `τ`; the port labels of a band; the
port cofactor and the cap minors are nonzero and are the cap coefficients), `Entry.BandLists` and
`Entry.BandChart` (the band lists of the reader source, caps included), and `Entry.MarkedChart`
(the clock trace of the marked block is the clock trace of `chartMatV` on those lists).
-/

/-- info: 'SkewRibbonPeriod.CapFrame.row_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.CapFrame.row_diag

/-- info: 'SkewRibbonPeriod.CapFrame.offsets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.CapFrame.offsets

/-- info: 'SkewRibbonPeriod.CapFrame.lo_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.CapFrame.lo_mid

/-- info: 'SkewRibbonPeriod.CapFrame.hi_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.CapFrame.hi_mid

/-- info: 'SkewRibbonPeriod.CapFrame.lo_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.CapFrame.lo_top

/-- info: 'SkewRibbonPeriod.CapFrame.hi_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.CapFrame.hi_top

/-- info: 'SkewRibbonPeriod.CapFrame.words_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.CapFrame.words_at

/-- info: 'SkewRibbonPeriod.CapFrame.cap_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.CapFrame.cap_frame

/-- info: 'SkewRibbonPeriod.CapFrame.words_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.CapFrame.words_translate

/-- info: 'SkewRibbonPeriod.CapFrame.mem_xi_iff_Xw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.CapFrame.mem_xi_iff_Xw

/-- info: 'SkewRibbonPeriod.CapFrame.mem_zeta_iff_Yw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.CapFrame.mem_zeta_iff_Yw

/-- info: 'SkewRibbonPeriod.reader_cap_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.reader_cap_lists

/-- info: 'SkewRibbonPeriod.BandPorts.card_le_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandPorts.card_le_entry

/-- info: 'SkewRibbonPeriod.BandPorts.card_lt_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandPorts.card_lt_entry

/-- info: 'SkewRibbonPeriod.BandPorts.height_empty_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandPorts.height_empty_row

/-- info: 'SkewRibbonPeriod.BandPorts.window_rows_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandPorts.window_rows_pos

/-- info: 'SkewRibbonPeriod.BandPorts.window_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandPorts.window_top

/-- info: 'SkewRibbonPeriod.BandPorts.window_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandPorts.window_bottom

/-- info: 'SkewRibbonPeriod.BandMinors.det_ne_zero_of_dominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandMinors.det_ne_zero_of_dominates

/-- info: 'SkewRibbonPeriod.BandMinors.port_minor_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandMinors.port_minor_ne_zero

/-- info: 'SkewRibbonPeriod.BandMinors.cap_row_minor_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandMinors.cap_row_minor_ne_zero

/-- info: 'SkewRibbonPeriod.BandMinors.cap_col_minor_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandMinors.cap_col_minor_ne_zero

/-- info: 'SkewRibbonPeriod.PoleOrder.eps_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.eps_inv

/-- info: 'SkewRibbonPeriod.PoleOrder.eps_row_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.eps_row_inv

/-- info: 'SkewRibbonPeriod.PoleOrder.eps_col_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.eps_col_inv

/-- info: 'SkewRibbonPeriod.PoleOrder.eps_port_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.eps_port_inv

/-- info: 'SkewRibbonPeriod.PoleOrder.resAt_det_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.resAt_det_const

/-- info: 'SkewRibbonPeriod.ReaderData.toFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.ReaderData.toFrame

/-- info: 'SkewRibbonPeriod.BandLists.reader_band_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandLists.reader_band_prod

/-- info: 'SkewRibbonPeriod.BandLists.beta_height_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandLists.beta_height_eq

/-- info: 'SkewRibbonPeriod.BandLists.reader_band_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandLists.reader_band_window

/-- info: 'SkewRibbonPeriod.BandLists.card_eq_of_det_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandLists.card_eq_of_det_eq

/-- info: 'SkewRibbonPeriod.BandLists.window_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandLists.window_overlap

/-- info: 'SkewRibbonPeriod.BandLists.reader_band_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandLists.reader_band_lists

/-- info: 'SkewRibbonPeriod.CapFrame.mem_xi_iff_Xw_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.CapFrame.mem_xi_iff_Xw_of

/-- info: 'SkewRibbonPeriod.CapFrame.mem_zeta_iff_Yw_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.CapFrame.mem_zeta_iff_Yw_of

/-- info: 'SkewRibbonPeriod.CapFrame.image_xi_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.CapFrame.image_xi_eq

/-- info: 'SkewRibbonPeriod.CapFrame.image_zeta_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.CapFrame.image_zeta_eq

/-- info: 'SkewRibbonPeriod.BandLists.mem_window_xi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandLists.mem_window_xi

/-- info: 'SkewRibbonPeriod.BandLists.mem_window_zeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandLists.mem_window_zeta

/-- info: 'SkewRibbonPeriod.BandLists.reader_marked_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandLists.reader_marked_lists

/-- info: 'SkewRibbonPeriod.MarkedChart.rowBetaV_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.MarkedChart.rowBetaV_injective

/-- info: 'SkewRibbonPeriod.MarkedChart.colBetaV_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.MarkedChart.colBetaV_injective

/-- info: 'SkewRibbonPeriod.MarkedChart.split_band' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.MarkedChart.split_band

/-- info: 'SkewRibbonPeriod.MarkedChart.marked_rows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.MarkedChart.marked_rows_iff

/-- info: 'SkewRibbonPeriod.MarkedChart.marked_cols_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.MarkedChart.marked_cols_iff

/-- info: 'SkewRibbonPeriod.MarkedChart.rowBetaV_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.MarkedChart.rowBetaV_le

/-- info: 'SkewRibbonPeriod.MarkedChart.colBetaV_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.MarkedChart.colBetaV_le

/-- info: 'SkewRibbonPeriod.MarkedChart.exists_equiv_of_range' depends on axioms: [Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.MarkedChart.exists_equiv_of_range

/-- info: 'SkewRibbonPeriod.ClockEquation.chart_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.ClockEquation.chart_trace

/-- info: 'SkewRibbonPeriod.BandLists.capBand_internal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandLists.capBand_internal

/-- info: 'SkewRibbonPeriod.BandLists.capBand_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.BandLists.capBand_idem
