-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/AxiomCheckC2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Response.Producers.Flags
import SkewRibbonPeriod.Response.Producers.CoreWindows
import SkewRibbonPeriod.Response.Producers.OfRef
import SkewRibbonPeriod.Response.Producers.CapBitsA
import SkewRibbonPeriod.Response.Producers.WindowCards
import SkewRibbonPeriod.Response.Producers.TemplateA
import SkewRibbonPeriod.Response.Producers2.SumHorizon
import SkewRibbonPeriod.Response.Producers2.OwnUnit
import SkewRibbonPeriod.Response.Producers.Assemble
import SkewRibbonPeriod.Response.Producers.Connectedness
import SkewRibbonPeriod.Response.Producers.Confinement
import SkewRibbonPeriod.Response.Producers.CoreInputs
import SkewRibbonPeriod.Response.Producers.TemplateD
import SkewRibbonPeriod.Response.Producers.MixBitsChart
import SkewRibbonPeriod.Response.Producers.CapBitsD
import SkewRibbonPeriod.Response.Producers.OrdBitsChart
import SkewRibbonPeriod.Response.Producers.LineBits

/-!
# Exact axiom footprint guards for the cap-template producers

Each guarded declaration depends on exactly the listed axioms.
-/

/-- info: 'SkewRibbonPeriod.Response.Ucap_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.Ucap_max

/-- info: 'SkewRibbonPeriod.Response.c_notMem_Cplus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.c_notMem_Cplus

/-- info: 'SkewRibbonPeriod.Response.Iplus_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.Iplus_range

/-- info: 'SkewRibbonPeriod.Response.Cplus_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.Cplus_range

/-- info: 'SkewRibbonPeriod.Response.hasT_word_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hasT_word_shift

/-- info: 'SkewRibbonPeriod.Response.ofRef_refRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ofRef_refRows

/-- info: 'SkewRibbonPeriod.Response.ofRef_refCols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ofRef_refCols

/-- info: 'SkewRibbonPeriod.Response.ofRef_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ofRef_active

/-- info: 'SkewRibbonPeriod.Response.OrdBits.upper_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.OrdBits.upper_col

/-- info: 'SkewRibbonPeriod.Response.OrdBits.upper_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.OrdBits.upper_row

/-- info: 'SkewRibbonPeriod.Response.OrdBits.lower_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.OrdBits.lower_col

/-- info: 'SkewRibbonPeriod.Response.OrdBits.lower_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.OrdBits.lower_row

/-- info: 'SkewRibbonPeriod.Response.OrdBits.template_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.OrdBits.template_row

/-- info: 'SkewRibbonPeriod.Response.OrdBits.template_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.OrdBits.template_col

/-- info: 'SkewRibbonPeriod.Response.card_window_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.card_window_diff

/-- info: 'SkewRibbonPeriod.Response.card_window_eq_of_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.card_window_eq_of_singleton

/-- info: 'SkewRibbonPeriod.Response.capTemplate_of_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.capTemplate_of_comparison

/-- info: 'SkewRibbonPeriod.Response.cap_extras' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.cap_extras

/-- info: 'SkewRibbonPeriod.Response.ordBits_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ordBits_of_chart

/-- info: 'SkewRibbonPeriod.Response.mixBits_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.mixBits_of_chart

/-- info: 'SkewRibbonPeriod.Response.OrdBits.confine_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.OrdBits.confine_row

/-- info: 'SkewRibbonPeriod.Response.OrdBits.confine_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.OrdBits.confine_col

/-- info: 'SkewRibbonPeriod.Response.MixBits.confine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.MixBits.confine

/-- info: 'SkewRibbonPeriod.Response.MixBits.template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.MixBits.template

/-- info: 'SkewRibbonPeriod.Response.MixBits.upper_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.MixBits.upper_col

/-- info: 'SkewRibbonPeriod.Response.MixBits.upper_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.MixBits.upper_row

/-- info: 'SkewRibbonPeriod.Response.MixBits.lower_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.MixBits.lower_col

/-- info: 'SkewRibbonPeriod.Response.MixBits.lower_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.MixBits.lower_row

/-- info: 'SkewRibbonPeriod.Response.upperHeight_eq_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.upperHeight_eq_height

/-- info: 'SkewRibbonPeriod.Response.lowerHeight_eq_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.lowerHeight_eq_height

/-- info: 'SkewRibbonPeriod.Response.wordA_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.wordA_row

/-- info: 'SkewRibbonPeriod.Response.wordA_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.wordA_col

/-- info: 'SkewRibbonPeriod.Response.mix_classBitLo_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.mix_classBitLo_bot

/-- info: 'SkewRibbonPeriod.Response.mix_classBitLo_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.mix_classBitLo_top

/-- info: 'SkewRibbonPeriod.Response.capTemplate_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.capTemplate_of_chart

/-- info: 'SkewRibbonPeriod.Response.capTemplate_of_chart_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.capTemplate_of_chart_anti

/-- info: 'SkewRibbonPeriod.Response.cap_decomp_of_hasP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.cap_decomp_of_hasP

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.sigma_row_status' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.sigma_row_status

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.sigma_col_status' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.sigma_col_status

/-- info: 'SkewRibbonPeriod.Response.sum_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.sum_horizon

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.capVector_unit_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.capVector_unit_asymptotic

/-- info: 'SkewRibbonPeriod.Response.ofRef_lowRefRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ofRef_lowRefRows

/-- info: 'SkewRibbonPeriod.Response.ofRef_lowRefCols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ofRef_lowRefCols

/-- info: 'SkewRibbonPeriod.Response.lowRowsOf_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.lowRowsOf_range

/-- info: 'SkewRibbonPeriod.Response.lowColsOf_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.lowColsOf_range

/-- info: 'SkewRibbonPeriod.Response.hasP_of_hasT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hasP_of_hasT

/-- info: 'SkewRibbonPeriod.Response.hasP_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hasP_antitranspose

/-- info: 'SkewRibbonPeriod.Response.hasP_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hasP_span

/-- info: 'SkewRibbonPeriod.Response.hasP_diff_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hasP_diff_shift

/-- info: 'SkewRibbonPeriod.Response.hasP_shift_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hasP_shift_int

/-- info: 'SkewRibbonPeriod.Response.refCard_of_hasP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.refCard_of_hasP

/-- info: 'SkewRibbonPeriod.Response.word_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.word_bits

/-- info: 'SkewRibbonPeriod.Response.core_windows_of_hasP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.core_windows_of_hasP

/-- info: 'SkewRibbonPeriod.Response.block_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.block_decomp

/-- info: 'SkewRibbonPeriod.Response.OrdBits.periodic_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.OrdBits.periodic_middle

/-- info: 'SkewRibbonPeriod.Response.MixBits.periodic_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.MixBits.periodic_middle

/-- info: 'SkewRibbonPeriod.Response.window_shift_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.window_shift_p
