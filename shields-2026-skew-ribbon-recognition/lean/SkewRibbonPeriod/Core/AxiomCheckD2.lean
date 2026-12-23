-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/AxiomCheckD2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Core.CoreFull
import SkewRibbonPeriod.Core.CoreDiagram
import SkewRibbonPeriod.Fold.DescentArithmetic
import SkewRibbonPeriod.Core.CoreSlotsA
import SkewRibbonPeriod.Core.CoreSlotsB
import SkewRibbonPeriod.Core.CoreMixedD
import SkewRibbonPeriod.Core.CoreMixedC
import SkewRibbonPeriod.Core.InnerIdentification
import SkewRibbonPeriod.Core.CoreOuterB
import SkewRibbonPeriod.Core.CoreCoinFull
import SkewRibbonPeriod.Core.CoreEmptyFull
import SkewRibbonPeriod.Core.CoreOuterC
import SkewRibbonPeriod.Core.CoreChartAny
import SkewRibbonPeriod.Core.CoreSchur
import SkewRibbonPeriod.Core.CoreChartB
import SkewRibbonPeriod.Core.GenericWordsD
import SkewRibbonPeriod.Core.CoreUniformWords

/-!
# Exact axiom footprint guards for the core and descent modules

Each guarded declaration depends on exactly the listed axioms.
-/

/-- info: 'SkewRibbonPeriod.core_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_full

/-- info: 'SkewRibbonPeriod.profile_class_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.profile_class_transport

/-- info: 'SkewRibbonPeriod.inflate_chart_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.inflate_chart_pack

/-- info: 'SkewRibbonPeriod.inflate_outer_function_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.inflate_outer_function_eq

/-- info: 'SkewRibbonPeriod.coreDiagram_isConnectedSkew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreDiagram_isConnectedSkew

/-- info: 'SkewRibbonPeriod.span_coreDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.span_coreDiagram

/-- info: 'SkewRibbonPeriod.card_coreDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_coreDiagram

/-- info: 'SkewRibbonPeriod.coreA_mul_coreB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreA_mul_coreB

/-- info: 'SkewRibbonPeriod.dvd_row_of_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.dvd_row_of_gap

/-- info: 'SkewRibbonPeriod.not_dvd_of_column' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.not_dvd_of_column

/-- info: 'SkewRibbonPeriod.reduce_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduce_period

/-- info: 'SkewRibbonPeriod.MarkedInnerFacts.core_slotWords_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.MarkedInnerFacts.core_slotWords_a

/-- info: 'SkewRibbonPeriod.MarkedInnerFacts.core_chart_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.MarkedInnerFacts.core_chart_a

/-- info: 'SkewRibbonPeriod.MarkedInnerFacts.core_slotWords_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.MarkedInnerFacts.core_slotWords_b

/-- info: 'SkewRibbonPeriod.MarkedInnerFacts.core_chart_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.MarkedInnerFacts.core_chart_b

/-- info: 'SkewRibbonPeriod.MarkedInnerFacts.core_mixFold_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.MarkedInnerFacts.core_mixFold_d

/-- info: 'SkewRibbonPeriod.MarkedInnerFacts.core_chart_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.MarkedInnerFacts.core_chart_d

/-- info: 'SkewRibbonPeriod.coreDiagram_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreDiagram_rotate

/-- info: 'SkewRibbonPeriod.core_chart_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_c

/-- info: 'SkewRibbonPeriod.wordA_compose_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wordA_compose_last

/-- info: 'SkewRibbonPeriod.wordB_compose_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wordB_compose_last

/-- info: 'SkewRibbonPeriod.inner_core_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.inner_core_eq

/-- info: 'SkewGluing.OrdinaryFold.SlotWords.exists_root_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewGluing.OrdinaryFold.SlotWords.exists_root_outer

/-- info: 'SkewRibbonPeriod.core_chart_a_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_a_full

/-- info: 'SkewRibbonPeriod.core_chart_b_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_b_full

/-- info: 'SkewRibbonPeriod.MarkedInnerFacts.core_slotWords_coin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.MarkedInnerFacts.core_slotWords_coin

/-- info: 'SkewRibbonPeriod.core_chart_coin_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_coin_full

/-- info: 'SkewRibbonPeriod.core_emptyWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_emptyWords

/-- info: 'SkewRibbonPeriod.core_chart_empty_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_empty_full

/-- info: 'SkewGluing.MixFoldFold.exists_chart_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewGluing.MixFoldFold.exists_chart_outer

/-- info: 'SkewRibbonPeriod.core_chart_d_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_d_full

/-- info: 'SkewRibbonPeriod.core_chart_c_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_c_full

/-- info: 'SkewRibbonPeriod.core_chart_a_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_a_any

/-- info: 'SkewRibbonPeriod.zeroFreeDiagram_coreDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeroFreeDiagram_coreDiagram

/-- info: 'SkewRibbonPeriod.coreDiagram_eq_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreDiagram_eq_residual

/-- info: 'SkewRibbonPeriod.cellSchur_coreDiagram_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellSchur_coreDiagram_eq

/-- info: 'SkewRibbonPeriod.coreDiagram_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreDiagram_antitranspose

/-- info: 'SkewRibbonPeriod.core_chart_of_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_of_b

/-- info: 'SkewRibbonPeriod.core_chart_of_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_of_ordinary

/-- info: 'SkewRibbonPeriod.coreChartPair_of_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreChartPair_of_ordinary

/-- info: 'SkewRibbonPeriod.wordA_gen_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wordA_gen_d

/-- info: 'SkewRibbonPeriod.wordB_gen_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wordB_gen_d

/-- info: 'SkewRibbonPeriod.gA_slot_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.gA_slot_d

/-- info: 'SkewRibbonPeriod.markKind_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.markKind_anti

/-- info: 'SkewRibbonPeriod.core_chart_distinct_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_distinct_b

/-- info: 'SkewRibbonPeriod.core_chart_collapse_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_collapse_b

/-- info: 'SkewRibbonPeriod.markKind_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.markKind_anti

/-- info: 'SkewRibbonPeriod.core_chart_distinct_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_distinct_b

/-- info: 'SkewRibbonPeriod.core_chart_collapse_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_collapse_b

/-- info: 'SkewRibbonPeriod.core_chart_dd_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_dd_full

/-- info: 'SkewRibbonPeriod.core_chart_d01_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_d01_full

/-- info: 'SkewRibbonPeriod.core_chart_d10_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_d10_full

/-- info: 'SkewRibbonPeriod.core_chart_d11_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_d11_full

/-- info: 'SkewRibbonPeriod.core_chart_d_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_d_any

/-- info: 'SkewRibbonPeriod.core_chart_c_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_c_any

/-- info: 'SkewRibbonPeriod.core_chart_mixed_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_mixed_any

/-- info: 'SkewRibbonPeriod.core_chart_of_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_of_mixed

/-- info: 'SkewRibbonPeriod.core_chart_of_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_chart_of_any

/-- info: 'SkewRibbonPeriod.coreChartPair_of_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreChartPair_of_charts

/-- info: 'SkewRibbonPeriod.coreUniform_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreUniform_distinct

/-- info: 'SkewRibbonPeriod.coreUniform_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreUniform_collapse

/-- info: 'SkewRibbonPeriod.markedCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.markedCore

/-- info: 'SkewRibbonPeriod.wordsCoreMark_gen_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wordsCoreMark_gen_a

/-- info: 'SkewRibbonPeriod.wordsCoreMark_gen_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wordsCoreMark_gen_d
