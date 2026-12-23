/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.EmptyCycles
import SkewRibbonRecognition.Completion.Statements
import SkewRibbonRecognition.Completion.CaseTree
import SkewRibbonRecognition.Completion.Landing
import SkewRibbonRecognition.Completion.LandingAssembly
import SkewRibbonRecognition.Completion.Branches
import SkewRibbonRecognition.Completion.WholeRotation
import SkewRibbonRecognition.Completion.NativeCycles
import SkewRibbonRecognition.Completion.Assembly
import SkewRibbonRecognition.Completion.WholeAntitranspose
import SkewRibbonRecognition.Completion.AssemblyWide
import SkewRibbonRecognition.Completion.SelfInner
import SkewRibbonRecognition.Completion.AssemblyAct
import SkewRibbonRecognition.Completion.ZeroReaders
import SkewRibbonRecognition.Completion.LineFinerGcd
import SkewRibbonRecognition.Completion.AssemblyGcd
import SkewRibbonRecognition.Completion.LineDeck
import SkewRibbonRecognition.Completion.EmptyReaders
import SkewRibbonRecognition.Completion.MixedReaders
import SkewRibbonRecognition.Completion.AssemblyPairs
import SkewRibbonRecognition.Completion.AssemblyFirstResponse
import SkewRibbonRecognition.Completion.SelfInnerSplit
import SkewRibbonRecognition.Completion.LineTail
import SkewRibbonRecognition.Completion.AssemblySplit
import SkewRibbonRecognition.Completion.LineDodgson
import SkewRibbonRecognition.Completion.LineDecks
import SkewRibbonRecognition.Completion.AssemblyLine
import SkewRibbonRecognition.Completion.AssemblyEndpoint
import SkewRibbonRecognition.Completion.AssemblyTerminal
import SkewRibbonRecognition.Completion.AssemblyCompanion

/-!
# Axiom guard for the completion and boundary-appendix modules

Pins the axiom footprint of each headline declaration of `SkewRibbonRecognition.Completion`.
-/

/--
info: 'SkewRibbonRecognition.EmptyCycles.EmptyCyclesData.exists_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.EmptyCycles.EmptyCyclesData.exists_chart

/--
info: 'SkewRibbonRecognition.EmptyCycles.EmptyCyclesData.rotate_eq_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.EmptyCycles.EmptyCyclesData.rotate_eq_translate

/-- info: 'SkewRibbonRecognition.EmptyCycles.empty_cycles_coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.EmptyCycles.empty_cycles_coprime

/-- info: 'SkewRibbonRecognition.recognition_of_equalPeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_equalPeriod

/-- info: 'SkewRibbonRecognition.equalPeriod_of_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.equalPeriod_of_large

/-- info: 'SkewRibbonRecognition.equalPeriod_of_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.equalPeriod_of_branches

/-- info: 'SkewRibbonRecognition.recognition_of_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_branches

/-- info: 'SkewRibbonRecognition.nonliteral_of_landing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.nonliteral_of_landing

/-- info: 'SkewRibbonRecognition.recognition_of_landing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_landing

/-- info: 'SkewRibbonRecognition.landingReduction_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.landingReduction_of
/-- info: 'SkewRibbonRecognition.recognition_of_landing_probed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_landing_probed

/-- info: 'SkewRibbonRecognition.lowerLanding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.lowerLanding

/-- info: 'SkewRibbonRecognition.recognition_of_landing_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_landing_lowered

/-- info: 'SkewRibbonRecognition.ribbonInheritance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ribbonInheritance

/-- info: 'SkewRibbonRecognition.literalBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.literalBranch

/-- info: 'SkewRibbonRecognition.recognition_of_landing_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_landing_literal

/-- info: 'SkewRibbonRecognition.recognition_of_landing_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_landing_ribbon

/-- info: 'SkewRibbonRecognition.not_improvingChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.not_improvingChart

/-- info: 'SkewRibbonRecognition.shiftNat_pos_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.shiftNat_pos_lt

/-- info: 'SkewRibbonRecognition.nonempty_of_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.nonempty_of_mixed

/-- info: 'SkewRibbonRecognition.ordinaryEmptyBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinaryEmptyBranch

/-- info: 'SkewRibbonRecognition.mixedBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixedBranch

/-- info: 'SkewRibbonRecognition.landingReduction_of_preprocessing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.landingReduction_of_preprocessing

/-- info: 'SkewRibbonRecognition.recognition_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_inputs

/-- info: 'SkewRibbonRecognition.mixedCaseC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixedCaseC

/-- info: 'SkewRibbonRecognition.mainFiber_of_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mainFiber_of_rotate

/-- info: 'SkewRibbonRecognition.branchCtx_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.branchCtx_rotate

/-- info: 'SkewRibbonRecognition.recognition_of_inputs_rotated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_inputs_rotated

/-- info: 'SkewRibbonRecognition.isSourceMinimal_atChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.isSourceMinimal_atChart

/-- info: 'SkewRibbonRecognition.atChart_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.atChart_compose

/-- info: 'SkewRibbonRecognition.mainFiber_of_atChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mainFiber_of_atChart

/-- info: 'SkewRibbonRecognition.originalCharts_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.originalCharts_at

/-- info: 'SkewRibbonRecognition.branchCtx_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.branchCtx_at

/-- info: 'SkewRibbonRecognition.ordinaryCaseB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinaryCaseB

/-- info: 'SkewRibbonRecognition.recognition_of_inputs_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_inputs_at

/-- info: 'SkewRibbonRecognition.fullOrEmptyOff_of_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.fullOrEmptyOff_of_closure

/-- info: 'SkewRibbonRecognition.nativeCycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.nativeCycles

/-- info: 'SkewRibbonRecognition.primitiveReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.primitiveReflection

/-- info: 'SkewRibbonRecognition.ordinaryEmptyBranch_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinaryEmptyBranch_native

/-- info: 'SkewRibbonRecognition.recognition_of_inputs_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_inputs_native

/-- info: 'SkewRibbonRecognition.recognition_of_inputs_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_inputs_best

/-- info: 'SkewRibbonRecognition.recognition_of_inputs_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_inputs_wide

/-- info: 'SkewRibbonRecognition.recognition_of_inputs_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_inputs_line

/-- info: 'SkewRibbonRecognition.selfInner_of_coarse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.selfInner_of_coarse

/-- info: 'SkewRibbonRecognition.recognition_of_inputs_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_inputs_self

/-- info: 'SkewRibbonRecognition.recognition_of_inputs_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_inputs_act

/-- info: 'SkewRibbonRecognition.ordinaryZeroResponse_of_readers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinaryZeroResponse_of_readers

/-- info: 'SkewRibbonRecognition.recognition_of_inputs_readers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_inputs_readers

/--
info: 'SkewRibbonRecognition.lineFinerGcd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.lineFinerGcd

/--
info: 'SkewRibbonRecognition.recognition_of_inputs_gcd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_inputs_gcd

/--
info: 'SkewRibbonRecognition.recognition_of_readers_gcd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_readers_gcd

/--
info: 'SkewRibbonRecognition.lineFinerDeck_of_coarse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.lineFinerDeck_of_coarse

/--
info: 'SkewRibbonRecognition.recognition_of_readers_coarse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_readers_coarse

/--
info: 'SkewRibbonRecognition.emptyZeroResponse_of_readers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.emptyZeroResponse_of_readers

/--
info: 'SkewRibbonRecognition.recognition_of_readers_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_readers_empty

/--
info: 'SkewRibbonRecognition.mixedZeroResponse_of_readers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixedZeroResponse_of_readers

/--
info: 'SkewRibbonRecognition.recognition_of_readers_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_readers_mixed

/--
info: 'SkewRibbonRecognition.ordinaryActiveExit_of_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinaryActiveExit_of_pairs

/--
info: 'SkewRibbonRecognition.mixedActiveExit_of_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixedActiveExit_of_pairs

/--
info: 'SkewRibbonRecognition.mates_of_ctx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.mates_of_ctx

/--
info: 'SkewRibbonRecognition.recognition_of_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_pairs

/--
info: 'SkewRibbonRecognition.recognition_of_firstResponse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_firstResponse

/--
info: 'SkewRibbonRecognition.not_selfInnerNoReader' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.not_selfInnerNoReader

/--
info: 'SkewRibbonRecognition.selfInnerCoarse_of_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.selfInnerCoarse_of_split

/--
info: 'SkewRibbonRecognition.LineTail.profile_eq_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.LineTail.profile_eq_of_tail

/--
info: 'SkewRibbonRecognition.lineFinerCoarse_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.lineFinerCoarse_of_tail

/--
info: 'SkewRibbonRecognition.recognition_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_tail

/--
info: 'SkewRibbonRecognition.recognition_of_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_split

/--
info: 'SkewRibbonRecognition.LineTail.tail_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.LineTail.tail_product

/--
info: 'SkewRibbonRecognition.lineFinerTail_of_decks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.lineFinerTail_of_decks

/--
info: 'SkewRibbonRecognition.LineTail.decks_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.LineTail.decks_eq

/--
info: 'SkewRibbonRecognition.lineGroupedDecks_of_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.lineGroupedDecks_of_negative

/--
info: 'SkewRibbonRecognition.lineFinerCoarse_of_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.lineFinerCoarse_of_negative

/--
info: 'SkewRibbonRecognition.recognition_of_lineNegative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_lineNegative

/--
info: 'SkewRibbonRecognition.EndpointPoly.em_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.EndpointPoly.em_irreducible

/--
info: 'SkewRibbonRecognition.endpointProductRecovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpointProductRecovery

/--
info: 'SkewRibbonRecognition.selfInnerCoarse_of_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.selfInnerCoarse_of_three

/--
info: 'SkewRibbonRecognition.recognition_of_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_endpoint

/--
info: 'SkewRibbonRecognition.terminalSigned_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.terminalSigned_of_inputs

/--
info: 'SkewRibbonRecognition.recognition_of_terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_terminal

/--
info: 'SkewRibbonRecognition.recognition_of_endpointTerminal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_endpointTerminal

/--
info: 'SkewRibbonRecognition.LineTail.groups_eq_of_globalScalar_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.LineTail.groups_eq_of_globalScalar_lift

/--
info: 'SkewRibbonRecognition.LineTail.pairDeck_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.LineTail.pairDeck_eq

/--
info: 'SkewRibbonRecognition.LineTail.substAway_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.LineTail.substAway_injective

/--
info: 'SkewRibbonRecognition.lineFinerCoarse_of_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.lineFinerCoarse_of_row

/--
info: 'SkewRibbonRecognition.lineFinerSetting_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.lineFinerSetting_at

/--
info: 'SkewRibbonRecognition.lineFinerCoarseRow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.lineFinerCoarseRow

/--
info: 'SkewRibbonRecognition.lineFinerCoarse_of_companion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.lineFinerCoarse_of_companion

/--
info: 'SkewRibbonRecognition.lineFinerDeck_of_companion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.lineFinerDeck_of_companion

/--
info: 'SkewRibbonRecognition.recognition_of_companion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_companion
