import SkewRibbonRecognition.Children.AlignedFinish
import SkewRibbonRecognition.Children.AlignedWhole
import SkewRibbonRecognition.Children.ZeroMatrixFinish
import SkewRibbonRecognition.Boundary.PrimitiveCycle
import SkewRibbonRecognition.Boundary.SignedCap
import SkewRibbonRecognition.Boundary.OrdinaryReflection
import SkewRibbonRecognition.Boundary.CycleFold
import SkewRibbonRecognition.Boundary.PortAlign
import SkewRibbonRecognition.Children.ChartBridge
import SkewRibbonRecognition.Children.ZeroMatrixFold
import SkewRibbonRecognition.Boundary.PrimitiveCycleChart
import SkewRibbonRecognition.Boundary.LiteralMixed
import SkewRibbonRecognition.Boundary.ZeroPort
import SkewRibbonRecognition.Boundary.SelfRotation
import SkewRibbonRecognition.Boundary.ZeroPortCrossed
import SkewRibbonRecognition.Boundary.ZeroPortMixed
import SkewRibbonRecognition.Boundary.TwoWindow
import SkewRibbonRecognition.Boundary.TwoWindowMixed
import SkewRibbonRecognition.Boundary.ZeroSecondResponse
import SkewRibbonRecognition.Boundary.HighHead
import SkewRibbonRecognition.Boundary.MixedEmpty
import SkewRibbonRecognition.Children.ZeroMatrixResponses
import SkewRibbonRecognition.Boundary.MixedEmptyReader
import SkewRibbonRecognition.Boundary.PluckerReader
import SkewRibbonRecognition.Children.SignedCuts
import SkewRibbonRecognition.Children.CutChildren
import SkewRibbonRecognition.Boundary.CrossedCover
import SkewRibbonRecognition.Boundary.CarriedSigned
import SkewRibbonRecognition.Boundary.CarriedFold
import SkewRibbonRecognition.Boundary.TerminalSigned
import SkewRibbonRecognition.Children.StationaryVanishing
import SkewRibbonRecognition.Boundary.ToeplitzReduction
import SkewRibbonRecognition.Boundary.LiteralTerminal
import SkewRibbonRecognition.Boundary.LongWindow
import SkewRibbonRecognition.Boundary.InnerFold
import SkewRibbonRecognition.Children.TerminalChildren
import SkewRibbonRecognition.Boundary.TerminalCore
import SkewRibbonRecognition.Boundary.CrossedMixed
import SkewRibbonRecognition.Boundary.AmplifiedCore
import SkewRibbonRecognition.Boundary.TwoCopyComparison
import SkewRibbonRecognition.Children.AmplifiedExit
import SkewRibbonRecognition.Children.TerminalSignedExit


/-- info: 'SkewRibbonRecognition.aligned_finish_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.aligned_finish_lift

/-- info: 'SkewRibbonRecognition.aligned_finish_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.aligned_finish_chart

/-- info: 'SkewRibbonRecognition.aligned_finish_not_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.aligned_finish_not_minimal

/-- info: 'SkewRibbonRecognition.SignedCapData.signed_cap_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.SignedCapData.signed_cap_high

/-- info: 'SkewRibbonRecognition.SignedCapData.signed_cap_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.SignedCapData.signed_cap_low

/-- info: 'SkewRibbonRecognition.SignedCapData.signed_cap_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.SignedCapData.signed_cap_aligned

/-- info: 'SkewRibbonRecognition.sum_shift_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.sum_shift_eq

/-- info: 'SkewRibbonRecognition.ordinary_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_reflection

/-- info: 'SkewRibbonRecognition.periodic_gcd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.periodic_gcd

/-- info: 'SkewRibbonRecognition.periodic_of_antitone_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.periodic_of_antitone_cycle

/-- info: 'SkewRibbonRecognition.two_window_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.two_window_invariant

/-- info: 'SkewRibbonRecognition.ports_align' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ports_align

/-- info: 'SkewRibbonRecognition.same_mark_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.same_mark_injective

/-- info: 'SkewRibbonRecognition.aligned_finish_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.aligned_finish_whole

/-- info: 'SkewRibbonRecognition.aligned_finish_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.aligned_finish_fiber


/-- info: 'SkewRibbonRecognition.zero_matrix_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.zero_matrix_finish

/-- info: 'SkewRibbonRecognition.chain_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.chain_form

/-- info: 'SkewRibbonRecognition.reflection_of_cycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.reflection_of_cycles

/-- info: 'SkewRibbonRecognition.closed_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.closed_periodic

/-- info: 'SkewRibbonRecognition.ordinary_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_bridge

/-- info: 'SkewRibbonRecognition.empty_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.empty_bridge

/-- info: 'SkewRibbonRecognition.mixed_bridge_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_bridge_d

/-- info: 'SkewRibbonRecognition.chart_bridge_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.chart_bridge_ordinary

/-- info: 'SkewRibbonRecognition.SignedCapData.ofPhaseCaps' does not depend on any axioms -/
#guard_msgs in
#print axioms SkewRibbonRecognition.SignedCapData.ofPhaseCaps

/-- info: 'SkewRibbonRecognition.native_sets_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.native_sets_facts

/-- info: 'SkewRibbonRecognition.primitive_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.primitive_cycle

/-- info: 'SkewRibbonRecognition.shift_class_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.shift_class_eq

/-- info: 'SkewRibbonRecognition.shift_class_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.shift_class_antitone

/-- info: 'SkewRibbonRecognition.literal_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.literal_mixed

/-- info: 'SkewRibbonRecognition.literal_mixed_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.literal_mixed_aligned

/-- info: 'SkewRibbonRecognition.zero_matrix_finish_of_closures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.zero_matrix_finish_of_closures

/-- info: 'SkewRibbonRecognition.zero_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.zero_balance

/-- info: 'SkewRibbonRecognition.row_ports_align' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.row_ports_align

/-- info: 'SkewRibbonRecognition.zero_port_carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.zero_port_carried

/-- info: 'SkewRibbonRecognition.rotate_equivTranslate_of_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rotate_equivTranslate_of_reflection

/-- info: 'SkewRibbonRecognition.primitive_cycle_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.primitive_cycle_rotation

/-- info: 'SkewRibbonRecognition.rotate_equivTranslate_of_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rotate_equivTranslate_of_anti

/-- info: 'SkewRibbonRecognition.zero_port_crossed_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.zero_port_crossed_a

/-- info: 'SkewRibbonRecognition.zero_port_crossed_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.zero_port_crossed_b

/-- info: 'SkewRibbonRecognition.zero_port_crossed_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.zero_port_crossed_empty

/-- info: 'SkewRibbonRecognition.zero_port_crossed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.zero_port_crossed

/-- info: 'SkewRibbonRecognition.mixed_cross_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_cross_core

/-- info: 'SkewRibbonRecognition.zero_port_crossed_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.zero_port_crossed_mixed

/-- info: 'SkewRibbonRecognition.carried_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.carried_of_window

/-- info: 'SkewRibbonRecognition.chart_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.chart_sizes

/-- info: 'SkewRibbonRecognition.two_window_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.two_window_ordinary

/-- info: 'SkewRibbonRecognition.two_window_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.two_window_decode

/-- info: 'SkewRibbonRecognition.carried_c_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.carried_c_excluded

/-- info: 'SkewRibbonRecognition.fold_residues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.fold_residues

/-- info: 'SkewRibbonRecognition.two_window_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.two_window_mixed

/-- info: 'SkewRibbonRecognition.restrict_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.restrict_root

/-- info: 'SkewRibbonRecognition.zero_second_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.zero_second_literal

/-- info: 'SkewRibbonRecognition.zero_second_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.zero_second_charts

/-- info: 'SkewRibbonRecognition.zero_second_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.zero_second_response

/-- info: 'SkewRibbonRecognition.high_head_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.high_head_literal

/-- info: 'SkewRibbonRecognition.high_head_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.high_head_ordinary

/-- info: 'SkewRibbonRecognition.high_head_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.high_head_above

/-- info: 'SkewRibbonRecognition.high_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.high_head

/-- info: 'SkewRibbonRecognition.empty_junction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.empty_junction

/-- info: 'SkewRibbonRecognition.empty_domino' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.empty_domino

/-- info: 'SkewRibbonRecognition.emptyRow_eq_of_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.emptyRow_eq_of_ctx

/-- info: 'SkewRibbonRecognition.mixedEmptyUpper_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixedEmptyUpper_of_core

/-- info: 'SkewRibbonRecognition.shiftClosed_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.shiftClosed_mixed

/-- info: 'SkewRibbonRecognition.mixed_empty_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_empty_pencil

/-- info: 'SkewRibbonRecognition.period_bounds_of_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.period_bounds_of_head

/-- info: 'SkewRibbonRecognition.high_head_ordinary_of_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.high_head_ordinary_of_head

/-- info: 'SkewRibbonRecognition.head_ne_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.head_ne_period

/-- info: 'SkewRibbonRecognition.zero_matrix_finish_of_responses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.zero_matrix_finish_of_responses

/-- info: 'SkewRibbonRecognition.topCof_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.topCof_ne_zero_iff

/-- info: 'SkewRibbonRecognition.rowRep_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rowRep_eq_sum

/-- info: 'SkewRibbonRecognition.rowRep_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rowRep_ne_zero

/-- info: 'SkewRibbonRecognition.profile_eq_of_topCof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.profile_eq_of_topCof

/-- info: 'SkewRibbonRecognition.topCof_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.topCof_zero_eq

/-- info: 'SkewRibbonRecognition.mixedEmptyCore_of_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixedEmptyCore_of_reader

/-- info: 'SkewRibbonRecognition.Plucker.free_row_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Plucker.free_row_reader

/-- info: 'SkewRibbonRecognition.Plucker.left_kernel_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Plucker.left_kernel_eq_smul

/-- info: 'SkewRibbonRecognition.Plucker.window_cofactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Plucker.window_cofactor

/-- info: 'SkewRibbonRecognition.Plucker.exists_kernel_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Plucker.exists_kernel_one

/-- info: 'SkewRibbonRecognition.SignedCuts.signed_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.SignedCuts.signed_G

/-- info: 'SkewRibbonRecognition.SignedCuts.signed_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.SignedCuts.signed_W

/-- info: 'SkewRibbonRecognition.signedCuts_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.signedCuts_cut

/-- info: 'SkewRibbonRecognition.card_cutS_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.card_cutS_lt

/-- info: 'SkewRibbonRecognition.card_cutT_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.card_cutT_lt

/-- info: 'SkewRibbonRecognition.cut_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cut_children

/-- info: 'SkewRibbonRecognition.crossed_reflection_of_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.crossed_reflection_of_agree

/-- info: 'SkewRibbonRecognition.crossed_agree_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.crossed_agree_a

/-- info: 'SkewRibbonRecognition.crossed_agree_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.crossed_agree_b

/-- info: 'SkewRibbonRecognition.crossed_agree_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.crossed_agree_empty

/-- info: 'SkewRibbonRecognition.carried_of_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.carried_of_agree

/-- info: 'SkewRibbonRecognition.window_ports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.window_ports

/-- info: 'SkewRibbonRecognition.rotation_of_ports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rotation_of_ports

/-- info: 'SkewRibbonRecognition.crossed_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.crossed_cover

/-- info: 'SkewRibbonRecognition.carried_eq_of_ports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.carried_eq_of_ports

/-- info: 'SkewRibbonRecognition.no_two_fills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.no_two_fills

/-- info: 'SkewRibbonRecognition.carried_signed_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.carried_signed_dvd

/-- info: 'SkewRibbonRecognition.signed_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.signed_decode

/-- info: 'SkewRibbonRecognition.fold_of_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.fold_of_periodic

/-- info: 'SkewRibbonRecognition.carried_signed_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.carried_signed_fold

/-- info: 'SkewRibbonRecognition.rotated_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rotated_children

/-- info: 'SkewRibbonRecognition.literal_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.literal_children

/-- info: 'SkewRibbonRecognition.terminal_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.terminal_root

/-- info: 'SkewRibbonRecognition.ord_two_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ord_two_copy

/-- info: 'SkewRibbonRecognition.fold_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.fold_inner

/-- info: 'SkewRibbonRecognition.fold_chart_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.fold_chart_any

/-- info: 'SkewRibbonRecognition.rotate_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rotate_rectangle

/-- info: 'SkewRibbonRecognition.literal_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.literal_terminal

/-- info: 'SkewRibbonRecognition.line_of_const_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.line_of_const_word

/-- info: 'SkewRibbonRecognition.ports_const_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ports_const_line

/-- info: 'SkewRibbonRecognition.strings_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.strings_clean

/-- info: 'SkewRibbonRecognition.long_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.long_window

/-- info: 'SkewRibbonRecognition.ordinary_reflection_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_reflection_mark

/-- info: 'SkewRibbonRecognition.caps_of_coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.caps_of_coprime

/-- info: 'SkewRibbonRecognition.cap_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cap_first

/-- info: 'SkewRibbonRecognition.cap_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cap_shared

/-- info: 'SkewRibbonRecognition.native_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.native_const

/-- info: 'SkewRibbonRecognition.fold_inner_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.fold_inner_any

/-- info: 'SkewRibbonRecognition.long_window_carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.long_window_carried

/-- info: 'SkewRibbonRecognition.coface_G_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coface_G_child

/-- info: 'SkewRibbonRecognition.terminal_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.terminal_children

/-- info: 'SkewRibbonRecognition.signedCuts_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.signedCuts_heights

/-- info: 'SkewRibbonRecognition.terminal_L_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.terminal_L_le

/-- info: 'SkewRibbonRecognition.mates_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mates_of_line

/-- info: 'SkewRibbonRecognition.periodic_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.periodic_singleton

/-- info: 'SkewRibbonRecognition.carried_mixed_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.carried_mixed_excluded

/-- info: 'SkewRibbonRecognition.terminal_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.terminal_core

/-- info: 'SkewRibbonRecognition.chart_of_rotate_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.chart_of_rotate_chart

/-- info: 'SkewRibbonRecognition.terminal_core_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.terminal_core_any

/-- info: 'SkewRibbonRecognition.terminalSigned_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.terminalSigned_of

/-- info: 'SkewRibbonRecognition.terminalEndpoint_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.terminalEndpoint_of

/-- info: 'SkewRibbonRecognition.crossed_mixed_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.crossed_mixed_low

/-- info: 'SkewRibbonRecognition.crossed_mixed_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.crossed_mixed_high

/-- info: 'SkewRibbonRecognition.mixed_ports_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_ports_both

/-- info: 'SkewRibbonRecognition.clean_string' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.clean_string

/-- info: 'SkewRibbonRecognition.crossedMixedRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.crossedMixedRoot

/-- info: 'SkewRibbonRecognition.crossed_mixed_exch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.crossed_mixed_exch

/-- info: 'SkewRibbonRecognition.coface_P_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coface_P_child

/-- info: 'SkewRibbonRecognition.terminal_P_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.terminal_P_children

/-- info: 'SkewRibbonRecognition.literal_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.literal_core

/-- info: 'SkewRibbonRecognition.closedHeight_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.closedHeight_antitranspose

/-- info: 'SkewRibbonRecognition.terminal_P_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.terminal_P_core

/-- info: 'SkewRibbonRecognition.cofaceP_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cofaceP_ne_zero

/-- info: 'SkewRibbonRecognition.terminal_P_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.terminal_P_any

/-- info: 'SkewRibbonRecognition.terminalPPair_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.terminalPPair_of

/-- info: 'SkewRibbonRecognition.amplified_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.amplified_children

/-- info: 'SkewRibbonRecognition.amplified_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.amplified_core

/-- info: 'SkewRibbonRecognition.amplified_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.amplified_any

/-- info: 'SkewRibbonRecognition.twoCopy_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.twoCopy_closed

/-- info: 'SkewRibbonRecognition.twoCopy_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.twoCopy_comparison

/-- info: 'SkewRibbonRecognition.column_of_no_domino' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.column_of_no_domino

/-- info: 'SkewRibbonRecognition.card_twoCopy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.card_twoCopy_le

/-- info: 'SkewRibbonRecognition.rotate_of_twoCopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rotate_of_twoCopy

/-- info: 'SkewRibbonRecognition.twoCopy_comparison_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.twoCopy_comparison_empty

/-- info: 'SkewRibbonRecognition.rotate_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rotate_of_windows

/-- info: 'SkewRibbonRecognition.ordinaryAmplified_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinaryAmplified_of

/-- info: 'SkewRibbonRecognition.emptyAmplified_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.emptyAmplified_of

/-- info: 'SkewRibbonRecognition.stationary_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.stationary_vanishing

/-- info: 'SkewRibbonRecognition.eq_monomial_of_scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.eq_monomial_of_scaling

/-- info: 'SkewRibbonRecognition.exponent_of_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.exponent_of_weight

/-- info: 'SkewRibbonRecognition.det_twoSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_twoSymbol

/-- info: 'SkewRibbonRecognition.det_toe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_toe

/-- info: 'SkewRibbonRecognition.det_toeplitz_elim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_toeplitz_elim

/-- info: 'SkewRibbonRecognition.schur_toeplitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.schur_toeplitz
