import SkewRibbonRecognition.Charts.Bridge
import SkewRibbonRecognition.Charts.GluingInputs
import SkewRibbonRecognition.Charts.Corner
import SkewRibbonRecognition.Reduction.Readout
import SkewRibbonRecognition.Reduction.RibbonCharacter
import SkewRibbonRecognition.Reduction.DominoProbe
import SkewRibbonRecognition.Reduction.WeightTwo
import SkewRibbonRecognition.Reduction.ProbeReading
import SkewRibbonRecognition.Reduction.ProbeAgree
import SkewRibbonRecognition.Reduction.ProbeAgreeMixed
import SkewRibbonRecognition.Reduction.DominoProbeProof
import SkewRibbonRecognition.Reduction.ProbeSmall
import SkewRibbonRecognition.Reduction.LowerLanding
import SkewRibbonRecognition.Reduction.Preprocessing
import SkewRibbonRecognition.Reduction.SmallSpan
import SkewRibbonRecognition.Cofaces.BlockCramer
import SkewRibbonRecognition.Cofaces.ActivePairs
import SkewRibbonRecognition.Cofaces.ReturnedAlphabet
import SkewRibbonRecognition.Cofaces.CoherentCoface
import SkewRibbonRecognition.Cofaces.CofaceAlgebra
import SkewRibbonRecognition.Cofaces.ColumnMove
import SkewRibbonRecognition.Cofaces.CofaceData
import SkewRibbonRecognition.Cofaces.CofaceBlocks
import SkewRibbonRecognition.Cofaces.CofaceBordered
import SkewRibbonRecognition.Cofaces.CofaceNumerator
import SkewRibbonRecognition.Cofaces.CofaceP
import SkewRibbonRecognition.Cofaces.CoherentTop
import SkewRibbonRecognition.Cofaces.CoherentLeft
import SkewRibbonRecognition.Cofaces.NativeClosures
import SkewRibbonRecognition.Cofaces.NativeFold
import SkewRibbonRecognition.Cofaces.Transpose
import SkewRibbonRecognition.Cofaces.ChildEquality
import SkewRibbonRecognition.Cofaces.CofacePairs
import SkewRibbonRecognition.Cofaces.OrdinaryFold
import SkewRibbonRecognition.Reduction.OrdinaryTransfer
import SkewRibbonRecognition.Cofaces.TransposeProfile
import SkewRibbonRecognition.Cofaces.EmptyZero
import SkewRibbonRecognition.Cofaces.ActiveBands
import SkewRibbonRecognition.Cofaces.BorderedAdjugate
import SkewRibbonRecognition.Cofaces.ActiveSplit
import SkewRibbonRecognition.Cofaces.RotatedProducts
import SkewRibbonRecognition.Cofaces.TwoCopyFlagsOrdinary
import SkewRibbonRecognition.Cofaces.TwoCopyActual
import SkewRibbonRecognition.Cofaces.ActiveDichotomy
import SkewRibbonRecognition.Cofaces.MarkChildEquality
import SkewRibbonRecognition.Cofaces.MixedClearing
import SkewRibbonRecognition.Cofaces.MixedChildren
import SkewRibbonRecognition.Cofaces.LowRowCofactor
import SkewRibbonRecognition.Cofaces.NativeResponse
import SkewRibbonRecognition.Cofaces.ActiveProducers
import SkewRibbonRecognition.Cofaces.LetterTransfer
import SkewRibbonRecognition.Cofaces.LandingSupport
import SkewRibbonRecognition.Cofaces.BaseSupport
import SkewRibbonRecognition.Cofaces.SchurCurrent
import SkewRibbonRecognition.Cofaces.KeyedChart
import SkewRibbonRecognition.Cofaces.OrdinaryBlocks
import SkewRibbonRecognition.Cofaces.LandingCurrent

/-!
# Axiom guards for the charts and cofaces modules

Pins the axiom footprint of the headline results of `SkewRibbonRecognition.Charts`
and `SkewRibbonRecognition.Cofaces`.

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.diagonal_reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.diagonal_reconstruction

/-- info: 'SkewRibbonRecognition.boundary_words_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.boundary_words_binary

/-- info: 'SkewRibbonRecognition.height_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.height_step

/-- info: 'SkewRibbonRecognition.local_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.local_data

/-- info: 'SkewRibbonRecognition.boundary_coding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.boundary_coding

/-- info: 'SkewRibbonRecognition.lower_full_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.lower_full_all

/-- info: 'SkewRibbonRecognition.strict_area_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.strict_area_all

/-- info: 'SkewRibbonRecognition.gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.gauge

/-- info: 'SkewRibbonRecognition.gluing_inputs_equal_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.gluing_inputs_equal_period

/-- info: 'SkewRibbonRecognition.gluing_inputs_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.gluing_inputs_marks

/-- info: 'SkewRibbonRecognition.gluing_inputs_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.gluing_inputs_descent

/-- info: 'SkewRibbonRecognition.gluing_inputs_domination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.gluing_inputs_domination

/-- info: 'SkewRibbonRecognition.gluing_inputs_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.gluing_inputs_outer

/-- info: 'SkewRibbonRecognition.corner_cofactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.corner_cofactor

/-- info: 'SkewRibbonRecognition.block_cramer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.block_cramer

/-- info: 'SkewRibbonRecognition.coframe_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coframe_coordinate

/-- info: 'SkewRibbonRecognition.coface_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coface_G

/-- info: 'SkewRibbonRecognition.coface_G_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coface_G_actual

/-- info: 'SkewRibbonRecognition.numerator_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.numerator_coefficient

/-- info: 'SkewRibbonRecognition.coface_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coface_P

/-- info: 'SkewRibbonRecognition.coface_P_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coface_P_actual

/-- info: 'SkewRibbonRecognition.same_category' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.same_category

/-- info: 'SkewRibbonRecognition.ordinary_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_readout

/-- info: 'SkewRibbonRecognition.mixed_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_readout

/-- info: 'SkewRibbonRecognition.ribbonCharacter_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ribbonCharacter_single

/-- info: 'SkewRibbonRecognition.card_removable_dominoes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.card_removable_dominoes_le

/-- info: 'SkewRibbonRecognition.abs_ribbonCharacter_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.abs_ribbonCharacter_two_le

/-- info: 'SkewRibbonRecognition.domino_gamma_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.domino_gamma_ne_zero

/-- info: 'SkewRibbonRecognition.pDeriv_two_wDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.pDeriv_two_wDeriv

/-- info: 'SkewRibbonRecognition.wDeriv_eq_zero_of_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.wDeriv_eq_zero_of_weight_le

/-- info: 'SkewRibbonRecognition.mixedOp_weight_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixedOp_weight_two

/-- info: 'SkewRibbonRecognition.mixedOp_ribbon_domino' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixedOp_ribbon_domino

/-- info: 'SkewRibbonRecognition.ordinary_probe_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_probe_reading

/-- info: 'SkewRibbonRecognition.mixed_probe_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_probe_reading

/-- info: 'SkewRibbonRecognition.ordinary_probe_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_probe_identity

/-- info: 'SkewRibbonRecognition.ordinary_probe_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_probe_agree

/-- info: 'SkewRibbonRecognition.mixed_probe_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_probe_identity

/-- info: 'SkewRibbonRecognition.mixedOp_ribbon_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixedOp_ribbon_top

/-- info: 'SkewRibbonRecognition.mixed_probe_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_probe_agree

/-- info: 'SkewRibbonRecognition.dominoProbeLarge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.dominoProbeLarge

/-- info: 'SkewRibbonRecognition.connected_factor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.connected_factor_eq

/-- info: 'SkewRibbonRecognition.probe_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.probe_marks

/-- info: 'SkewRibbonRecognition.mainFiber_of_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mainFiber_of_marks

/-- info: 'SkewRibbonRecognition.prefix_domino' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.prefix_domino

/-- info: 'SkewRibbonRecognition.compose_prefix_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.compose_prefix_subset

/-- info: 'SkewRibbonRecognition.ordinary_probe_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_probe_match

/-- info: 'SkewRibbonRecognition.mixed_probe_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_probe_match

/-- info: 'SkewRibbonRecognition.probe_functions_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.probe_functions_eq

/-- info: 'SkewRibbonRecognition.dominoProbeSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.dominoProbeSmall

/-- info: 'SkewRibbonRecognition.ordinary_normalizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_normalizer_eq

/-- info: 'SkewRibbonRecognition.mixed_normalizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_normalizer_eq

/-- info: 'SkewRibbonRecognition.probe_marks_of_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.probe_marks_of_area

/-- info: 'SkewRibbonRecognition.probeDomino_area_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.probeDomino_area_lt

/-- info: 'SkewRibbonRecognition.oppositeDomino_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.oppositeDomino_spec

/-- info: 'SkewRibbonRecognition.ribbon_two_isDomino' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ribbon_two_isDomino

/-- info: 'SkewRibbonRecognition.marks_same_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.marks_same_inner

/-- info: 'SkewRibbonRecognition.literal_mainFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.literal_mainFiber

/-- info: 'SkewRibbonRecognition.sourceMinimal_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.sourceMinimal_transport

/-- info: 'SkewRibbonRecognition.inner_functions_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.inner_functions_eq

/-- info: 'SkewRibbonRecognition.lower_landing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.lower_landing

/-- info: 'SkewRibbonRecognition.exists_shift_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.exists_shift_multiple

/-- info: 'SkewRibbonRecognition.fullOrEmptyAll_of_shiftClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.fullOrEmptyAll_of_shiftClosed

/-- info: 'SkewRibbonRecognition.fullOrEmptyOff2_of_shiftClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.fullOrEmptyOff2_of_shiftClosed

/-- info: 'SkewRibbonRecognition.gcd_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.gcd_facts

/-- info: 'SkewRibbonRecognition.mixed_zero_matrix_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_zero_matrix_fold

/-- info: 'SkewRibbonRecognition.aligned_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.aligned_exit

/-- info: 'SkewRibbonRecognition.hPos_two_ne_elem_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.hPos_two_ne_elem_two

/-- info: 'SkewRibbonRecognition.eq_translate_of_span_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.eq_translate_of_span_le_two

/-- info: 'SkewRibbonRecognition.mainFiber_of_second_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mainFiber_of_second_source

/-- info: 'SkewRibbonRecognition.preprocessing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.preprocessing

/-- info: 'SkewRibbonRecognition.Comparison.outsideDer_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.outsideDer_coord

/-- info: 'SkewRibbonRecognition.Comparison.outsideDer_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.outsideDer_comm

/-- info: 'SkewRibbonRecognition.Comparison.first_response_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.first_response_chart

/-- info: 'SkewRibbonRecognition.coframe_coordinate_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coframe_coordinate_G

/-- info: 'SkewRibbonRecognition.numerator_coefficient_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.numerator_coefficient_G

/-- info: 'SkewRibbonRecognition.det_updateCol_zeroCol_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_updateCol_zeroCol_G

/-- info: 'SkewRibbonRecognition.det_bordered_sorted_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_bordered_sorted_G

/-- info: 'SkewRibbonRecognition.schurOf_cohLetters_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.schurOf_cohLetters_ne_zero

/-- info: 'SkewRibbonRecognition.coface_P_coh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coface_P_coh

/-- info: 'SkewRibbonRecognition.det_jtG_cohH_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_jtG_cohH_ne_zero

/-- info: 'SkewRibbonRecognition.coface_P_coh_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coface_P_coh_actual

/-- info: 'SkewRibbonRecognition.cofacePcoh_not_mem_letterField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cofacePcoh_not_mem_letterField

/-- info: 'SkewRibbonRecognition.zero_matrix_closure_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.zero_matrix_closure_step

/-- info: 'SkewRibbonRecognition.cofaceGcoh_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cofaceGcoh_ne_zero

/-- info: 'SkewRibbonRecognition.row_absent_of_zero_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.row_absent_of_zero_response

/-- info: 'SkewRibbonRecognition.native_rows_shiftClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.native_rows_shiftClosed

/-- info: 'SkewRibbonRecognition.native_cols_shiftClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.native_cols_shiftClosed

/-- info: 'SkewRibbonRecognition.ordinary_rows_shiftClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_rows_shiftClosed

/-- info: 'SkewRibbonRecognition.ordinary_cols_shiftClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_cols_shiftClosed

/-- info: 'SkewRibbonRecognition.native_closures_of_zero_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.native_closures_of_zero_matrix

/-- info: 'SkewRibbonRecognition.mixed_zero_matrix_fold_of_readers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_zero_matrix_fold_of_readers

/-- info: 'SkewRibbonRecognition.ordinary_closures_of_zero_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_closures_of_zero_matrix

/-- info: 'SkewRibbonRecognition.ordinary_zero_matrix_fold_of_readers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_zero_matrix_fold_of_readers

/-- info: 'SkewRibbonRecognition.transpose_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.transpose_relation

/-- info: 'SkewRibbonRecognition.transpose_coframe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.transpose_coframe

/-- info: 'SkewRibbonRecognition.invol_lambdaSeries_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.invol_lambdaSeries_mul

/-- info: 'SkewRibbonRecognition.betaX_antitranspose_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.betaX_antitranspose_iff

/-- info: 'SkewRibbonRecognition.betaY_antitranspose_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.betaY_antitranspose_iff

/-- info: 'SkewRibbonRecognition.child_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.child_equality

/-- info: 'SkewRibbonRecognition.child_equality_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.child_equality_signed

/-- info: 'SkewRibbonRecognition.childPair_GG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.childPair_GG

/-- info: 'SkewRibbonRecognition.childPair_PP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.childPair_PP

/-- info: 'SkewRibbonRecognition.childPair_PG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.childPair_PG

/-- info: 'SkewGluing.MarkedInner.IsLegal.legal_transfer_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewGluing.MarkedInner.IsLegal.legal_transfer_any

/--
info: 'SkewGluing.MarkedInner.IsLegal.legal_transfer_of_cellSchur_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewGluing.MarkedInner.IsLegal.legal_transfer_of_cellSchur_eq

/-- info: 'SkewRibbonRecognition.Comparison.LandingData.mark_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.LandingData.mark_transfer

/-- info: 'SkewRibbonRecognition.preprocessing_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.preprocessing_transfer

/-- info: 'SkewRibbonRecognition.transpose_betaDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.transpose_betaDiagram

/-- info: 'SkewRibbonRecognition.transpose_coframes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.transpose_coframes

/-- info: 'SkewRibbonRecognition.transpose_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.transpose_normalization

/-- info: 'SkewRibbonRecognition.transpose_pair_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.transpose_pair_sign

/-- info: 'SkewRibbonRecognition.empty_cycles_of_readers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.empty_cycles_of_readers

/-- info: 'SkewRibbonRecognition.coface_G_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coface_G_block

/-- info: 'SkewRibbonRecognition.coface_P_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coface_P_block

/-- info: 'SkewRibbonRecognition.private_products_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.private_products_G

/-- info: 'SkewRibbonRecognition.private_products_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.private_products_P

/-- info: 'SkewRibbonRecognition.threshold_split_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.threshold_split_of_card

/-- info: 'SkewRibbonRecognition.coface_G_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coface_G_band

/-- info: 'SkewRibbonRecognition.coface_P_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coface_P_band

/-- info: 'SkewRibbonRecognition.private_targets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.private_targets

/-- info: 'SkewRibbonRecognition.adjugate_bordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.adjugate_bordered

/-- info: 'SkewRibbonRecognition.det_two_copy_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_two_copy_blocks

/-- info: 'SkewRibbonRecognition.inv_two_copy_blocks_first_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.inv_two_copy_blocks_first_row

/-- info: 'SkewRibbonRecognition.inv_two_copy_blocks_last_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.inv_two_copy_blocks_last_col

/-- info: 'SkewRibbonRecognition.adjugate_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.adjugate_records

/-- info: 'SkewRibbonRecognition.ordinary_two_copy_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_two_copy_records

/-- info: 'SkewRibbonRecognition.card_properRows_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.card_properRows_ge

/-- info: 'SkewRibbonRecognition.card_properCols_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.card_properCols_ge

/-- info: 'SkewRibbonRecognition.card_high_eq_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.card_high_eq_of_height

/-- info: 'SkewRibbonRecognition.ordinary_high_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_high_square

/-- info: 'SkewRibbonRecognition.ordinary_threshold_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_threshold_split

/-- info: 'SkewRibbonRecognition.ordinary_G_head_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_G_head_band

/-- info: 'SkewRibbonRecognition.ordinary_P_head_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_P_head_band

/-- info: 'SkewRibbonRecognition.cellSchur_lowerCells_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cellSchur_lowerCells_rotate

/-- info: 'SkewRibbonRecognition.private_products_G_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.private_products_G_rotate

/-- info: 'SkewRibbonRecognition.private_products_P_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.private_products_P_rotate

/-- info: 'SkewRibbonRecognition.transpose_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.transpose_coeff

/-- info: 'SkewRibbonRecognition.transpose_P_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.transpose_P_pair

/-- info: 'SkewRibbonRecognition.ordinary_twoCopy_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_twoCopy_words

/-- info: 'SkewRibbonRecognition.coframeVecOf_eq_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coframeVecOf_eq_inv

/-- info: 'SkewRibbonRecognition.leftVecOf_eq_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.leftVecOf_eq_inv

/-- info: 'SkewRibbonRecognition.inv_submatrix_adjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.inv_submatrix_adjugate

/-- info: 'SkewRibbonRecognition.borderInv_twoCopy_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.borderInv_twoCopy_initial

/-- info: 'SkewRibbonRecognition.borderInv_twoCopy_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.borderInv_twoCopy_mark

/-- info: 'SkewRibbonRecognition.coframe_twoCopy_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coframe_twoCopy_records

/-- info: 'SkewRibbonRecognition.decEnum_le_of_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.decEnum_le_of_count

/-- info: 'SkewRibbonRecognition.decEnum_le_of_count_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.decEnum_le_of_count_window

/-- info: 'SkewRibbonRecognition.exists_equiv_of_values' depends on axioms: [Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.exists_equiv_of_values

/-- info: 'SkewRibbonRecognition.det_letterMatrix_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_letterMatrix_ne_zero

/-- info: 'SkewRibbonRecognition.valMatrix_eq_bordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.valMatrix_eq_bordered

/-- info: 'SkewRibbonRecognition.valD₀_eq_fromBlocks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.valD₀_eq_fromBlocks

/-- info: 'SkewRibbonRecognition.ordWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordWords

/-- info: 'SkewRibbonRecognition.card_ordCp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.card_ordCp

/-- info: 'SkewRibbonRecognition.card_ordCm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.card_ordCm

/-- info: 'SkewRibbonRecognition.count_ordCp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.count_ordCp_le

/-- info: 'SkewRibbonRecognition.count_ordCm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.count_ordCm_le

/-- info: 'SkewRibbonRecognition.mem_betaX_twoCopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mem_betaX_twoCopy

/-- info: 'SkewRibbonRecognition.mem_betaY_twoCopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mem_betaY_twoCopy

/-- info: 'SkewRibbonRecognition.tcRow_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.tcRow_injective

/-- info: 'SkewRibbonRecognition.tcCol_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.tcCol_injective

/-- info: 'SkewRibbonRecognition.ordBlocks_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordBlocks_isUnit

/-- info: 'SkewRibbonRecognition.ordinary_twoCopy_coframes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_twoCopy_coframes

/-- info: 'SkewRibbonRecognition.active_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.active_dichotomy

/-- info: 'SkewRibbonRecognition.terminal_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.terminal_swap

/-- info: 'SkewRibbonRecognition.active_private_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.active_private_empty

/-- info: 'SkewRibbonRecognition.ordinary_active_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_active_dichotomy

/-- info: 'SkewRibbonRecognition.native_closures_of_rowAbsent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.native_closures_of_rowAbsent

/-- info: 'SkewRibbonRecognition.native_closures_of_row_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.native_closures_of_row_reader

/-- info: 'SkewRibbonRecognition.mixed_zero_matrix_fold_of_rowAbsent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_zero_matrix_fold_of_rowAbsent

/-- info: 'SkewRibbonRecognition.mixed_zero_matrix_fold_of_row_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_zero_matrix_fold_of_row_reader

/-- info: 'SkewRibbonRecognition.integral_mul_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.integral_mul_primitive

/-- info: 'SkewRibbonRecognition.cellSchur_mul_eq_of_scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cellSchur_mul_eq_of_scaling

/-- info: 'SkewRibbonRecognition.child_equality_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.child_equality_marked

/-- info: 'SkewRibbonRecognition.coface_G_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coface_G_head

/-- info: 'SkewRibbonRecognition.coface_P_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coface_P_head

/-- info: 'SkewRibbonRecognition.mixed_cf0_clearing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_cf0_clearing

/-- info: 'SkewRibbonRecognition.cofaceG_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cofaceG_low

/-- info: 'SkewRibbonRecognition.jtF_inv_entry_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.jtF_inv_entry_top

/-- info: 'SkewRibbonRecognition.minor_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.minor_skew

/-- info: 'SkewRibbonRecognition.lowBlock_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.lowBlock_skew

/-- info: 'SkewRibbonRecognition.cofaceG_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cofaceG_ne_zero

/-- info: 'SkewRibbonRecognition.mixed_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_normalization

/-- info: 'SkewRibbonRecognition.mixed_eta_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_eta_gt

/-- info: 'SkewRibbonRecognition.coface_G_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coface_G_lists

/-- info: 'SkewRibbonRecognition.coface_P_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coface_P_lists

/-- info: 'SkewRibbonRecognition.cleared_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cleared_children

/-- info: 'SkewRibbonRecognition.mixed_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_children

/-- info: 'SkewRibbonRecognition.jtF_inv_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.jtF_inv_ne_zero

/-- info: 'SkewRibbonRecognition.jtF_twoPeriod_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.jtF_twoPeriod_blocks

/-- info: 'SkewRibbonRecognition.first_order_inverse_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.first_order_inverse_ne_zero

/-- info: 'SkewRibbonRecognition.jtF_inv_ne_zero_of_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.jtF_inv_ne_zero_of_counts

/-- info: 'SkewRibbonRecognition.tail_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.tail_count

/-- info: 'SkewRibbonRecognition.native_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.native_heights

/-- info: 'SkewRibbonRecognition.native_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.native_counts

/-- info: 'SkewRibbonRecognition.native_minor_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.native_minor_counts

/-- info: 'SkewRibbonRecognition.native_first_order_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.native_first_order_ne_zero

/-- info: 'SkewRibbonRecognition.native_zero_order_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.native_zero_order_ne_zero

/-- info: 'SkewRibbonRecognition.native_response_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.native_response_ne_zero

/-- info: 'SkewRibbonRecognition.sign_of_cofaceG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.sign_of_cofaceG

/-- info: 'SkewRibbonRecognition.ordinaryPair_of_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinaryPair_of_rat

/-- info: 'SkewRibbonRecognition.ordinaryActivePairs_of_firstResponse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinaryActivePairs_of_firstResponse

/-- info: 'SkewRibbonRecognition.emptyActivePairs_of_firstResponse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.emptyActivePairs_of_firstResponse

/-- info: 'SkewRibbonRecognition.mixed_head_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixed_head_packet

/-- info: 'SkewRibbonRecognition.mixedActivePairs_of_firstResponse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixedActivePairs_of_firstResponse

/-- info: 'SkewRibbonRecognition.inv_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.inv_coeff

/-- info: 'SkewRibbonRecognition.mixedEll_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixedEll_coeff_zero

/-- info: 'SkewRibbonRecognition.mixedEll_coeff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixedEll_coeff_one

/-- info: 'SkewRibbonRecognition.det_ne_zero_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_ne_zero_of_spec

/-- info: 'SkewRibbonRecognition.inv_entry_ne_zero_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.inv_entry_ne_zero_of_spec

/-- info: 'SkewRibbonRecognition.first_order_ne_zero_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.first_order_ne_zero_of_spec

/-- info: 'SkewRibbonRecognition.ellResp_ne_zero_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ellResp_ne_zero_of_spec

/-- info: 'SkewRibbonRecognition.map_polyLetter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.map_polyLetter

/-- info: 'SkewRibbonRecognition.coeff_div_of_trunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coeff_div_of_trunc

/-- info: 'SkewRibbonRecognition.coeff_chartP_specC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coeff_chartP_specC

/-- info: 'SkewRibbonRecognition.coeff_chartG_specC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coeff_chartG_specC


/-- info: 'SkewRibbonRecognition.fixed_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.fixed_counts

/-- info: 'SkewRibbonRecognition.fixed_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.fixed_solution

/-- info: 'SkewRibbonRecognition.lambda_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.lambda_point

/-- info: 'SkewRibbonRecognition.landing_hsupp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.landing_hsupp

/-- info: 'SkewRibbonRecognition.landing_hsupp_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.landing_hsupp_lists

/-- info: 'SkewRibbonRecognition.fixedCols_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.fixedCols_nonneg

/-- info: 'SkewRibbonRecognition.coeff_X_pow_add_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coeff_X_pow_add_sum

/-- info: 'SkewRibbonRecognition.sum_decEnum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.sum_decEnum

/-- info: 'SkewRibbonRecognition.coeff_inv_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coeff_inv_congr

/-- info: 'SkewRibbonRecognition.coeff_mul_inv_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coeff_mul_inv_congr

/-- info: 'SkewRibbonRecognition.inv_entry_eq_zero_of_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.inv_entry_eq_zero_of_block

/-- info: 'SkewRibbonRecognition.mixedEll_of_det_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mixedEll_of_det_eq_zero

/-- info: 'SkewRibbonRecognition.ellResp_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ellResp_congr

/-- info: 'SkewRibbonRecognition.coeff_landingWaves_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.coeff_landingWaves_low

/-- info: 'SkewRibbonRecognition.outsidePosP_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.outsidePosP_gt

/-- info: 'SkewRibbonRecognition.outsidePosG_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.outsidePosG_gt

/-- info: 'SkewRibbonRecognition.landingAlphabet_eq_base_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.landingAlphabet_eq_base_low

/-- info: 'SkewRibbonRecognition.card_subtype_of_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.card_subtype_of_list

/-- info: 'SkewRibbonRecognition.priv_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.priv_card_eq

/-- info: 'SkewRibbonRecognition.landing_base_hsupp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.landing_base_hsupp

/-- info: 'SkewRibbonRecognition.landing_base_hsupp_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.landing_base_hsupp_lists

/-- info: 'SkewRibbonRecognition.Comparison.compress_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.compress_self

/-- info: 'SkewRibbonRecognition.Comparison.det_fromBlocks_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.det_fromBlocks_schur

/-- info: 'SkewRibbonRecognition.Comparison.trace_adjugate_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.trace_adjugate_schur_eq

/-- info: 'SkewRibbonRecognition.Comparison.trace_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.trace_keyed

/-- info: 'SkewRibbonRecognition.Comparison.schur_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.schur_record

/-- info: 'SkewRibbonRecognition.Comparison.trace_inv_fromBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.trace_inv_fromBlocks

/-- info: 'SkewRibbonRecognition.Comparison.trace_inv_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.trace_inv_schur_eq

/-- info: 'SkewRibbonRecognition.Comparison.trace_inv_submatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.trace_inv_submatrix

/-- info: 'SkewRibbonRecognition.Comparison.trace_inv_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.trace_inv_map

/-- info: 'SkewRibbonRecognition.Comparison.trace_inv_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.trace_inv_map_eq

/-- info: 'SkewRibbonRecognition.Comparison.trace_inv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.trace_inv_smul

/-- info: 'SkewRibbonRecognition.Comparison.grade_current_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.grade_current_series

/-- info: 'SkewRibbonRecognition.Comparison.chart_trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.chart_trace_eq

/-- info: 'SkewRibbonRecognition.Comparison.keyed_field_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.keyed_field_current

/-- info: 'SkewRibbonRecognition.Comparison.grade_keyed_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.grade_keyed_current

/-- info: 'SkewRibbonRecognition.Comparison.ordinary_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_ends

/-- info: 'SkewRibbonRecognition.Comparison.ordinary_rows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_rows_iff

/-- info: 'SkewRibbonRecognition.Comparison.ordinary_cols_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_cols_iff

/-- info: 'SkewRibbonRecognition.Comparison.ordinary_source_listing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_source_listing

/-- info: 'SkewRibbonRecognition.Comparison.landing_keyed_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landing_keyed_current

/-- info: 'SkewRibbonRecognition.Comparison.empty_rows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.empty_rows_iff

/-- info: 'SkewRibbonRecognition.Comparison.empty_cols_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.empty_cols_iff

/-- info: 'SkewRibbonRecognition.Comparison.caseA_rows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.caseA_rows_iff

/-- info: 'SkewRibbonRecognition.Comparison.caseA_cols_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.caseA_cols_iff

/-- info: 'SkewRibbonRecognition.Comparison.landing_keyed_current_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landing_keyed_current_fin
