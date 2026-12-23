import SkewRibbonRecognition.BoundaryApp.Rectangle
import SkewRibbonRecognition.BoundaryApp.EmptyCycleFlags
import SkewRibbonRecognition.Completion.LandingWitness
import SkewRibbonRecognition.BoundaryApp.EndpointSplice
import SkewRibbonRecognition.BoundaryApp.EndpointPeriodic
import SkewRibbonRecognition.BoundaryApp.BoundaryWidth
import SkewRibbonRecognition.BoundaryApp.WideEmpty
import SkewRibbonRecognition.BoundaryApp.LineFiner
import SkewRibbonRecognition.BoundaryApp.EndpointGcdOne
import SkewRibbonRecognition.BoundaryApp.EndpointLowerFull
import SkewRibbonRecognition.BoundaryApp.LineInflation
import SkewRibbonRecognition.BoundaryApp.EndpointProducer
import SkewRibbonRecognition.BoundaryApp.EndpointMixed
import SkewRibbonRecognition.BoundaryApp.EndpointDvd
import SkewRibbonRecognition.BoundaryApp.EndpointPeriodLe
import SkewRibbonRecognition.BoundaryApp.EndpointCrossed

/-!
# Axiom guard for the boundary appendix

Pins the axiom footprint of the boundary-appendix results of
`shields-2026-skew-ribbon-recognition.tex` (`app:boundary`).
-/

/-- info: 'SkewRibbonRecognition.rectangle_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rectangle_statement

/-- info: 'SkewRibbonRecognition.EmptyCycles.empty_cycles_flags_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.EmptyCycles.empty_cycles_flags_index

/-- info: 'SkewRibbonRecognition.Comparison.landingData_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingData_nonempty

/-- info: 'SkewRibbonRecognition.improves_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.improves_of_chart

/-- info: 'SkewRibbonRecognition.rotate_eq_translate_of_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rotate_eq_translate_of_children

/-- info: 'SkewRibbonRecognition.seam_count_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.seam_count_zero

/-- info: 'SkewRibbonRecognition.seam_count_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.seam_count_one

/-- info: 'SkewRibbonRecognition.rotate_equivTranslate_of_diagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rotate_equivTranslate_of_diagram

/-- info: 'SkewRibbonRecognition.endpoint_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpoint_splice

/-- info: 'SkewRibbonRecognition.words_periodic_of_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.words_periodic_of_children

/-- info: 'SkewRibbonRecognition.conclusion_of_nativeShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.conclusion_of_nativeShift

/-- info: 'SkewRibbonRecognition.nativeShift_of_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.nativeShift_of_periodic

/-- info: 'SkewRibbonRecognition.endpointPeriodicExit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpointPeriodicExit

/-- info: 'SkewRibbonRecognition.endpoint_splice_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpoint_splice_periodic

/-- info: 'SkewRibbonRecognition.no_mixed_of_width_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.no_mixed_of_width_period

/-- info: 'SkewRibbonRecognition.rtBoundary_of_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rtBoundary_of_ordinary

/-- info: 'SkewRibbonRecognition.rtWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rtWide

/-- info: 'SkewRibbonRecognition.rtBoundaryOrdinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rtBoundaryOrdinary

/-- info: 'SkewRibbonRecognition.rtBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rtBoundary

/-- info: 'SkewRibbonRecognition.rtLineFiner_of_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rtLineFiner_of_branches

/-- info: 'SkewRibbonRecognition.wide_gcd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.wide_gcd

/-- info: 'SkewRibbonRecognition.BetaRotation.schur_splice_rotN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.BetaRotation.schur_splice_rotN

/-- info: 'SkewRibbonRecognition.BetaRotation.fixed_cap_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.BetaRotation.fixed_cap_exit

/-- info: 'SkewRibbonRecognition.endpoint_gcd_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpoint_gcd_one

/-- info: 'SkewRibbonRecognition.endpoint_splice_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpoint_splice_restriction

/--
info: 'SkewRibbonRecognition.endpoint_lower_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpoint_lower_full

/--
info: 'SkewRibbonRecognition.compose_wordResidue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.compose_wordResidue

/--
info: 'SkewRibbonRecognition.endpoint_splice_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpoint_splice_steps

/--
info: 'SkewRibbonRecognition.endpointNative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpointNative

/--
info: 'SkewRibbonRecognition.endpointNativeFold_of_native' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpointNativeFold_of_native

/--
info: 'SkewRibbonRecognition.endpointGcdOneCaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpointGcdOneCaps

/--
info: 'SkewRibbonRecognition.endpoint_splice_producer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpoint_splice_producer

/--
info: 'SkewRibbonRecognition.endpoint_restriction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpoint_restriction

/--
info: 'SkewRibbonRecognition.endpoint_nonline' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpoint_nonline

/--
info: 'SkewRibbonRecognition.endpointRestrictionProducer_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpointRestrictionProducer_of_steps

/--
info: 'SkewRibbonRecognition.endpoint_splice_steps'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpoint_splice_steps'

/--
info: 'SkewRibbonRecognition.endpointFrameOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpointFrameOf

/--
info: 'SkewRibbonRecognition.endpointMixedExclusion_of_crossed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpointMixedExclusion_of_crossed

/--
info: 'SkewRibbonRecognition.endpoint_splice_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpoint_splice_frame

/--
info: 'SkewRibbonRecognition.endpoint_carried_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpoint_carried_dvd

/--
info: 'SkewRibbonRecognition.endpointPeriodDvd_of_crossed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpointPeriodDvd_of_crossed

/--
info: 'SkewRibbonRecognition.endpoint_splice_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpoint_splice_dvd

/--
info: 'SkewRibbonRecognition.endpointPeriodLe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpointPeriodLe

/--
info: 'SkewRibbonRecognition.endpointCrossedCarried' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpointCrossedCarried

/--
info: 'SkewRibbonRecognition.endpointCrossedMixedExclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpointCrossedMixedExclusion

/--
info: 'SkewRibbonRecognition.endpoint_splice_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpoint_splice_proved
