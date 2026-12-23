-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/Assembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/Assembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/Assembly.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.WholeRotation
import SkewRibbonRecognition.Completion.NativeCycles
import SkewRibbonRecognition.Completion.WholeAntitranspose
import SkewRibbonRecognition.BoundaryApp.BoundaryWidth

/-!
# The recognition assembly

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Completion of marked-factor
recognition" (`sec:completion`, proof of `thm:recognition`).

`ordinaryEmptyBranch_native` is `ordinaryEmptyBranch` with the native residue cycles and
`ge:primitive-cycle` discharged, and `recognition_of_inputs_native` is `thm:recognition` with one
binder per input still carried: ribbon-outer period rigidity, the three appendix inputs of
`rt:preprocessing`, and the inputs of the two finite comparisons other than native cycles,
primitive reflection and case (c).  `recognition_of_inputs_best` also discharges case (b) by whole
antitransposition (`ordinaryCaseB`) and the mixed half of `rt:boundary`
(`rtBoundary_of_ordinary`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **The ordinary and empty finers**, with the native cycles and `ge:primitive-cycle`
discharged. -/
theorem ordinaryEmptyBranch_native (act : LandingData → Prop) (hZ : OrdinaryZeroResponse act)
    (hZE : EmptyZeroResponse act) (hA : OrdinaryActiveExit act) (hB : OrdinaryCaseB)
    (hS : SelfInner) : OrdinaryEmptyBranch :=
  ordinaryEmptyBranch act hZ hZE hA nativeCycles primitiveReflection hB hS

/-- **`thm:recognition`**, with one binder per input still carried. -/
theorem recognition_of_inputs_native (hp : PeriodRigidity) (hW : RtWide) (hB : RtBoundary)
    (hL : RtLineFiner) (act : LandingData → Prop)
    (hZ : OrdinaryZeroResponse act) (hZE : EmptyZeroResponse act) (hA : OrdinaryActiveExit act)
    (hOB : OrdinaryCaseB) (hS : SelfInner) (hME : MixedEmptyUpper)
    (hMZ : MixedZeroResponse act) (hMA : MixedActiveExit act) : Recognition :=
  recognition_of_inputs_rotated hp hW hB hL act hZ hZE hA nativeCycles primitiveReflection hOB hS
    hME hMZ hMA

/-- **`thm:recognition`**, with case (b) and the mixed half of `rt:boundary` discharged as well. -/
theorem recognition_of_inputs_best (hp : PeriodRigidity) (hW : RtWide)
    (hB : RtBoundaryOrdinary) (hL : RtLineFiner) (act : LandingData → Prop)
    (hZ : OrdinaryZeroResponse act) (hZE : EmptyZeroResponse act) (hA : OrdinaryActiveExit act)
    (hS : SelfInner) (hME : MixedEmptyUpper) (hMZ : MixedZeroResponse act)
    (hMA : MixedActiveExit act) : Recognition :=
  recognition_of_inputs_native hp hW (rtBoundary_of_ordinary hB) hL act hZ hZE hA ordinaryCaseB hS
    hME hMZ hMA

end SkewRibbonRecognition
