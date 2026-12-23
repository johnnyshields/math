-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/AssemblyWide.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/AssemblyWide.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/AssemblyWide.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Assembly
import SkewRibbonRecognition.BoundaryApp.WideEmpty
import SkewRibbonRecognition.BoundaryApp.LineFiner

/-!
# The recognition assembly with the wide-mark inputs discharged

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Completion of marked-factor
recognition" (`sec:completion`, proof of `thm:recognition`).

`recognition_of_inputs_wide` is `recognition_of_inputs_best` with `rt:wide` (`rtWide`) and the
positive ordinary half of `rt:boundary` (`rtBoundaryOrdinary`) discharged.
`recognition_of_inputs_line` also reduces `rt:line-finer` to its two branches past the literal
case, `LineFinerGcd` and `LineFinerDeck` (`rtLineFiner_of_branches`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`thm:recognition`**, with `rt:wide` and `rt:boundary` discharged. -/
theorem recognition_of_inputs_wide (hp : PeriodRigidity) (hL : RtLineFiner)
    (act : LandingData → Prop) (hZ : OrdinaryZeroResponse act) (hZE : EmptyZeroResponse act)
    (hA : OrdinaryActiveExit act) (hS : SelfInner) (hME : MixedEmptyUpper)
    (hMZ : MixedZeroResponse act) (hMA : MixedActiveExit act) : Recognition :=
  recognition_of_inputs_best hp rtWide rtBoundaryOrdinary hL act hZ hZE hA hS hME hMZ hMA

/-- **`thm:recognition`**, with `rt:wide`, `rt:boundary` and the literal case of `rt:line-finer`
discharged. -/
theorem recognition_of_inputs_line (hp : PeriodRigidity) (hLG : LineFinerGcd)
    (hLD : LineFinerDeck) (act : LandingData → Prop) (hZ : OrdinaryZeroResponse act)
    (hZE : EmptyZeroResponse act) (hA : OrdinaryActiveExit act) (hS : SelfInner)
    (hME : MixedEmptyUpper) (hMZ : MixedZeroResponse act) (hMA : MixedActiveExit act) :
    Recognition :=
  recognition_of_inputs_wide hp (rtLineFiner_of_branches hLG hLD) act hZ hZE hA hS hME hMZ hMA

end SkewRibbonRecognition
