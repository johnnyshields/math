-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/AssemblyAct.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/AssemblyAct.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/AssemblyAct.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfInner
import SkewRibbonRecognition.Boundary.MixedEmpty
import SkewRibbonRecognition.Cofaces.ReturnedAlphabet

/-!
# The recognition assembly at the actual first-response predicate

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Completion of marked-factor
recognition" (`sec:completion`, proof of `thm:recognition`).

`recognition_of_inputs_act` is `recognition_of_inputs_self` with the activity predicate fixed to
`landingAct` (the first response matrix of the landing has a nonzero entry: a `PG` entry at an
ordinary or empty finer, a `GG` entry at a mixed one, `ph:first-response`), and with
`rt:mixed-empty` reduced to its core `MixedEmptyCore` (`mixedEmptyUpper_of_core`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`thm:recognition`**, at `act = landingAct`, with `rt:mixed-empty` reduced to its core. -/
theorem recognition_of_inputs_act (hp : PeriodRigidity) (hLG : LineFinerGcd)
    (hLD : LineFinerDeck) (hZ : OrdinaryZeroResponse landingAct)
    (hZE : EmptyZeroResponse landingAct) (hA : OrdinaryActiveExit landingAct)
    (hSC : SelfInnerCoarse) (hcore : MixedEmptyCore) (hMZ : MixedZeroResponse landingAct)
    (hMA : MixedActiveExit landingAct) : Recognition :=
  recognition_of_inputs_self hp hLG hLD landingAct hZ hZE hA hSC (mixedEmptyUpper_of_core hcore)
    hMZ hMA

end SkewRibbonRecognition
