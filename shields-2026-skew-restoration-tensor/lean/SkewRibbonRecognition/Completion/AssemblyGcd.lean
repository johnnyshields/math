-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/AssemblyGcd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/AssemblyGcd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/AssemblyGcd.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfInner
import SkewRibbonRecognition.Completion.LineFinerGcd
import SkewRibbonRecognition.Completion.LineDeck
import SkewRibbonRecognition.Completion.ZeroReaders

/-!
# The recognition assembly with the row-inflation branch discharged

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition`, with the branch
`g > 1`, `w < r` of `rt:line-finer` proved (`lineFinerGcd`): `recognition_of_inputs_gcd` for
an arbitrary activity predicate, and `recognition_of_readers_gcd` at `act = landingAct`, with
`ph:ordinary-zero` read through its readers and `rt:mixed-empty` reduced to its core;
`recognition_of_readers_coarse` also reduces the deck branch of `rt:line-finer` to its coarse
statement (`lineFinerDeck_of_coarse`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`thm:recognition`**, with `rt:wide`, `rt:boundary`, the literal and row-inflation branches of
`rt:line-finer` and the transport step of `rt:self-inner` discharged. -/
theorem recognition_of_inputs_gcd (hp : PeriodRigidity) (hLD : LineFinerDeck)
    (act : LandingData → Prop) (hZ : OrdinaryZeroResponse act) (hZE : EmptyZeroResponse act)
    (hA : OrdinaryActiveExit act) (hSC : SelfInnerCoarse) (hME : MixedEmptyUpper)
    (hMZ : MixedZeroResponse act) (hMA : MixedActiveExit act) : Recognition :=
  recognition_of_inputs_self hp lineFinerGcd hLD act hZ hZE hA hSC hME hMZ hMA

/-- **`thm:recognition`**, at `act = landingAct`, with `rt:line-finer` reduced to its deck branch,
`ph:ordinary-zero` to its readers and `rt:mixed-empty` to its core. -/
theorem recognition_of_readers_gcd (hp : PeriodRigidity) (hLD : LineFinerDeck)
    (hOR : OrdinaryZeroReaders) (hZE : EmptyZeroResponse landingAct)
    (hA : OrdinaryActiveExit landingAct) (hSC : SelfInnerCoarse) (hcore : MixedEmptyCore)
    (hMZ : MixedZeroResponse landingAct) (hMA : MixedActiveExit landingAct) : Recognition :=
  recognition_of_inputs_readers hp lineFinerGcd hLD hOR hZE hA hSC hcore hMZ hMA

/-- **`thm:recognition`**, at `act = landingAct`, with `rt:line-finer` reduced to the coarse
statement of its deck branch, `ph:ordinary-zero` to its readers and `rt:mixed-empty` to its
core. -/
theorem recognition_of_readers_coarse (hp : PeriodRigidity) (hLC : LineFinerCoarse)
    (hOR : OrdinaryZeroReaders) (hZE : EmptyZeroResponse landingAct)
    (hA : OrdinaryActiveExit landingAct) (hSC : SelfInnerCoarse) (hcore : MixedEmptyCore)
    (hMZ : MixedZeroResponse landingAct) (hMA : MixedActiveExit landingAct) : Recognition :=
  recognition_of_readers_gcd hp (lineFinerDeck_of_coarse hLC) hOR hZE hA hSC hcore hMZ hMA

end SkewRibbonRecognition
